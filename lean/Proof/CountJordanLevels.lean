module
public import Proof.CountJordanDimension

@[expose] public section

/-! Convert the sum of block minima into squares of column lengths.
The finite sum is indexed by eigenvalues appearing in the Jordan list
and heights starting at zero. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K : Type} {l : List (K × ℕ)} {A : Finset K} {H : ℕ}

theorem level_sum (l : List (K × ℕ)) (a : K) (m : ℕ) :
    weight l a m = ∑ h ∈ Finset.range m, width l a h := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [Finset.sum_range_succ,← ih]
    unfold weight width
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases ha : a = b.1
    · simp only [ha, true_and, ↓reduceIte]
      split <;> omega
    · simp [ha]

private theorem one_column (f : K → ℕ → ℕ) (b : K × ℕ) (ha : b.1 ∈ A) (hb : b.2 < H) :
    (∑ a ∈ A, ∑ h ∈ Finset.range H, (if a = b.1 ∧ h ≤ b.2 then 1 else 0) * f a h) =
      ∑ h ∈ Finset.range (b.2+1), f b.1 h := by
  rw [Finset.sum_eq_single_of_mem b.1 ha]
  · have he : (Finset.range H).filter (fun h => h ≤ b.2) = Finset.range (b.2+1) := by
      ext h
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      omega
    rw [← he,Finset.sum_filter]
    simp [ite_mul]
  · intro a _ hn
    simp [hn]

/-- Interchange a sum over individual boxes of the diagram with a sum
over columns, keeping each eigenvalue separate. -/
theorem collect (f : K → ℕ → ℕ) (h : ∀ b ∈ l, b.1 ∈ A ∧ b.2 < H) :
    (l.map fun b => ∑ i ∈ Finset.range (b.2+1), f b.1 i).sum =
      ∑ a ∈ A, ∑ i ∈ Finset.range H, width l a i * f a i := by
  induction l with
  | nil => simp [width]
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    have hi := ih (fun c hc => h _ (List.mem_cons_of_mem b hc))
    rw [List.map_cons,List.sum_cons,hi, ← one_column f b hb.1 hb.2]
    simp only [width,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]

theorem pair_levels (r : List (K × ℕ)) (h : ∀ b ∈ l, b.1 ∈ A ∧ b.2 < H) :
    pairs l r = ∑ a ∈ A, ∑ i ∈ Finset.range H, width l a i * width r a i := by
  rw [← collect (width r) h]
  simp only [pairs,level_sum]

theorem dimension_levels (h : ∀ b ∈ l, b.1 ∈ A ∧ b.2 < H) :
    dimension l = ∑ a ∈ A, ∑ i ∈ Finset.range H, width l a i := by
  simpa [dimension] using collect (fun _ _ => 1) h

def values (l : List (K × ℕ)) : Finset K := l.toFinset.image Prod.fst

theorem valid (b : K × ℕ) (hb : b ∈ l) : b.1 ∈ values l ∧ b.2 < dimension l := by
  refine ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb), ?_⟩
  induction l with
  | nil => cases hb
  | cons c l ih =>
    change b.2 < c.2+1+dimension l
    rcases List.mem_cons.mp hb with rfl|hb'
    · omega
    · have := ih hb'
      omega

/-- The paper's identity, with no assumption that the rows are sorted. -/
theorem square_columns (l : List (K × ℕ)) :
    pairs l l = ∑ a ∈ values l, ∑ h ∈ Finset.range (dimension l), (width l a h)^2 := by
  simpa only [sq] using pair_levels l (valid (l := l))

theorem pairs_le (l : List (K × ℕ)) {m : ℕ} (h : ∀ a : K, width l a 0 ≤ m) :
    pairs l l ≤ dimension l * m := by
  rw [pair_levels l (valid (l := l))]
  conv_rhs => rw [dimension_levels (valid (l := l)), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ ((width_le l a i).trans (h a))

variable [Field K] {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V}

theorem centralizer_columns (h : Form K T l) :
    finrank K (intertwine T T) =
      ∑ a ∈ values l, ∑ i ∈ Finset.range (finrank K V), (width l a i)^2 := by
  rw [h.centralizer,h.dim,square_columns]

theorem geometric_centralizer [IsAlgClosed K] [FiniteDimensional K V]
    (T : Module.End K V) {m : ℕ} (hm : ∀ a : K, finrank K (T.eigenspace a) ≤ m) :
    finrank K (intertwine T T) ≤ finrank K V * m := by
  obtain ⟨l,h⟩ := form_exists T
  rw [h.centralizer,h.dim]
  exact pairs_le l (fun a => (h.geom a).symm.trans_le (hm a))

end PersistentTrace.Counting.Jordan
