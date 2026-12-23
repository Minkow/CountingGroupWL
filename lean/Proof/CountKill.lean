module
public import Proof.CountUniform
public import Proof.CountComparison

@[expose] public section

/-! The homogeneous restriction lemma. Events are finite subsets of the
homogeneous solution space. Multiplication by powers of q expresses all
bounds without division or rounding probability estimates. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Module Matrix Submodule
open scoped Classical

variable {K ι α : Type} [Field K] [Fintype K] [Fintype ι] {d e : ℕ}

def survive (H : Submodule K (ι → Mat K d)) (M : Spec K ι d) (b : ι → Mat K d) : Finset H :=
  Finset.univ.filter fun U : H => M.Holds (U.val + b)

@[simp] theorem mem_survive (H : Submodule K (ι → Mat K d)) (M : Spec K ι d)
    (b : ι → Mat K d) (U : H) : U ∈ survive H M b ↔ M.Holds (U.val + b) := by
  simp [survive]

/-- Arbitrary column directions need only be independent after passing to
their span. The offset b may be any fixed tuple. -/
theorem column_bound (H : Submodule K (ι → Mat K d)) (hH : Marginal H)
    (M : Spec K ι d) (i : ι) (b : ι → Mat K d) :
    (survive H M b).card * Fintype.card K ^ (finrank K (M.colSpan i) * d) ≤ Fintype.card H := by
  let S := M.colSpan i
  let f := (readMap S).comp (component H i)
  have hf : Function.Surjective f := (readMap_surjective S).comp (hH i)
  have he : ∀ U ∈ survive H M b, ∀ V ∈ survive H M b, f U = f V := by
    intro U hU V hV
    have hu := ((mem_survive _ _ _ _).mp hU).2.2 i
    have hv := ((mem_survive _ _ _ _).mp hV).2.2 i
    have hr := readMap_eq_of_tests (M.cols i) _ _ hu hv
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add] at hr
    have hcancel := add_right_cancel hr
    exact hcancel
  simpa only [S, Vec, finrank_linearMap, finrank_pi, Fintype.card_fin]
    using constant_event f hf _ he

theorem row_bound (H : Submodule K (ι → Mat K d)) (hH : Marginal H)
    (M : Spec K ι d) (i : ι) (b : ι → Mat K d) :
    (survive H M b).card * Fintype.card K ^ (finrank K (M.rowSpan i) * d) ≤ Fintype.card H := by
  let S := M.rowSpan i
  let t := Matrix.transposeLinearEquiv (Fin d) (Fin d) K K
  let f := (readMap S).comp (t.toLinearMap.comp (component H i))
  have hf : Function.Surjective f := (readMap_surjective S).comp (t.surjective.comp (hH i))
  have he : ∀ U ∈ survive H M b, ∀ V ∈ survive H M b, f U = f V := by
    intro U hU V hV
    have hu := ((mem_survive _ _ _ _).mp hU).2.1 i
    have hv := ((mem_survive _ _ _ _).mp hV).2.1 i
    have hr := readMap_eq_of_tests (M.rows i) _ _ hu hv
    rw [Pi.add_apply, Pi.add_apply, transpose_add, transpose_add, map_add, map_add] at hr
    have hcancel := add_right_cancel hr
    exact hcancel
  simpa only [S, Vec, finrank_linearMap, finrank_pi, Fintype.card_fin]
    using constant_event f hf _ he

private lemma count_exponent (hd : d = 8192 * e) (r : ℕ) (hr : e < r * 512) :
    16 * (e * e) ≤ r * d := by
  have hm := Nat.mul_le_mul_left e hr.le
  rw [← Nat.mul_assoc, Nat.mul_comm e r, Nat.mul_comm (r * e)] at hm
  rw [hd, Nat.mul_left_comm r 8192 e]
  omega

/-- A costly monomial has survival probability at most q^(-16e²) at a
fixed corner, without any assumption of independence between positions. -/
theorem survival_bound (hd : d = 8192 * e) (H : Submodule K (ι → Mat K d)) (hH : Marginal H)
    (M : Spec K ι d) (hM : e / 256 < M.rho) (b : ι → Mat K d) :
    (survive H M b).card * Fintype.card K ^ (16 * (e * e)) ≤ Fintype.card H := by
  obtain ⟨i, _, hi⟩ := Finset.lt_sup_iff.mp hM
  have h : e < finrank K (M.rowSpan i) * 512 ∨ e < finrank K (M.colSpan i) * 512 := by
    omega
  rcases h with hr | hc
  · refine le_trans ?_ (row_bound H hH M i b)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (count_exponent hd _ hr))
  · refine le_trans ?_ (column_bound H hH M i b)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (count_exponent hd _ hc))

theorem union_bound {X β : Type} [DecidableEq X] {n m : ℕ} (s : Finset β) (E : β → Finset X)
    (h : ∀ i ∈ s, (E i).card * n ≤ m) : (s.biUnion E).card * n ≤ s.card * m := by
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

def survivesSomewhere (H : Submodule K (ι → Mat K d)) (I : Sample K e → ι → Mat K d)
    (M : Spec K ι d) : Finset H :=
  Finset.univ.biUnion fun Z => survive H M (I Z)

/-- One union over the free corners costs q^(8e²). -/
theorem somewhere_bound (hd : d = 8192 * e) (H : Submodule K (ι → Mat K d)) (hH : Marginal H)
    (I : Sample K e → ι → Mat K d) (M : Spec K ι d) (hM : e / 256 < M.rho) :
    (survivesSomewhere H I M).card * Fintype.card K ^ (8 * (e * e)) ≤ Fintype.card H := by
  have hu := union_bound Finset.univ (fun Z => survive H M (I Z))
    (fun Z _ => survival_bound hd H hH M hM (I Z))
  rw [Finset.card_univ, sample_card, show 16 * (e * e) = 8 * (e * e) + 8 * (e * e) by omega,
      pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (Fintype.card H)] at hu
  exact Nat.le_of_mul_le_mul_right hu (Nat.pow_pos Fintype.card_pos)

/-- A common homogeneous offset kills all costly monomials in a collection,
simultaneously at every corner. Duplicates in the collection are allowed. -/
theorem kill (hd : d = 8192 * e) (H : Submodule K (ι → Mat K d)) (hH : Marginal H)
    (I : Sample K e → ι → Mat K d) (F : α → Spec K ι d) (s : Finset α)
    (hs : s.card < Fintype.card K ^ (8 * (e * e))) :
    ∃ U : H, ∀ a ∈ s, e / 256 < (F a).rho → ∀ Z, ¬ (F a).Holds (U.val + I Z) := by
  let costly := s.filter fun a => e / 256 < (F a).rho
  let E := fun a => survivesSomewhere H I (F a)
  have hu := union_bound costly E
    (fun a ha => somewhere_bound hd H hH I (F a) (Finset.mem_filter.mp ha).2)
  have hc : costly.card < Fintype.card K ^ (8 * (e * e)) :=
    (Finset.card_filter_le _ _).trans_lt hs
  have halt : (costly.biUnion E).card < (Finset.univ : Finset H).card := by
    rw [Finset.card_univ]
    have hlt := hu.trans_lt (Nat.mul_lt_mul_of_pos_right hc Fintype.card_pos)
    rw [Nat.mul_comm _ (Fintype.card H)] at hlt
    exact (Nat.mul_lt_mul_right (Nat.pow_pos Fintype.card_pos)).mp hlt
  obtain ⟨U, _, hU⟩ := Finset.exists_mem_notMem_of_card_lt_card halt
  refine ⟨U, ?_⟩
  intro a ha hr Z hhold
  apply hU
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hr⟩,
    Finset.mem_biUnion.mpr ⟨Z, Finset.mem_univ _, (mem_survive H (F a) (I Z) U).mpr hhold⟩⟩

end PersistentTrace.Counting
