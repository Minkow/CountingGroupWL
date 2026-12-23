module
public import Proof.PortPCCompress
public import Proof.PortPC

@[expose] public section

/-!
# Ordinary PC scripts for a pool of small conflicts

Only the three assignment positions of a failing Gram entry index
the pool. Each such exclusion can be prepared once at degree five.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch.PCWork
set_option autoImplicit false
open Fourier Fourier.PC MvPolynomial
open scoped Classical

variable {L X : Type} [Field L] {Ax : MvPolynomial X L → Prop}
    {D E n : ℕ} {p : MvPolynomial X L} {l : List (MvPolynomial X L)}

theorem lift_step {t : List (MvPolynomial X L)} (h : Step Ax D l p) (hd : D ≤ E) (ht : l ⊆ t) :
    Step Ax E t p := by
  cases h with
  | ax h ha => exact .ax h (Nat.le_trans ha hd)
  | lin a b h₁ h₂ ha => exact .lin a b (ht h₁) (ht h₂) (Nat.le_trans ha hd)
  | mul x h ha => exact .mul x (ht h) (Nat.le_trans ha hd)

theorem append_script {t : List (MvPolynomial X L)} (h : Script Ax D l)
    (ht : Script Ax E t) (hd : D ≤ E) : Script Ax E (l ++ t) := by
  induction h with
  | nil => exact ht
  | cons _ hs ih =>
    exact .cons ih (lift_step hs hd (fun _ he => List.mem_append.mpr (Or.inl he)))

/-- The result can occur anywhere in the extended script. -/
def Adds (Ax : MvPolynomial X L → Prop) (D : ℕ) (l : List (MvPolynomial X L))
    (k : ℕ) (p : MvPolynomial X L) : Prop :=
  ∃ t, Script Ax D t ∧ l ⊆ t ∧ t.length ≤ l.length + k ∧ p ∈ t

theorem Adds.mono {m : ℕ} (h : Adds Ax D l n p) (hn : n ≤ m) : Adds Ax D l m p := by
  obtain ⟨t,ht,hs,hk,hp⟩ := h
  exact ⟨t,ht,hs,hk.trans (Nat.add_le_add_left hn _),hp⟩

/-- Combine independent premise constructions without duplicating
the shared initial script. -/
theorem collect {I : Type} (s : Finset I) (f : I → MvPolynomial X L)
    (h : Script Ax D l)
    (step : ∀ i ∈ s, ∀ t, Script Ax D t → l ⊆ t → Adds Ax D t n (f i)) :
    ∃ t, Script Ax D t ∧ l ⊆ t ∧ t.length ≤ l.length + s.card * n ∧ ∀ i ∈ s, f i ∈ t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨l,h,List.Subset.refl _,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,hs,hk,hp⟩ := ih (fun j hj => step _ (Finset.mem_insert_of_mem hj))
    obtain ⟨u,hu,hsub,hn,hu'⟩ := step i (Finset.mem_insert_self _ _) t ht hs
    refine ⟨u,hu,fun _ he => hsub (hs he),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      omega
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hu'
    exact hsub (hp _ hj)

/-- Ordinary multiplication uses one new line per variable. -/
theorem times {A B : Type} {Ax : MvPolynomial (A × B) L → Prop}
    {l : List (MvPolynomial (A × B) L)} {P : MvPolynomial (A × B) L}
    (h : Script Ax D l) (hp : P ∈ l) (s : Finset (A × B))
    (hd : s.card + P.totalDegree ≤ D) :
    Adds Ax D l s.card (assignPoly L s * P) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨l,h,List.Subset.refl _,by simp,by simpa using hp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd ⊢
    obtain ⟨t,ht,hs,hk,hm⟩ := ih (by omega)
    rw [assign_insert L _ _ hi,mul_assoc]
    have hn : Degree D (X i * (assignPoly L s * P)) := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have he := (totalDegree_mul (assignPoly L s) P).trans
        (Nat.add_le_add_right (assign_degree L s) P.totalDegree)
      omega
    exact ⟨_,.cons ht (.mul i hm hn),fun _ he => List.mem_cons_of_mem _ (hs he),
      by rw [List.length_cons]; omega,List.mem_cons_self⟩

theorem weaken {A B : Type} {Ax : MvPolynomial (A × B) L → Prop}
    {l : List (MvPolynomial (A × B) L)} {s t : Finset (A × B)}
    (h : Script Ax D l) (hp : assignPoly L s ∈ l) (hs : s ⊆ t) (hd : t.card ≤ D) :
    Adds Ax D l D (assignPoly L t) := by
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have he := assign_degree L s
  have hw := times h hp (t \ s) (by omega)
  unfold assignPoly at *
  rw [Finset.prod_sdiff hs] at hw
  exact hw.mono (by omega)

section Library
variable {A B : Type} [Fintype A] [Fintype B] (bad : Finset (A × B) → Prop)

def Small (a : Finset (A × B)) : Prop :=
  ∃ x y z, ({x,y,z} : Finset (A × B)) ⊆ a ∧ Exclude bad 5 {x,y,z}

def poolCost (M : ℕ) := M^3 * PC.budget M 5

theorem library (L : Type) [Field L] (hd : 5 ≤ D) :
    ∃ t, Script (PermAxiom (F := L) bad) D t ∧ t.length ≤ poolCost (Fintype.card (A × B)) ∧
      ∀ a, Small bad a → ∃ u, u ⊆ a ∧ assignPoly L u ∈ t := by
  let set3 := fun h : (A × B) × (A × B) × (A × B) =>
    ({h.1,h.2.1,h.2.2} : Finset (A × B))
  let J := Finset.univ.filter (fun h => Exclude bad 5 (set3 h))
  let n := PC.budget (Fintype.card (A × B)) 5
  have add : ∀ i ∈ J, ∀ t, Script (PermAxiom (F := L) bad) D t →
      [] ⊆ t → Adds (PermAxiom bad) D t n (assignPoly L (set3 i)) := by
    intro i hi t ht _
    have h : Exclude bad 5 (set3 i) := (Finset.mem_filter.mp hi).2
    obtain ⟨u,hu,hc⟩ := PC.compress (h.pc L)
    refine ⟨_,append_script hu ht hd,fun _ he => List.mem_append.mpr (Or.inr he),
      ?_,List.mem_append.mpr (Or.inl List.mem_cons_self)⟩
    rw [List.length_append,Nat.add_comm]
    exact Nat.add_le_add_left hc _
  obtain ⟨t,ht,_,hk,hp⟩ := collect J (fun i => assignPoly L (set3 i)) .nil add
  have hb : J.card ≤ Fintype.card (A × B)^3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_prod (α := A × B),
      Fintype.card_prod (α := A × B),pow_succ,pow_two,mul_assoc]
  refine ⟨t,ht,?_,?_⟩
  · rw [List.length_nil,zero_add] at hk
    exact hk.trans (Nat.mul_le_mul_right n hb)
  rintro a ⟨x,y,z,hsub,he⟩
  exact ⟨_,hsub,hp (x,y,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩

end Library
end PersistentTrace.Tests.GramSearch.PCWork
