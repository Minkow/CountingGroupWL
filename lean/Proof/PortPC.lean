module
public import Proof.PortExclusion

@[expose] public section

/-! Ordinary PC compilation of assignment tests, prior to Boolean
reduction. Multiplication always uses one variable. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open MvPolynomial Fourier
open scoped Classical
universe u

variable {A B : Type} {F : Type u} [Field F] {D : ℕ}

@[simp] theorem assign_empty (F : Type u) [Field F] :
    assignPoly F (∅ : Finset (A × B)) = 1 := by simp [assignPoly]

@[simp] theorem assign_singleton (F : Type u) [Field F] (x : A × B) :
    assignPoly F {x} = X x := by simp [assignPoly]

theorem assign_insert (F : Type u) [Field F] (x : A × B) (s : Finset (A × B)) (hx : x ∉ s) :
    assignPoly F (insert x s) = X x * assignPoly F s :=
  Finset.prod_insert hx

theorem assign_degree (F : Type u) [Field F] (s : Finset (A × B)) :
    (assignPoly F s).totalDegree ≤ s.card := by
  simpa [assignPoly] using totalDegree_finsetProd s (fun i => (X i : MvPolynomial (A × B) F))

/-- Square-free exponent vector of a partial assignment. -/
def exponent (s : Finset (A × B)) : (A × B) →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

@[simp] theorem exponent_support (s : Finset (A × B)) : (exponent s).support = s := by
  induction s using Finset.induction_on with
  | empty => simp [exponent]
  | @insert i s hi ih =>
    unfold exponent at *
    rw [Finset.sum_insert hi, Finsupp.support_add_eq_union, ih]
    simp

theorem assign_monomial (F : Type u) [Field F] (s : Finset (A × B)) :
    assignPoly F s = monomial (exponent s) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [exponent, monomial_zero']
  | @insert i s hi ih =>
    rw [assign_insert F _ _ hi, ih, X, monomial_mul_monomial]
    unfold exponent
    rw [Finset.sum_insert hi, one_mul]

theorem degree_sub (P Q : MvPolynomial (A × B) F) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  have h : P - Q = P + C (-1 : F) * Q := by simp [sub_eq_add_neg]
  rw [h]
  refine (totalDegree_add _ _).trans (max_le_max le_rfl ?_)
  exact (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add])

theorem degree_sum_sub_one {ι : Type} [Fintype ι] (i : ι → A × B) :
    ((∑ t, (X (i t) : MvPolynomial (A × B) F)) - 1).totalDegree ≤ 1 := by
  refine (degree_sub _ _).trans (max_le ?_ ?_)
  · exact totalDegree_finsetSum_le fun _ _ => (totalDegree_X _).le
  · simp

variable [Fintype A] [Fintype B] {bad : Finset (A × B) → Prop}

abbrev Derive (bad : Finset (A × B) → Prop) (D : ℕ) (P : MvPolynomial (A × B) F) : Prop :=
  PC (PermAxiom bad) (Degree D) P

namespace Derive
variable {P Q : MvPolynomial (A × B) F}

theorem degree (h : Derive bad D P) : P.totalDegree ≤ D := by
  cases h with
  | ax _ ok | lin _ _ _ _ _ ok | replace _ _ ok | mul _ _ _ ok => exact ok

theorem add (h : Derive bad D P) (h' : Derive bad D Q) : Derive bad D (P + Q) :=
  .lin 1 1 h h' (by simp) ((totalDegree_add _ _).trans (max_le h.degree h'.degree))

theorem sub (h : Derive bad D P) (h' : Derive bad D Q) : Derive bad D (P - Q) :=
  .lin 1 (-1) h h' (by simp [sub_eq_add_neg]) ((degree_sub _ _).trans (max_le h.degree h'.degree))

theorem scale (h : Derive bad D P) (a : F) : Derive bad D (C a * P) :=
  .lin a 0 h h (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h.degree))

theorem zero (h : Derive bad D P) : Derive bad D (0 : MvPolynomial (A × B) F) := by
  simpa using h.scale 0

theorem times (h : Derive bad D P) (i : A × B) (hd : P.totalDegree + 1 ≤ D) :
    Derive bad D (X i * P) :=
  .mul h ⟨i, rfl⟩ rfl ((totalDegree_mul _ _).trans (by rw [totalDegree_X, Nat.add_comm]; exact hd))

theorem times_right (h : Derive bad D P) (i : A × B) (hd : P.totalDegree + 1 ≤ D) :
    Derive bad D (P * X i) := by
  rw [mul_comm]
  exact h.times i hd

theorem times_assignment (h : Derive bad D P) (s : Finset (A × B)) (hd : s.card + P.totalDegree ≤ D) :
    Derive bad D (assignPoly F s * P) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd
    rw [assign_insert F _ _ hi, mul_assoc]
    apply (ih (by omega)).times
    have := (totalDegree_mul (assignPoly F s) P).trans (Nat.add_le_add_right (assign_degree F s) P.totalDegree)
    omega

theorem sum {ι : Type} {s : Finset ι} (f : ι → MvPolynomial (A × B) F)
    (h0 : Derive bad D (0 : MvPolynomial (A × B) F))
    (h : ∀ i ∈ s, Derive bad D (f i)) : Derive bad D (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem weaken {s t : Finset (A × B)} (h : Derive bad D (assignPoly F s))
    (hst : s ⊆ t) (ht : t.card ≤ D) : Derive bad D (assignPoly F t) := by
  have he := Finset.card_sdiff_add_card_eq_card hst
  have hu := assign_degree F s
  have hw := h.times_assignment (t \ s) (by omega)
  unfold assignPoly at *
  rw [Finset.prod_sdiff hst] at hw
  exact hw

/-- Eliminate a choice by a row or column sum. An already selected bit
needs no algebraic reduction because that child is the parent itself. -/
theorem eliminate {ι : Type} [Fintype ι] (q : ι → A × B) (s : Finset (A × B))
    (hd : s.card + 1 ≤ D) (row : Derive bad D ((∑ j, (X (q j) : MvPolynomial (A × B) F)) - 1))
    (h : ∀ j, Derive bad D (assignPoly F (insert (q j) s))) : Derive bad D (assignPoly F s) := by
  by_cases he : ∃ j, q j ∈ s
  · obtain ⟨j, hj⟩ := he
    simpa only [Finset.insert_eq_of_mem hj] using h j
  have hX : ∀ j ∈ (Finset.univ : Finset ι),
      Derive bad D (assignPoly F s * X (q j)) := by
    intro j _
    rw [mul_comm, ← assign_insert F _ _ (fun hj => he ⟨j, hj⟩)]
    exact h j
  have hsum := sum _ row.zero hX
  have heq := row.times_assignment s ((Nat.add_le_add_left (degree_sum_sub_one q) _).trans hd)
  rw [mul_sub, mul_one, Finset.mul_sum] at heq
  simpa using hsum.sub heq

end Derive

theorem Exclude.pc (F : Type u) [Field F] {s : Finset (A × B)}
    (h : Exclude bad D s) : Derive bad D (assignPoly F s) := by
  have ha : ∀ t : Finset (A × B), t.card ≤ D → Degree D (assignPoly F t) :=
    fun t ht => (assign_degree F t).trans ht
  induction h with
  | rowConflict a b c hn hd =>
    apply Fourier.Calculus.ax _ (ha _ (Finset.card_le_two.trans hd))
    rw [assign_insert F _ _ (by simp [hn]), assign_singleton]
    exact .rowConflict _ hn
  | columnConflict b a c hn hd =>
    apply Fourier.Calculus.ax _ (ha _ (Finset.card_le_two.trans hd))
    rw [assign_insert F _ _ (by simp [hn]), assign_singleton]
    exact .columnConflict _ hn
  | forbidden hb hd =>
    apply Fourier.Calculus.ax _ (ha _ hd)
    rw [assign_monomial]
    exact .forbidden _ (by simpa using hb)
  | weaken _ hst hd ih => exact ih.weaken hst hd
  | row a hd _ ih =>
    exact Derive.eliminate (fun b => (a,b)) _ hd
      (.ax (.row a) ((degree_sum_sub_one _).trans (by omega))) ih
  | column b hd _ ih =>
    exact Derive.eliminate (fun a => (a,b)) _ hd
      (.ax (.column b) ((degree_sum_sub_one _).trans (by omega))) ih

theorem Exclude.pc_refutation (F : Type u) [Field F] (h : Exclude bad D ∅) :
    PC (PermAxiom (F := F) bad) (Degree D) 1 := by
  simpa using h.pc F

end PersistentTrace.Tests
