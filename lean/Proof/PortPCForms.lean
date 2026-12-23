module
public import Proof.PortPC
public import Mathlib.Tactic.Ring

@[expose] public section

/-! PC derivations with linear forms. No rule below multiplies by an
arbitrary polynomial. A product with a form expands into single-variable
multiplications followed by a linear combination. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open MvPolynomial Fourier
open scoped Classical
universe u
variable {F : Type u} [Field F] {A B I : Type} {D : ℕ}

def form [Fintype I] (q : I → A × B) (c : I → F) : MvPolynomial (A × B) F :=
  ∑ i, C (c i) * X (q i)

@[simp] theorem form_one [Fintype I] (q : I → A × B) :
    form q (fun _ => (1 : F)) = ∑ i, X (q i) := by simp [form]

theorem degree_form [Fintype I] (q : I → A × B) (c : I → F) :
    (form q c).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, totalDegree_X, zero_add])

theorem degree_times_X (P : MvPolynomial (A × B) F) (i : A × B) :
    (P * X i).totalDegree ≤ P.totalDegree + 1 :=
  (totalDegree_mul _ _).trans_eq (by rw [totalDegree_X])

theorem degree_XX (x y : A × B) : ((X x : MvPolynomial (A × B) F) * X y).totalDegree ≤ 2 :=
  (degree_times_X _ _).trans_eq (by rw [totalDegree_X])

theorem degree_XXX (x y z : A × B) :
    ((X x : MvPolynomial (A × B) F) * X y * X z).totalDegree ≤ 3 :=
  (degree_times_X _ _).trans (Nat.succ_le_succ (degree_XX x y))

theorem degree_bool (x : A × B) :
    ((X x : MvPolynomial (A × B) F) * X x - X x).totalDegree ≤ 2 :=
  (degree_sub _ _).trans (max_le (degree_XX x x) (by rw [totalDegree_X]; decide))

variable [Fintype A] [Fintype B] {bad : Finset (A × B) → Prop} {g : Finset (A × B)}

theorem Exclude.pc_insert (F : Type u) [Field F] {x : A × B}
    (h : Exclude bad D (insert x g)) (hd : g.card + 1 ≤ D) :
    Derive bad D (assignPoly F g * X x) := by
  have h' := h.pc F
  by_cases hx : x ∈ g
  · rw [Finset.insert_eq_of_mem hx] at h'
    exact h'.times_right _ ((Nat.succ_le_succ (assign_degree F g)).trans hd)
  · rw [mul_comm, ← assign_insert F x g hx]
    exact h'

namespace Derive
variable {P : MvPolynomial (A × B) F}

theorem unscale {a : F} (h : Derive bad D (C a * P)) (ha : a ≠ 0) :
    Derive bad D P := by
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using h.scale a⁻¹

theorem times_form [Fintype I] (h : Derive bad D P) (q : I → A × B) (c : I → F)
    (hd : P.totalDegree + 1 ≤ D) : Derive bad D (P * form q c) := by
  rw [form, Finset.mul_sum]
  apply sum _ h.zero
  intro i _
  rw [mul_left_comm]
  exact (h.times_right _ hd).scale _

theorem times_rowsum [Fintype I] (h : Derive bad D P) (q : I → A × B)
    (hd : P.totalDegree + 1 ≤ D) :
    Derive bad D (P * ∑ i, X (q i)) := by
  rw [← form_one]
  exact h.times_form q _ hd

/-- A guarded monomial times a tested row, expanded by two missing rows.
The intermediate degrees never exceed the guard size plus three. -/
theorem complete_form [Fintype I] (r s q : I → A × B) (c : I → F)
    (hr : Derive bad D ((∑ i, (X (r i) : MvPolynomial (A × B) F)) - 1))
    (hs : Derive bad D ((∑ i, (X (s i) : MvPolynomial (A × B) F)) - 1))
    (hd : g.card + 3 ≤ D) :
    Derive bad D (assignPoly F g * form q c * (∑ i, X (r i)) * (∑ i, X (s i)) -
      assignPoly F g * form q c) := by
  have step (t : I → A × B) (ht : Derive bad D ((∑ i, (X (t i) : MvPolynomial (A × B) F)) - 1)) :
      Derive bad D (assignPoly F g * ((∑ i, X (t i)) - 1) * form q c) ∧
      (assignPoly F g * ((∑ i, X (t i)) - 1) * form q c).totalDegree ≤ g.card + 2 := by
    let T : MvPolynomial (A × B) F := (∑ i, X (t i)) - 1
    have ht1 : T.totalDegree ≤ 1 := degree_sum_sub_one _
    have hd1 := (totalDegree_mul (assignPoly F g) T).trans
      (Nat.add_le_add (assign_degree F g) ht1)
    have hh := (ht.times_assignment g ((Nat.add_le_add_left ht1 _).trans (by omega))).times_form
      q c ((Nat.succ_le_succ hd1).trans (by omega))
    exact ⟨hh, (totalDegree_mul _ _).trans ((Nat.add_le_add hd1 (degree_form q c)).trans (by omega))⟩
  obtain ⟨h₁, _⟩ := step r hr
  obtain ⟨h₂, hb⟩ := step s hs
  have h₃ := (h₂.times_rowsum r (by omega)).add h₁
  convert h₃ using 1
  ring

end Derive

omit [Fintype A] [Fintype B] in
/-- A convenient normalization for three independent assignment rows. -/
theorem triple_sum [Fintype I] (P : MvPolynomial (A × B) F)
    (R S T : I → MvPolynomial (A × B) F) :
    P * (∑ i, R i) * (∑ j, S j) * (∑ k, T k) =
    ∑ i, ∑ j, ∑ k, P * R i * S j * T k := by
  rw [Finset.mul_sum _ _ P, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul_sum]

end PersistentTrace.Tests
