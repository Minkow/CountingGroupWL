module
public import Proof.FourierCalculus
public import Proof.FourierIdeal

@[expose] public section

/-!
Evaluation of the original permutation axioms at a family of bijections.
A scalar extension is applied only after evaluating a Boolean point in the
proof field. This makes preservation of semantic replacements immediate.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
universe u v
open MvPolynomial Submodule
open scoped Classical

variable {F : Type u} [Field F] {E : Type v} [Field E]
variable {A B V : Type} (φ : F →+* E) (π : V → A ≃ B)

/-- The Boolean point selected by a bijection. -/
def assignment (π : V → A ≃ B) (u : V) (i : A × B) : Bool :=
  decide (π u i.1 = i.2)

/-- The pointwise homomorphism Φ, with coefficients mapped by φ. -/
def evaluate : MvPolynomial (A × B) F →+* (V → E) :=
  RingHom.pi fun u => φ.comp (eval (bit F (assignment π u)))

lemma evaluate_apply (P : MvPolynomial (A × B) F) (u : V) :
    evaluate φ π P u = φ (eval (bit F (assignment π u)) P) := rfl

lemma evaluate_cube {P Q : MvPolynomial (A × B) F} (h : CubeEq P Q) :
    evaluate φ π P = evaluate φ π Q :=
  funext fun u => congrArg φ (h (assignment π u))

lemma evaluate_X (i : A × B) (u : V) :
    evaluate φ π (X i) u = if π u i.1 = i.2 then 1 else 0 := by
  simp [evaluate_apply, bit, assignment, apply_ite φ]

lemma evaluate_C_mul (z : F) (P : MvPolynomial (A × B) F) :
    evaluate φ π (C z * P) = φ z • evaluate φ π P := by
  ext u
  simp [evaluate_apply]

lemma evaluate_mono (m : (A × B) →₀ ℕ) (u : V) :
    evaluate φ π (monomial m 1) u =
      if ∀ i ∈ m.support, π u i.1 = i.2 then 1 else 0 := by
  rw [evaluate_apply, eval_monomial, one_mul, Finsupp.prod]
  split
  · next h =>
      rw [Finset.prod_eq_one (fun i hi => by simp [bit, assignment, h i hi]), map_one]
  · next h =>
      push Not at h
      obtain ⟨i, hi, he⟩ := h
      rw [Finset.prod_eq_zero hi (by
        simp [bit, assignment, he, Finsupp.mem_support_iff.mp hi]), map_zero]

/-- Every listed polynomial is the linear combination of its charged
monomials. No bound on the degree of those monomials is needed here. -/
lemma evaluate_of_support (P : MvPolynomial (A × B) F) (T : Submodule E (V → E))
    (h : ∀ m ∈ P.support, evaluate φ π (monomial m 1) ∈ T) : evaluate φ π P ∈ T := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun m hm => ?_
  have hh := T.smul_mem (φ (P.coeff m)) (h m hm)
  simpa only [← evaluate_C_mul, C_mul_monomial, mul_one] using hh

lemma support_size {σ : Type} (m : σ →₀ ℕ) :
    m.support.card ≤ m.sum (fun _ n => n) := by
  have h := Finset.sum_le_sum (s := m.support) (f := fun _ => (1 : ℕ)) (g := m)
    (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  simpa [Finsupp.sum] using h

lemma evaluate_row [Fintype B] (a : A) :
    evaluate φ π ((∑ b : B, X (a,b)) - 1) = 0 := by
  ext u
  rw [map_sub, map_sum, map_one, Pi.sub_apply, Finset.sum_apply]
  simp [evaluate_X]

lemma evaluate_column [Fintype A] (b : B) :
    evaluate φ π ((∑ a : A, X (a,b)) - 1) = 0 := by
  ext u
  rw [map_sub, map_sum, map_one, Pi.sub_apply, Finset.sum_apply]
  simp [evaluate_X, ← (π u).eq_symm_apply]

lemma evaluate_boolean (i : A × B) : evaluate φ π (X i * X i - X i) = 0 := by
  ext u
  rw [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, evaluate_X]
  split <;> simp

lemma evaluate_row_conflict (a : A) {b c : B} (h : b ≠ c) :
    evaluate φ π (X (a,b) * X (a,c)) = 0 := by
  ext u
  simp only [map_mul, Pi.mul_apply, evaluate_X, Pi.zero_apply]
  split
  · next e => simp [e, h]
  · simp

lemma evaluate_column_conflict (b : B) {a c : A} (h : a ≠ c) :
    evaluate φ π (X (a,b) * X (c,b)) = 0 := by
  ext u
  simp only [map_mul, Pi.mul_apply, evaluate_X, Pi.zero_apply]
  split
  · next e =>
      have he : π u c ≠ b := fun he => h ((π u).injective (e.trans he.symm))
      simp [he]
  · simp

/-- Only the forbidden assignments require the local trace argument. -/
lemma evaluate_axiom [Fintype A] [Fintype B] (bad : Finset (A × B) → Prop)
    (OK : MvPolynomial (A × B) F → Prop) (T : Submodule E (V → E))
    (h : ∀ m : (A × B) →₀ ℕ, bad m.support → OK (monomial m 1) →
      evaluate φ π (monomial m 1) ∈ T) {P : MvPolynomial (A × B) F}
    (ha : PermAxiom bad P) (ho : OK P) : evaluate φ π P ∈ T := by
  cases ha with
  | boolean i => rw [evaluate_boolean]; exact T.zero_mem
  | row a => rw [evaluate_row]; exact T.zero_mem
  | column b => rw [evaluate_column]; exact T.zero_mem
  | rowConflict a he => rw [evaluate_row_conflict φ π _ he]; exact T.zero_mem
  | columnConflict b he => rw [evaluate_column_conflict φ π _ he]; exact T.zero_mem
  | forbidden m he => exact h m he ho

end PersistentTrace.Fourier
