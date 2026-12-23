module
public import Proof.FourierEvaluation
public import Proof.FourierPositive

@[expose] public section

/-!
The inference invariant. Multiplication may leave the smaller ball, but the
recorded output lies in the smaller band by its own syntactic resource bound.
The intersection theorem therefore applies after arbitrary cancellations.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial Submodule
open scoped Classical
universe u v
variable {F : Type u} [Field F] {E : Type v} [Field E]
variable {A B : Type} {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable {g : Geometry p V} {w : Phase p E} {a b r : ℕ}
variable {φ : F →+* E} {π : V → A ≃ B}

omit [AddCommGroup V] in
lemma evaluate_mono_prod (m : (A × B) →₀ ℕ) :
    evaluate φ π (monomial m 1) = ∏ i ∈ m.support, evaluate φ π (X i) := by
  ext u
  rw [evaluate_mono, Finset.prod_apply]
  split
  · next h =>
      exact (Finset.prod_eq_one (fun i hi => by rw [evaluate_X]; simp [h i hi])).symm
  · next h =>
      push Not at h
      obtain ⟨i, hi, he⟩ := h
      exact (Finset.prod_eq_zero hi (by rw [evaluate_X]; simp [he])).symm

lemma evaluate_prod_band
    (bitCost : ∀ i : A × B, evaluate φ π (X i) ∈ band g w b)
    (S : Finset (A × B)) :
    ∏ i ∈ S, evaluate φ π (X i) ∈ band g w (S.card*b) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_band _ _ _
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.add_mul, one_mul, add_comm]
    exact mul_band (bitCost x) ih

lemma degree_band (bitCost : ∀ i : A × B, evaluate φ π (X i) ∈ band g w b)
    (P : MvPolynomial (A × B) F) : evaluate φ π P ∈ band g w (P.totalDegree*b) := by
  refine evaluate_of_support _ _ _ _ ?_
  intro m hm
  rw [evaluate_mono_prod]
  exact band_mono (Nat.mul_le_mul_right b ((support_size m).trans (le_totalDegree hm)))
    (evaluate_prod_band bitCost _)

variable [Fintype V] {t : Local g r}

theorem calculus_invariant
    {Ax OK Mult : MvPolynomial (A × B) F → Prop} (h : b+a ≤ r)
    (axioms : ∀ P, Ax P → OK P → evaluate φ π P ∈ relations g w t a)
    (lines : ∀ P, OK P → evaluate φ π P ∈ band g w a)
    (multipliers : ∀ Q, Mult Q → evaluate φ π Q ∈ band g w b)
    {P : MvPolynomial (A × B) F} (hp : Calculus Ax OK Mult CubeEq P) :
    evaluate φ π P ∈ relations g w t a := by
  induction hp with
  | ax hP ho => exact axioms _ hP ho
  | lin c d _ _ he _ i j =>
    rw [← evaluate_cube φ π he, map_add, evaluate_C_mul, evaluate_C_mul]
    exact add_mem (Submodule.smul_mem _ _ i) (Submodule.smul_mem _ _ j)
  | replace _ he _ i => rw [← evaluate_cube φ π he]; exact i
  | mul _ hQ he ho i =>
    apply shrink (Nat.le_add_left _ b) h _ (lines _ ho)
    rw [← evaluate_cube φ π he, map_mul]
    exact mul_relations (multipliers _ hQ) i

theorem no_calculus
    {Ax OK Mult : MvPolynomial (A × B) F → Prop} (h : b+a ≤ r)
    (axioms : ∀ P, Ax P → OK P → evaluate φ π P ∈ relations g w t a)
    (lines : ∀ P, OK P → evaluate φ π P ∈ band g w a)
    (multipliers : ∀ Q, Mult Q → evaluate φ π Q ∈ band g w b) :
    ¬ Calculus Ax OK Mult CubeEq 1 := by
  intro hp
  have hm := calculus_invariant h axioms lines multipliers hp
  rw [map_one] at hm
  exact one_not_mem (by omega) hm

omit [AddCommGroup V] [Fintype V] in
/-- Substitution of real lines at Boolean inputs followed by ℝ → ℂ
lands in the self-conjugate functions. -/
lemma evaluate_star (π : V → A ≃ B) (P : MvPolynomial (A × B) ℝ) :
    star (evaluate Complex.ofRealHom π P) = evaluate Complex.ofRealHom π P := by
  ext u
  exact Complex.conj_ofReal _

/-- The identity is checked on its explicit factors, without bounding the
expanded square support. -/
theorem no_sos {Ax : MvPolynomial (A × B) ℝ → Prop} (c : SOS Ax)
    (ha : 2*a ≤ r)
    (bases : ∀ i, evaluate Complex.ofRealHom π (c.base i) ∈ band g (complexPhase p) a)
    (multiples : ∀ j, evaluate Complex.ofRealHom π (c.mult j * c.used j) ∈
      relations g (complexPhase p) t r) : False := by
  let L := moment g (complexPhase p) t t.L 0
  let Φ := evaluate Complex.ofRealHom π
  have pos (i) : 0 ≤ (L (Φ (c.base i * c.base i))).re := by
    have he := positive t ha (bases i)
    rw [evaluate_star] at he
    rw [map_mul]
    exact he
  have hz (j) : L (Φ (c.mult j * c.used j)) = 0 :=
    moment_zero le_rfl (by rw [g.zero]; exact Nat.zero_le _) (multiples j)
  have h1 : L 1 = 1 := moment_one _ _ _ _
  have he := congrArg (fun P => L (Φ P)) c.identity
  simp only [map_neg, map_one, map_add, map_sum, h1, hz, Finset.sum_const_zero, add_zero] at he
  have hreal := congrArg Complex.re he
  rw [Complex.neg_re, Complex.one_re, Complex.re_sum] at hreal
  exact absurd (hreal.symm.trans_lt (neg_neg_of_pos one_pos)) (not_lt.mpr
    (Finset.sum_nonneg (fun i _ => pos i)))

end PersistentTrace.Fourier
