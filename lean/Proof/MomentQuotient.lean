module
public import Proof.MomentGram
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
The equality space consists exactly of linear combinations of the
permitted axiom multiples at the displayed degree. Positivity of a real
Gram matrix gives a finite list of genuine square bases. No assertion
about closedness of a linear image of a cone is needed.
-/
noncomputable section
namespace PersistentTrace.Moments.Gram
open Fourier MvPolynomial
open scoped Classical MatrixOrder
set_option autoImplicit false

variable {σ : Type} {D : ℕ} {Ax : MvPolynomial σ ℝ → Prop}

def multiples (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {P | ∃ R Q, Ax Q ∧ R.totalDegree + Q.totalDegree ≤ 2*D ∧ R*Q = P}

theorem multiple {R Q : MvPolynomial σ ℝ} (hq : Ax Q)
    (hd : R.totalDegree + Q.totalDegree ≤ 2*D) : R*Q ∈ multiples Ax D :=
  Submodule.subset_span ⟨R,Q,hq,hd,rfl⟩

theorem in_cone {P : MvPolynomial σ ℝ} (h : P ∈ multiples Ax D) : InCone Ax D P := by
  suffices aux : ∀ b : ℝ, InCone Ax D (b • P) by simpa using aux 1
  unfold multiples at h
  induction h using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨U,Q,hQ,hd,rfl⟩ := hp
    intro b
    rw [← smul_mul_assoc]
    exact .multiple hQ ((Nat.add_le_add_right (totalDegree_smul_le _ _) _).trans hd)
  | zero => intro b; rw [smul_zero]; exact cone_zero
  | add _ _ _ _ ha hb => intro b; rw [smul_add]; exact (ha b).add (hb b)
  | smul a P _ ih => intro b; rw [smul_smul]; exact ih _

def ideal (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) : Submodule ℝ (Trunc σ D) :=
  (multiples Ax D).comap (Trunc σ D).subtype

abbrev Space (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) := Trunc σ D ⧸ ideal Ax D

theorem eq_mod {P Q : Trunc σ D} :
    (ideal Ax D).mkQ P = (ideal Ax D).mkQ Q ↔ P.val - Q.val ∈ multiples Ax D :=
  Submodule.Quotient.eq (ideal Ax D)

theorem cancel_square (hb : ∀ i, Ax (X i * X i - X i)) (a : σ →₀ ℕ)
    (P : MvPolynomial σ ℝ) (h : 2*a.degree + P.totalDegree ≤ 2*D) :
    monomial a 1 * monomial a 1 * P - monomial a 1 * P ∈ multiples Ax D := by
  by_cases hz : a = 0
  · simp [hz,monomial_zero']
  obtain ⟨i,b,e,hb'⟩ := remove a hz
  let v := monomial b (1 : ℝ)
  have hd : v.totalDegree = b.degree := bound_one
  have he : (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  have hq : (v*v*P).totalDegree + (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2*D := by
    have := totalDegree_mul v v
    have := totalDegree_mul (v*v) P
    omega
  have t : 2*b.degree + (X i * P).totalDegree ≤ 2*D := by
    have hi := totalDegree_mul (X i) P
    rw [totalDegree_X] at hi
    omega
  have ih := cancel_square hb b (X i * P) t
  have g : monomial a (1 : ℝ) = X i * v := by
    rw [X,show v = monomial b 1 from rfl,monomial_mul_monomial,one_mul,e]
  rw [g]
  convert (multiples Ax D).add_mem (multiple (hb i) hq) ih using 1
  unfold v
  ring
termination_by a.degree
decreasing_by omega

variable [Fintype σ]

def image (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) : Mat σ D →ₗ[ℝ] Space Ax D :=
  (ideal Ax D).mkQ.comp (map σ D)

theorem image_surjective : Function.Surjective (image Ax D) :=
  (ideal Ax D).mkQ_surjective.comp onto

theorem positive_sos {A : Mat σ D} (hA : A.PosSemidef) :
    InCone Ax D (raw σ D A) := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,raw_gram]
  suffices h : ∀ S : Finset (Idx σ D), InCone Ax D (∑ i ∈ S, lin (B i) * lin (B i)) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact cone_zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (InCone.square (lin_degree (B i))).add ih

theorem of_gram {P : Trunc σ D} {A : Mat σ D} (hA : A.PosSemidef)
    (he : (ideal Ax D).mkQ P = image Ax D A) : InCone Ax D P.val := by
  have h : P.val - raw σ D A ∈ multiples Ax D := 
    (eq_mod (Ax := Ax) (P := P) (Q := map σ D A)).mp he
  simpa using (in_cone h).add (positive_sos hA)

end PersistentTrace.Moments.Gram
