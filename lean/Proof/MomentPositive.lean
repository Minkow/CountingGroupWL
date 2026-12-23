module
public import Proof.MomentQuotient

@[expose] public section

/-!
Gram description of the quotient cone and the interior witness at one.
The identity contribution is protected separately from the sum of
rank-one updates, so that a perturbation can be applied to it.
-/
noncomputable section
namespace PersistentTrace.Moments.Gram
open Fourier MvPolynomial
open scoped Classical MatrixOrder
set_option autoImplicit false
variable {σ : Type} [Fintype σ] {D : ℕ} {Ax : MvPolynomial σ ℝ → Prop}

def square (σ : Type) [Fintype σ] (D : ℕ) (P : MvPolynomial σ ℝ) : Mat σ D :=
  let v := fun i : Idx σ D => P.coeff i.val
  Matrix.vecMulVec v v

theorem square_psd (P : MvPolynomial σ ℝ) : (square σ D P).PosSemidef := by
  let v := fun i : Idx σ D => P.coeff i.val
  change (Matrix.vecMulVec v v).PosSemidef
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

theorem raw_square (P : MvPolynomial σ ℝ) (hp : P.totalDegree ≤ D) :
    raw σ D (square σ D P) = P * P := by
  unfold square
  rw [raw_outer,lin_coeff P hp]

theorem cone_iff (P : Trunc σ D) :
    InCone Ax D P.val ↔ ∃ A : Mat σ D, A.PosSemidef ∧ (ideal Ax D).mkQ P = image Ax D A := by
  refine ⟨?_,fun ⟨_,ha,he⟩ => of_gram ha he⟩
  rintro ⟨n,m,F,R,Q,hF,hQ,eq⟩
  let A := ∑ i, square σ D (F i)
  have ha : A.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => square_psd _)
  refine ⟨A,ha,(eq_mod (Ax := Ax) (P := P) (Q := map σ D A)).mpr ?_⟩
  have he : raw σ D A = ∑ i, F i * F i := by
    unfold A
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => raw_square _ (hF i)
  rw [map_val,he,eq,add_sub_cancel_left]
  exact Submodule.sum_mem _ (fun j _ => multiple (hQ j).1 (hQ j).2)

def addend (σ : Type) [Fintype σ] (D : ℕ) : Mat σ D :=
  ∑ i : Idx σ D, square σ D (1 - u i)

theorem addend_psd : (addend σ D).PosSemidef :=
  Matrix.posSemidef_sum _ (fun _ _ => square_psd _)

theorem pair_in_ideal (hb : ∀ i, Ax (X i * X i - X i)) (i : Idx σ D) :
    u i * u i + (1-u i)*(1-u i) - 1 ∈ multiples Ax D := by
  have h := (listed _).mp i.property
  have hm := cancel_square (D := D) hb i.val 1 (by simp; omega)
  simp only [mul_one] at hm
  rw [show u i * u i + (1-u i)*(1-u i) - 1 =
      (u i * u i - u i) + (u i * u i - u i) by ring]
  exact (multiples Ax D).add_mem hm hm

theorem unscaled (hb : ∀ i, Ax (X i * X i - X i)) :
    image Ax D (1 + addend σ D) =
      (Fintype.card (Idx σ D) : ℝ) • (ideal Ax D).mkQ (unit σ D) := by
  have he : raw σ D (addend σ D) = ∑ i : Idx σ D, (1-u i)*(1-u i) := by
    rw [addend,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply raw_square
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_neg _).le.trans (u_degree i)))
  let c : ℝ := Fintype.card (Idx σ D)
  rw [← map_smul]
  apply (eq_mod (Ax := Ax) (P := map σ D (1+addend σ D)) (Q := c • unit σ D)).mpr
  rw [map_val,map_add,raw_identity,he,Submodule.coe_smul_of_tower]
  have h : c • (unit σ D).val = ∑ _ : Idx σ D, (1 : MvPolynomial σ ℝ) := by
    rw [Finset.sum_const,Finset.card_univ]
    unfold c
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  rw [h,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i _ => pair_in_ideal hb i)

def scaleFactor (σ : Type) [Fintype σ] (D : ℕ) : ℝ :=
  (Fintype.card (Idx σ D) : ℝ)⁻¹

theorem scale_pos : 0 < scaleFactor σ D :=
  inv_pos.mpr (by exact_mod_cast (Fintype.card_pos (α := Idx σ D)))

theorem identity_gram (hb : ∀ i, Ax (X i * X i - X i)) :
    let A := scaleFactor σ D • (1 + addend σ D)
    A.PosDef ∧ image Ax D A = (ideal Ax D).mkQ (unit σ D) := by
  refine ⟨(Matrix.PosDef.one.add_posSemidef addend_psd).smul scale_pos,?_⟩
  have h : (Fintype.card (Idx σ D) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (Fintype.card_pos (α := Idx σ D)))
  rw [map_smul,unscaled hb,scaleFactor,inv_smul_smul₀ h]

end PersistentTrace.Moments.Gram
