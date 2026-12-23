module
public import Proof.MomentPositive

@[expose] public section

/-!
A small symmetric coefficient perturbation of the identity is positive
semidefinite. An entrywise bound gives a convenient open neighborhood
without choosing an operator norm on matrices.
-/
noncomputable section
namespace PersistentTrace.Moments.Gram
open scoped Classical MatrixOrder
set_option autoImplicit false

section Estimate
variable {ι : Type} [Fintype ι]

def size (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |A i j|

theorem continuous_size : Continuous (size (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs

theorem entry_bound (x : ι → ℝ) (i j : ι) : |x i * x j| ≤ x ⬝ᵥ x := by
  have h (t : ι) : x t * x t ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun k => x k * x k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ t)
  rw [abs_le]
  constructor
  · nlinarith [h i,h j,sq_nonneg (x i + x j)]
  · nlinarith [h i,h j,sq_nonneg (x i - x j)]

theorem quadratic_bound (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (A.mulVec x)| ≤ size A * (x ⬝ᵥ x) := by
  let q := x ⬝ᵥ x
  change |∑ i, x i * ∑ j, A i j * x j| ≤ (∑ i, ∑ j, |A i j|) * q
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound x i j) (abs_nonneg _)

theorem perturb [DecidableEq ι] {A : Matrix ι ι ℝ} (ha : A.IsHermitian)
    (h : size A < 1) : (1+A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.add ha)
  intro x
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have t := (quadratic_bound A x).trans (mul_le_of_le_one_left hx h.le)
  rw [star_trivial,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add]
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp t).1
end Estimate

variable {σ : Type} [Fintype σ] {D : ℕ} {Ax : MvPolynomial σ ℝ → Prop}

abbrev Sym (σ : Type) [Fintype σ] (D : ℕ) := selfAdjoint.submodule ℝ (Mat σ D)

theorem hermitian (A : Sym σ D) : A.val.IsHermitian := A.property

def symImage (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) : Sym σ D →ₗ[ℝ] Space Ax D :=
  (image Ax D).comp (Sym σ D).subtype

theorem sym_surjective : Function.Surjective (symImage Ax D) := by
  intro x
  obtain ⟨A,rfl⟩ := image_surjective x
  have ht : image Ax D A.conjTranspose = image Ax D A := by
    have e : map σ D A.conjTranspose = map σ D A := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Subtype.ext (raw_transpose A)
    exact congrArg (ideal Ax D).mkQ e
  have hh : ((1/2 : ℝ) • (A + A.conjTranspose)).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self A).smul (by exact star_trivial _)
  refine ⟨⟨_,hh⟩,?_⟩
  change image Ax D ((1/2 : ℝ) • (A + A.conjTranspose)) = _
  rw [map_smul,map_add,ht,← two_smul ℝ,smul_smul]
  norm_num

def offset (A : Sym σ D) : Mat σ D := (scaleFactor σ D)⁻¹ • A.val - (1 + addend σ D)

theorem nearby {A : Sym σ D} (ha : size (offset A) < 1) : A.val.PosSemidef := by
  have h : (offset A).IsHermitian :=
    ((hermitian A).smul (by exact star_trivial _)).sub
      (Matrix.isHermitian_one.add addend_psd.isHermitian)
  have h' := ((perturb h ha).add addend_psd).smul (scale_pos (σ := σ) (D := D)).le
  have he : 1 + offset A + addend σ D = (scaleFactor σ D)⁻¹ • A.val := by
    unfold offset
    abel
  rwa [he,smul_inv_smul₀ scale_pos.ne'] at h'

end PersistentTrace.Moments.Gram
