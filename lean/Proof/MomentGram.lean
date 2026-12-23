module
public import Proof.MomentCompression
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
The monomial vector and its Gram map. We use all ordinary monomials
through degree D, even when the input contains Boolean equations. The
map is onto before any axiom multiples have been factored out.
-/
noncomputable section
namespace PersistentTrace.Moments.Gram
open Fourier MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {σ : Type} {D : ℕ}

theorem degree_word (w : Fin D → Option σ) : (exponentOf w).degree ≤ D := by
  unfold exponentOf
  rw [map_sum]
  calc
    _ ≤ ∑ _i : Fin D, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      cases w i <;> simp
    _ = D := by simp

variable [Fintype σ]

theorem listed (a : σ →₀ ℕ) : a ∈ monomials σ D ↔ a.degree ≤ D := by
  constructor
  · rintro h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
    exact degree_word w
  · intro h
    obtain ⟨w,rfl⟩ := exponent_word a h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

abbrev Idx (σ : Type) [Fintype σ] (D : ℕ) := ↥(monomials σ D)
abbrev Mat (σ : Type) [Fintype σ] (D : ℕ) := Matrix (Idx σ D) (Idx σ D) ℝ

def cst (σ : Type) [Fintype σ] (D : ℕ) : Idx σ D :=
  ⟨0,(listed _).mpr (by simp)⟩

instance : Nonempty (Idx σ D) := ⟨cst σ D⟩

def u (i : Idx σ D) : MvPolynomial σ ℝ := monomial i.val 1

@[simp] theorem u_cst : u (cst σ D) = 1 := by simp [u,cst,monomial_zero']

theorem u_degree (i : Idx σ D) : (u i).totalDegree ≤ D :=
  bound_one.le.trans ((listed i.val).mp i.property)

def lin (v : Idx σ D → ℝ) : MvPolynomial σ ℝ := ∑ i, v i • u i

theorem lin_degree (v : Idx σ D → ℝ) : (lin v).totalDegree ≤ D :=
  totalDegree_finsetSum_le (fun i _ => (totalDegree_smul_le _ _).trans (u_degree i))

theorem lin_coeff (P : MvPolynomial σ ℝ) (h : P.totalDegree ≤ D) :
    lin (fun i : Idx σ D => P.coeff i.val) = P := by
  simp only [lin,u]
  rw [Finset.sum_coe_sort (monomials σ D) (fun i => P.coeff i • monomial i 1)]
  simp only [MvPolynomial.smul_eq_C_mul,C_mul_monomial,mul_one]
  exact (Finset.sum_subset (charged_of_degree h) (fun i _ hi => by
    simp [(not_ne_iff.mp (mt mem_support_iff.mpr hi) : P.coeff i = 0)])).symm.trans
    (as_sum P).symm

def raw (σ : Type) [Fintype σ] (D : ℕ) : Mat σ D →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun A := ∑ i, ∑ j, A i j • (u i * u j)
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

theorem raw_sum (A : Mat σ D) :
    raw σ D A = ∑ i, ∑ j, A i j • (u i * u j) := rfl

theorem raw_degree (A : Mat σ D) : (raw σ D A).totalDegree ≤ 2*D := by
  rw [raw_sum]
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans
    (by have := u_degree i; have := u_degree j; omega))

def map (σ : Type) [Fintype σ] (D : ℕ) : Mat σ D →ₗ[ℝ] Trunc σ D :=
  (raw σ D).codRestrict _ (fun A => (mem_restrictTotalDegree _ _ _).mpr (raw_degree A))

@[simp] theorem map_val (A : Mat σ D) : (map σ D A).val = raw σ D A := rfl

theorem raw_single (i j : Idx σ D) (a : ℝ) :
    raw σ D (Matrix.single i j a) = a • (u i * u j) := by
  rw [raw_sum,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  · intro k _ hk; simp [hk.symm]
  · simp

theorem onto : Function.Surjective (map σ D) := by
  intro P
  have hp := (mem_restrictTotalDegree _ _ _).mp P.property
  have hm : P.val ∈ LinearMap.range (raw σ D) := by
    rw [as_sum P.val]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨x,y,e,hx,hy⟩ := split a D D (by
      have hh : a.degree ≤ 2*D := (le_totalDegree ha).trans hp
      omega)
    refine ⟨Matrix.single ⟨x,(listed _).mpr hx⟩ ⟨y,(listed _).mpr hy⟩ (P.val.coeff a),?_⟩
    rw [raw_single]
    simp only [u,monomial_mul_monomial,e,MvPolynomial.smul_eq_C_mul,C_mul_monomial,mul_one]
  obtain ⟨A,hA⟩ := hm
  exact ⟨A,Subtype.ext hA⟩

theorem raw_transpose (A : Mat σ D) : raw σ D A.transpose = raw σ D A := by
  rw [raw_sum,raw_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

theorem raw_identity : raw σ D 1 = ∑ i : Idx σ D, u i * u i := by
  rw [raw_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp [Matrix.one_apply])

theorem raw_outer (v : Idx σ D → ℝ) :
    raw σ D (Matrix.vecMulVec v v) = lin v * lin v := by
  rw [raw_sum,lin,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [Matrix.vecMulVec_apply,mul_smul,smul_mul_assoc,mul_smul_comm]
  exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

theorem raw_gram (A : Mat σ D) :
    raw σ D (A.transpose * A) = ∑ i : Idx σ D, lin (A i) * lin (A i) := by
  have h : A.transpose * A = ∑ i, Matrix.vecMulVec (A i) (A i) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec_apply]
  simp only [h,map_sum,raw_outer]

end PersistentTrace.Moments.Gram
