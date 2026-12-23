module
public import Proof.CountJordanLevels
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! The centralizer argument over an algebraic closure. This is a
second, independent route to the codimension estimate used in the
eight-matrix counting proof. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K : Type} [Field K] {d j : ℕ}

theorem matrix_hom (T : Mat K d) :
    finrank K (LinearMap.ker (comm T)) = finrank K (intertwine T.mulVecLin T.mulVecLin) := by
  let U := LinearMap.ker (comm T)
  let e : Mat K d ≃ₗ[K] Module.End K (Fin d → K) := Matrix.toLin'
  have he : U.map e.toLinearMap = intertwine T.mulVecLin T.mulVecLin := by
    ext f
    constructor
    · rintro ⟨A,hA,rfl⟩ x
      have h : T * A = A * T := sub_eq_zero.mp (LinearMap.mem_ker.mp hA)
      have hc := congrArg Matrix.toLin' h
      rw [Matrix.toLin'_mul,Matrix.toLin'_mul] at hc
      exact LinearMap.congr_fun hc.symm x
    · intro hf
      obtain ⟨A,rfl⟩ := e.surjective f
      refine ⟨A,?_,rfl⟩
      change A ∈ LinearMap.ker (comm T)
      rw [LinearMap.mem_ker,comm_apply,sub_eq_zero]
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
      exact LinearMap.ext (fun x => (hf x).symm)
  rw [← he]
  exact (U.equivMapOfInjective e.toLinearMap e.injective).finrank_eq

/-- Exact formula for an arbitrary ground-field matrix. The list
contains actual chains for the scalar extension. Each pair (a,n)
denotes a block of size n+1 with eigenvalue a. -/
theorem diagram (T : Mat K d) :
    ∃ l : List (AlgebraicClosure K × ℕ),
      Form _ (T.map (algebraMap K (AlgebraicClosure K))).mulVecLin l ∧
      dimension l = d ∧
      finrank K (LinearMap.ker (comm T)) = pairs l l ∧
      pairs l l = ∑ a ∈ values l, ∑ i ∈ Finset.range d, (width l a i)^2 := by
  let L := AlgebraicClosure K
  obtain ⟨l,h⟩ := form_exists (T.map (algebraMap K L)).mulVecLin
  have hd : dimension l = d := by rw [← h.dim,finrank_pi,Fintype.card_fin]
  refine ⟨l,h,hd,?_,by rw [← hd]; exact square_columns _⟩
  rw [← extension_centralizer (algebraMap K L),matrix_hom,h.centralizer]

variable [Fintype K]

/-- The maximum geometric multiplicity bounds one factor in each
column square. Frobenius deals with all eigenvalues outside K. -/
theorem sharp (T : Mat K d) (hj : ∀ a : K, j ≤ (T - a • (1 : Mat K d)).rank) :
    finrank K (LinearMap.ker (comm T)) ≤ d * max (d-j) (d/2) := by
  obtain ⟨l,h,hd,he,_⟩ := diagram T
  rw [he]
  have hb (x : AlgebraicClosure K) : width l x 0 ≤ max (d-j) (d/2) :=
    (h.geom x).symm.trans_le (geometric_bound T hj x)
  exact (pairs_le l hb).trans_eq (by rw [hd])

/-- The same interface as the ground-field theorem. This proof uses
Jordan blocks and Frobenius conjugacy throughout. -/
theorem centralizer_matrix (T : Mat K d) (j : ℕ)
    (hj : ∀ a : K, j ≤ (T - a • (1 : Mat K d)).rank) :
    2 * finrank K (LinearMap.ker (comm T)) + d * j ≤ 2 * (d * d) := by
  have h := sharp T hj
  have hb : j ≤ d := (hj 0).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))
  have hm : 2 * max (d-j) (d/2) + j ≤ 2 * d := by omega
  have hs := Nat.mul_le_mul_left d hm
  rw [Nat.mul_add, ← Nat.mul_assoc d 2, Nat.mul_comm d 2, Nat.mul_assoc,
    ← Nat.mul_assoc d 2 d, Nat.mul_comm d 2, Nat.mul_assoc] at hs
  omega

end PersistentTrace.Counting.Jordan
