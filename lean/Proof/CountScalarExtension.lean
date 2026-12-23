module
public import Proof.CountMatrices

@[expose] public section

/-! Scalar extension for ranks and for centralizer dimensions.
A rank factorization gives one inequality. Left and right multipliers
that cut out an identity matrix over the ground field give the other
inequality after extension. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module Matrix
open scoped Classical

variable {K L n : Type} [Field K] [Field L] [Fintype n] [DecidableEq n]

/-- Both a factorization and a rank certificate over the ground field. -/
theorem rank_witnesses (A : Matrix n n K) :
    (∃ P : Matrix n (Fin A.rank) K, ∃ Q : Matrix (Fin A.rank) n K, P * Q = A) ∧
    (∃ P : Matrix (Fin A.rank) n K, ∃ Q : Matrix n (Fin A.rank) K, P * A * Q = 1) := by
  let f := Matrix.toLin' A
  let V := LinearMap.range f
  let e : V ≃ₗ[K] (Fin A.rank → K) := LinearEquiv.ofFinrankEq _ _
    (by rw [finrank_pi,Fintype.card_fin]; rfl)
  let i := V.subtype ∘ₗ e.symm.toLinearMap
  let j := e.toLinearMap ∘ₗ f.rangeRestrict
  have he : i ∘ₗ j = f := by
    ext x k
    simp [i,j,V]
  have hi : Function.Injective i := V.subtype_injective.comp e.symm.injective
  have hj : Function.Surjective j := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨u,hu⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨v,hv⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
  constructor
  · refine ⟨LinearMap.toMatrix' i, LinearMap.toMatrix' j, Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    exact he
  · refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' v, Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    change (u ∘ₗ f) ∘ₗ v = _
    rw [← he, ← LinearMap.comp_assoc, hu, LinearMap.id_comp, hv]

theorem rank_map (φ : K →+* L) (A : Matrix n n K) : (A.map φ).rank = A.rank := by
  obtain ⟨⟨P,Q,h⟩,⟨U,V,h'⟩⟩ := rank_witnesses A
  have hP : P.map φ * Q.map φ = A.map φ := by rw [← Matrix.map_mul,h]
  have hU : U.map φ * A.map φ * V.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h', Matrix.map_one _ (map_zero φ) (map_one φ)]
  refine le_antisymm ?_ ?_
  · rw [← hP]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
  · have hb := (rank_mul_le_left (U.map φ * A.map φ) (V.map φ)).trans (rank_mul_le_right _ _)
    rw [hU, Matrix.rank_one, Fintype.card_fin] at hb
    exact hb

theorem rank_shift (φ : K →+* L) (A : Matrix n n K) (a : K) :
    (A.map φ - φ a • (1 : Matrix n n L)).rank = (A - a • 1).rank := by
  have he : (A - a • (1 : Matrix n n K)).map φ = A.map φ - φ a • (1 : Matrix n n L) := by
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  rw [← he, rank_map]

omit [DecidableEq n] in
private theorem coords (A : Matrix n n K) (i j : n) :
    (Matrix.stdBasis K n n).repr A (i,j) = A i j := by
  simp [Matrix.stdBasis]

variable {d : ℕ}

/-- The coefficient matrix of all centralizer equations. -/
def equations (T : Mat K d) : Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  LinearMap.toMatrix (Matrix.stdBasis K _ _) (Matrix.stdBasis K _ _) (comm T)

theorem equations_map (φ : K →+* L) (T : Mat K d) :
    equations (T.map φ) = (equations T).map φ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [equations, LinearMap.toMatrix_apply, coords, Matrix.stdBasis_eq_single,
    comm_apply, Matrix.map_apply]
  change _ = ((T * single k l 1 - single k l 1 * T).map φ) i j
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, Matrix.map_single, map_one]

theorem equations_rank (T : Mat K d) :
    (equations T).rank = finrank K (LinearMap.range (comm T)) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Matrix.stdBasis K _ _) (Matrix.stdBasis K _ _),
    equations, Matrix.toLin_toMatrix]

theorem extension_rank (φ : K →+* L) (T : Mat K d) :
    finrank L (LinearMap.range (comm (T.map φ))) =
      finrank K (LinearMap.range (comm T)) := by
  rw [← equations_rank, ← equations_rank, equations_map, rank_map]

theorem extension_centralizer (φ : K →+* L) (T : Mat K d) :
    finrank L (LinearMap.ker (comm (T.map φ))) = finrank K (LinearMap.ker (comm T)) := by
  have h := (comm (T.map φ)).finrank_range_add_finrank_ker
  have h' := (comm T).finrank_range_add_finrank_ker
  rw [extension_rank] at h
  simp only [Mat, finrank_matrix, finrank_self, Nat.mul_one] at h h'
  exact Nat.add_left_cancel (h.trans h'.symm)

end PersistentTrace.Counting.Jordan
