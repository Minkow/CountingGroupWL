module
public import Proof.GroupIndex

@[expose] public section

/-! # Equivalence of the primal and dual dimension comparisons -/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Recognition
open Module
variable {K I X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem adj_transpose (T : End K X) : adj (Dual.transpose T) = T := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  rw [map_sub,adj_eval]
  exact sub_self _

def transposeEnd : End K X ≃ₗ[K] End K (Dual K X) where
  toLinearMap := Dual.transpose
  invFun := adj
  left_inv := adj_transpose
  right_inv T := by
    ext φ x
    exact adj_eval T x φ

theorem transpose_dim (W : Submodule K (End K (Dual K X))) :
    finrank K (W.comap transposeEnd.toLinearMap) = finrank K W := by
  rw [Submodule.comap_equiv_eq_map_symm]
  exact (Submodule.equivMapOfInjective transposeEnd.symm.toLinearMap
    transposeEnd.symm.injective W).finrank_eq.symm

variable (U : I → Submodule K X) (S : Submodule K X) (q t : I)

def primary : Submodule K (End K X) :=
  (large (fun i => (U i).dualAnnihilator) S.dualAnnihilator q).comap transposeEnd.toLinearMap

def secondary : Submodule K (End K X) :=
  (small (fun i => (U i).dualAnnihilator) S.dualAnnihilator q t).comap transposeEnd.toLinearMap

def primalGap : Prop := finrank K (secondary U S q t) < finrank K (primary U S q)

theorem dual_carry (P Q : Submodule K X) (T : End K X) :
    (∀ φ ∈ Q.dualAnnihilator, Dual.transpose T φ ∈ P.dualAnnihilator) ↔
      ∀ x ∈ P, T x ∈ Q := by
  rw [← adj_maps,adj_transpose]

theorem dual_zero (Q : Submodule K X) (T : End K X) :
    (∀ φ ∈ Q.dualAnnihilator, Dual.transpose T φ = 0) ↔ ∀ x, T x ∈ Q := by
  have h := dual_carry (⊤ : Submodule K X) Q T
  simpa only [Submodule.dualAnnihilator_top,Submodule.mem_bot,Submodule.mem_top,
    forall_const] using h

theorem primary_iff (T : End K X) :
    T ∈ primary U S q ↔ (∀ i, ∀ x ∈ U i, T x ∈ U i) ∧
      (∀ x ∈ S, T x ∈ S) ∧ ∀ x, T x ∈ U q := by
  change ((∀ i, ∀ φ ∈ (U i).dualAnnihilator, Dual.transpose T φ ∈ (U i).dualAnnihilator) ∧
    (∀ φ ∈ S.dualAnnihilator, Dual.transpose T φ ∈ S.dualAnnihilator) ∧
    (∀ φ ∈ (U q).dualAnnihilator, Dual.transpose T φ = 0)) ↔ _
  simp only [dual_carry,dual_zero]

theorem secondary_iff (T : End K X) :
    T ∈ secondary U S q t ↔ T ∈ primary U S q ∧ ∀ x ∈ U q, T x ∈ U t := by
  change (T ∈ primary U S q ∧
    ∀ φ ∈ (U t).dualAnnihilator, Dual.transpose T φ ∈ (U q).dualAnnihilator) ↔ _
  rw [dual_carry]

theorem primal_iff : primalGap U S q t ↔
    gap (fun i => (U i).dualAnnihilator) S.dualAnnihilator q t := by
  rw [primalGap,primary,secondary,transpose_dim,transpose_dim,gap]

end PersistentTrace.Encoding.Recognition
