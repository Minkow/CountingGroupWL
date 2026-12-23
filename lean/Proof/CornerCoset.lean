module
public import Proof.ColumnSpace
public import Proof.CountCorner
public import Proof.CountSpec

@[expose] public section

/-! The first column test suffices to force all marked inputs to satisfy
the local multiplication equation on a single coset. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix Submodule Counting
variable {K : Type} [Field K] {e d s : ℕ}

def projected (he : e ≤ d) (M : Spec K Slots d) : Submodule K (Vec K e) :=
  (M.colSpan (Sum.inl 0)).map (proj he)

theorem projected_dim (he : e ≤ d) (M : Spec K Slots d) :
    Module.finrank K (projected he M) ≤ M.rho := by
  have h := M.dim_le_rho (Sum.inl 0)
  exact (Submodule.finrank_map_le _ _).trans ((Nat.le_add_left _ _).trans h)

theorem projected_mem (he : e ≤ d) (M : Spec K Slots d) {x y : Vec K d}
    (hp : (x, y) ∈ M.cols (Sum.inl 0)) : proj he x ∈ projected he M :=
  ⟨x, Submodule.subset_span ⟨(x,y), hp, rfl⟩, rfl⟩

/-- A cheap specification determines an entire solution coset on which
the defect kills every column from slot one. -/
theorem cheap_coset {A : Sample K e} (h : Data (delta A) cost)
    (i : Fin e) (he : e ≤ d) (hs : 48 * (2 * s) < e)
    (M : Spec K Slots d) (hM : M.rho ≤ s)
    (B U : Full K d)
    (hb : ∀ Z, boundary B (U + iota he Z) = corner he (boundary A Z)) :
    ∃ (H : Submodule K (Sample K e)) (Y : Sample K e),
      H ≤ LinearMap.range (delta A) ∧
      (∀ ξ ∈ H, cost ξ ≤ 2 * s) ∧
      (∀ ξ ∈ H, pair ξ Y = theta h i ξ) ∧
      ∀ Z : Sample K e, (∀ ξ ∈ H, pair ξ Z = 0) →
        ∀ x ∈ M.colSpan (Sum.inl 0),
          (boundary B (U + iota he (Y + Z)) -
            single (Fin.castLE he i) (Fin.castLE he i) 1) *ᵥ x = 0 := by
  have hd := (projected_dim he M).trans hM
  obtain ⟨Y, hY, hcoset⟩ := column_coset h i
    (show 48 * (2 * s) < Fintype.card (Fin e) by simpa using hs) _ hd
  refine ⟨_, Y, columnSpace_le A (projected he M),
    fun ξ hξ => (columnSpace_cost _ _ ξ hξ).trans (Nat.mul_le_mul_left 2 hd), hY, ?_⟩
  intro Z hZ x hx
  rw [hb, ← corner_single, ← map_sub, corner_mulVec_eq_zero_iff, sub_mulVec, sub_eq_zero]
  exact (hcoset Z).mp hZ _ ⟨x, hx, rfl⟩

end PersistentTrace
