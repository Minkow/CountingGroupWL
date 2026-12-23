module
public import Proof.LocalTrace
public import Proof.CountComparison

@[expose] public section

/-! Unconditional finite-field version of the statements in Section 2. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Presentation
variable {K n t W : Type} [Field K] [AddCommGroup W] [Module K W]
variable {D : Matrix n n K →ₗ[K] W} {c : W → ℕ} {s v : ℕ}

namespace Presentation

/-- On the full ball, the symbol map is linear. -/
def allSymbols (full : ∀ T, c (D T) ≤ v) : Matrix n n K →ₗ[K] Q D c v where
  toFun T := symbol D c v ⟨T, full T⟩
  map_add' T U := add (x := ⟨T, full T⟩) (y := ⟨U, full U⟩)
    (z := ⟨T+U, full _⟩) rfl
  map_smul' a T := smul (a := a) (x := ⟨T, full T⟩) (y := ⟨a • T, full _⟩) rfl

theorem allSymbols_surjective (full : ∀ T, c (D T) ≤ v) : Function.Surjective (allSymbols full) := by
  let g := lift (fun x : Small D c v => allSymbols full x.val) (by
    constructor
    · intro x y e; exact same (x := x) (y := y) e
    · intro x y z e; rw [e, map_add]
    · intro a x y e; rw [e, map_smul])
  have hg : g = LinearMap.id := by
    apply on_symbols
    intro x
    rw [show g (symbol D c v x) = allSymbols full x.val from lift_symbol _ _ _]
    rfl
  intro z
  have h : g z ∈ LinearMap.range (allSymbols full) := by
    obtain ⟨u, rfl⟩ := (relations D c v).mkQ_surjective z
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single x a =>
      have e : Finsupp.single x a = a • unit D c v x := by simp [unit, Finsupp.smul_single]
      rw [e, map_smul, map_smul]
      apply Submodule.smul_mem
      exact ⟨x.val, (show g (symbol D c v x) = allSymbols full x.val from lift_symbol _ _ _).symm⟩
  rw [hg] at h
  exact h

theorem full_kernel_zero (full : ∀ T, c (D T) ≤ v) :
    LinearMap.ker (forget D c v) = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨T, rfl⟩ := allSymbols_surjective full z
  rw [LinearMap.mem_ker] at hz
  change forget D c v (symbol D c v ⟨T, full T⟩) = 0 at hz
  rw [forget_symbol] at hz
  exact zero (x := ⟨T, full T⟩) hz

theorem extends_iff (f : Small D c v → K) (hf : Respects f) :
    (∃ g : Module.Dual K W, ∀ x : Small D c v, g (D x.val) = f x) ↔
    LinearMap.ker (forget D c v) ≤ LinearMap.ker (lift f hf) := by
  rw [← factor_iff]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g, on_symbols fun x => ?_⟩
    simp [h]
  · rintro ⟨g, h⟩
    refine ⟨g, fun x => ?_⟩
    simpa using LinearMap.congr_fun h (symbol D c v x)

end Presentation

open Counting

theorem eight_data (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Sample K d, Data (delta A) cost := by
  obtain ⟨A, hA⟩ := comparison K d hd
  exact ⟨A, data_of_comparison A hA⟩

/-- Both conclusions for every eligible pair of radii with a *single* tuple.
The witness h is constructed here, so no comparison assumption is required. -/
theorem eight_persistence (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    ∃ (A : Sample K d) (h : Data (delta A) cost),
      LinearMap.range (boundary A) = LinearMap.ker (Matrix.traceLinearMap (Fin d) K K) ∧
      LinearMap.ker (forget (delta A) cost d) = ⊥ ∧
      ∀ s v : ℕ, 2 ≤ s → 32 * s ≤ v → 48 * v < d →
        ∀ (hsv : s ≤ v) (hv : 2 ≤ v),
        Nonempty (LinearMap.range (changeRadius (delta A) cost hsv) ≃ₗ[K] Mat K d) ∧
        kernelImage (delta A) cost hsv = K ∙ traceClass h hv ∧
        Module.finrank K (kernelImage (delta A) cost hsv) = 1 ∧
        ∀ i : Fin d, ¬ ∃ U : Sample K d, ∀ x ∈ LinearMap.range (delta A),
          cost x ≤ 2 → pair x U = theta h i x := by
  obtain ⟨A, h⟩ := eight_data K d hd
  refine ⟨A, h, boundary_range h, full_kernel_zero ?_, ?_⟩
  · exact fun T => cost_le.mpr fun i => by
      simpa using (delta A T i).rank_le_card_width
  · intro s v hs hsv hv l hv'
    rw [← Fintype.card_fin d] at hv
    exact ⟨⟨presentationEquiv h hs hsv hv⟩, kernelImage_eq h hs hsv hv,
      quotient_dimension h hs hsv hv, fun i => theta_not_global h i (by omega)⟩

end PersistentTrace
