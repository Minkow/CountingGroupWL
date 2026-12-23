module
public import Proof.GroupConflict

@[expose] public section

/-! # Guard charts in the coordinates of the table certificates -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Synch Matrix
variable {n t : Type} [DecidableEq t] [Fintype t] [Fintype n] [DecidableEq n]

section
variable {K : Type} [Field K] (A : t → Matrix n n K) (b : t) (i : n)
def unbundle (η : K) : guarded A b i η ≃*
    G (Fin 0 → K) A b (single i i 1) η × Multiplicative (W K n t b (Fin 0 → K)) :=
  ((frame A b).amplify (label A b (single i i 1) η)
    (Fin 0 → K) (W K n t b (Fin 0 → K))).symm
end

variable (A : t → Matrix n n (ZMod 7)) (C : t → Matrix n n (ZMod 13))
  (b : t) (i j : n)
local notation "L" => layer A b i
local notation "R" => layer C b j

theorem guarded_charts (y : Target L R) (hy : y ^ 3 = 1) (hn : y ≠ 1) :
    (Nonempty (Chart 7 2 (generator L R) (guarded A b i 0)) ∧
      Nonempty (Chart 7 2 y (guarded A b i 1))) ∨
    (Nonempty (Chart 13 3 (generator L R) (guarded C b j 0)) ∧
      Nonempty (Chart 13 3 y (guarded C b j 1))) := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  obtain e | e := target_orient L R y hy hn
  · have h := layer_reduced C b j
    exact Or.inr ⟨⟨(source₁₃ L R h).reparam (unbundle C b j 0)⟩,
      ⟨(target₁₃ L R h y e).reparam (unbundle C b j 1)⟩⟩
  · have h := layer_reduced A b i
    exact Or.inl ⟨⟨(source₇ L R h).reparam (unbundle A b i 0)⟩,
      ⟨(target₇ L R h y e).reparam (unbundle A b i 1)⟩⟩

theorem twoPrime_noIso (hA : Data (delta A) cost) (hC : Data (delta C) cost) :
    IsEmpty (Source L R ≃* Target L R) := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  exact Synch.noIso L R (layer_rigid A b i (Form.naturalScalars_zmod 7) hA)
    (layer_rigid C b j (Form.naturalScalars_zmod 13) hC)

end PersistentTrace.Encoding.Pattern
