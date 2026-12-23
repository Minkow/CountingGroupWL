module
public import Proof.GroupLayer

@[expose] public section

/-! # Rigidity after adjoining the other factor's center -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Synch Matrix

namespace Frame
variable {K D I X : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D]
    (F : Frame K I X) (l : Label K X D)
    (Y Z : Type) [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

def amplify : F.G Y l × Multiplicative Z ≃* F.G (Y × Z) l where
  toFun a := ⟨a.1.x, a.1.c.1, a.1.c.2.1, a.1.c.2.2, a.2.toAdd⟩
  invFun a := (⟨a.x, a.c.1, a.c.2.1, a.c.2.2.1⟩, Multiplicative.ofAdd a.c.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    refine Form.Point.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    change (a.2.toAdd + b.2.toAdd) = a.2.toAdd + b.2.toAdd + (2 : K)⁻¹ • (0 : Z)
    rw [smul_zero, add_zero]
end Frame

namespace Pattern
variable {K n t : Type} [Field K] [DecidableEq t] [Fintype t] [Fintype n] [DecidableEq n]
    (A : t → Matrix n n K) (b : t) (i : n)

abbrev extra := (Fin 0 → K) × W K n t b (Fin 0 → K)
abbrev guarded (η : K) := G (extra (K := K) (n := n) b) A b (single i i 1) η

theorem layer_reduced [NeZero (2 : K)] : (layer A b i).Reduced := by
  classical
  exact ⟨(frame A b).center_eq _ _, (frame A b).center_eq _ _⟩

theorem layer_rigid [Finite K] [NeZero (2 : K)] (hK : Form.NaturalScalars K)
    (hA : Data (delta A) cost) : (layer A b i).Rigid := by
  refine ⟨layer_reduced A b i, ⟨?_⟩⟩
  intro f
  let e (η : K) := (frame A b).amplify (label A b (single i i 1) η)
    (Fin 0 → K) (W K n t b (Fin 0 → K))
  exact (noIso A b (extra (K := K) (n := n) b) hK hA i).false
    ((e 0).symm.trans (f.trans (e 1)))

end Pattern
end PersistentTrace.Encoding
