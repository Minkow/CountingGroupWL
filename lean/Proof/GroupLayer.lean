module
public import Proof.GroupSwaps
public import Proof.GroupSpec

@[expose] public section

/-! # Instantiating a prime layer with the two concrete forms -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Synch Matrix

namespace Pattern
variable {K n t : Type} [Field K] [DecidableEq t] [Fintype t] [Fintype n] [DecidableEq n]
    (A : t → Matrix n n K) (b : t) (i : n)

abbrev layer : Layer K (V A b) (W K n t b (Fin 0 → K)) :=
  ⟨form A b (Fin 0 → K) (single i i 1) 0,
   form A b (Fin 0 → K) (single i i 1) 1⟩

theorem layer_agrees (U : t → Matrix n n K) :
    (layer A b i).agrees (shift A b U (single i i 1)) (columnSpace A b (single i i 1) U) :=
  fun x hx y hy => column_agrees A b (Fin 0 → K) U (single i i 1) x y hx hy

theorem layer_local_agrees (U : t → Matrix n n K) :
    (layer A b i).agrees (orbit A b U) (localDomain A i (ell A b) U) :=
  fun x hx y hy => orbit_agrees A b (Fin 0 → K) U (single i i 1) x y hx hy
end Pattern

end PersistentTrace.Encoding
