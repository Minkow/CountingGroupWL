module
public import Proof.GroupPattern

@[expose] public section

/-!
A fixed ordering of three distinguished names. Start from any indexing
of the remaining finite set. Three transpositions make the recognizer's
parameters independent of which indexing was chosen.
-/
noncomputable section
namespace PersistentTrace.Encoding.Pattern
set_option autoImplicit false

namespace Index
variable {I : Type} {n : ℕ}

def move (e : I ≃ Fin n) (x : I) (i : Fin n) : I ≃ Fin n :=
  e.trans (Equiv.swap (e x) i)

@[simp] theorem moved (e : I ≃ Fin n) (x : I) (i : Fin n) : move e x i x = i :=
  Equiv.swap_apply_left _ _

theorem keep {e : I ≃ Fin n} {x y : I} {i : Fin n} (hy : y ≠ x) (hs : e y ≠ i) :
    move e x i y = e y := Equiv.swap_apply_of_ne_of_ne (e.injective.ne hy) hs

def put (e : I ≃ Fin n) (x y z : I) (i j k : Fin n) :=
  move (move (move e x i) y j) z k

theorem spec (e : I ≃ Fin n) {x y z : I} {i j k : Fin n}
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) (f : i ≠ j) (g : i ≠ k) (h : j ≠ k) :
    put e x y z i j k x = i ∧ put e x y z i j k y = j ∧ put e x y z i j k z = k := by
  have t : move (move e x i) y j x = i := by
    rw [keep a (by rwa [moved]),moved]
  unfold put
  exact ⟨(keep b (by rwa [t])).trans t,
    (keep c (by rwa [moved])).trans (moved _ _ _),moved _ _ _⟩

end Index
end PersistentTrace.Encoding.Pattern
