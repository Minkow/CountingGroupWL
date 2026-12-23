module
public import Proof.StandardClass

@[expose] public section

/-!
Executable specializations for the two fixed signatures. Both signatures
put a full space at label one, Q₁ at two and T₁ at three. The listing
is the sole runtime table input.
-/
namespace PersistentTrace.Logic
set_option autoImplicit false
open Encoding Encoding.Pattern Encoding.Recognition
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem small_test (e : Listing G) :
    ((decideTable p 8 e).value = true ↔ property p G) ∧
    (decideTable p 8 e).work * Algorithm.lookupFactor (Fintype.card G) 91 ≤
      3000 * 94^3 * (Fintype.card G + 1)^100 := by
  constructor
  · have h := decideTable_correct p (0 : Fin 8) e
    rw [Fintype.card_fin] at h
    exact h
  · rw [← Listing.length e]
    exact tableRun_bound p _ _ _ _

theorem full_test (e : Listing G) :
    ((decideTable p 18 e).value = true ↔ combinedTest p G) ∧
    (decideTable p 18 e).work * Algorithm.lookupFactor (Fintype.card G) 201 ≤
      3000 * 204^3 * (Fintype.card G + 1)^210 := by
  constructor
  · have h := decideTable_correct p Fourier.firstSlot e
    rw [Counting.card_slots] at h
    exact h
  · rw [← Listing.length e]
    exact tableRun_bound p _ _ _ _

end PersistentTrace.Logic
