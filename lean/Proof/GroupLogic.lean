module
public import Proof.GroupExecutable
public import Proof.FPCSeparation

@[expose] public section

/-!
# A polynomial table property beyond both logics

Eight commutator slots give 11·8+3 = 91 numbered spaces. The
three distinguished indices in the algorithm are fixed before the
table or any listing of that table is supplied.
-/
set_option autoImplicit false
namespace PersistentTrace.Logic
open Family Encoding Pattern Recognition

/-- The same property is decided with a polynomial work bound on every
finite group, is invariant under relabeling, and is undefinable already
on the balanced class-two subclass. The second conjunct does not require
a listing to be transported by the isomorphism. -/
theorem polynomial_separation (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ f q t : Fin 91,
      (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (e : Listing G),
        ((tableRun p f q t e).value = true ↔ property p G) ∧
        (tableRun p f q t e).work * Algorithm.lookupFactor (Fintype.card G) 91 ≤
          3000 * 94^3 * (Fintype.card G + 1)^100) ∧
      (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (_ : G ≃* H),
        property p G ↔ property p H) ∧
      (¬ ∃ (m n : ℕ) (φ : Formula m n), ∀ (G : Type) [Group G] [Fintype G],
        ClassTwo p G → Balanced p G (cap (Fin 8)) → (φ.trueOn G ↔ property p G)) ∧
      (¬ ∃ (m : ℕ) (φ : CountingFormula m), ∀ (G : Type) [Group G] [Fintype G],
        ClassTwo p G → Balanced p G (cap (Fin 8)) → (φ.trueOn G ↔ property p G)) := by
  have h := tableTest_executable p (0 : Fin 8)
  rw [Fintype.card_fin] at h
  obtain ⟨f,q,t,ht⟩ := h
  refine ⟨f,q,t,ht,?_,no_fpc p hp,no_infinitary_counting p hp⟩
  intro G H _ _ _ _ e
  exact invariant e

end PersistentTrace.Logic
