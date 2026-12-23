module
public import Proof.GroupLogic
public import Proof.Results

@[expose] public section

/-!
The single-table recognizer can also be fixed for the eighteen slots.
These statements put the logical separation on the very same inputs as
the monomial lower bounds, including the same choice of the prime.
-/
noncomputable section
namespace PersistentTrace.Logic
open Family Encoding Pattern Counting Fourier Results Recognition
set_option autoImplicit false
universe u
variable (p : ℕ) [Fact p.Prime]

def combinedTest (G : Type) [Group G] := tableTest (ZMod p) firstSlot G

theorem joint_separation (hp : 2 < p) :
    ∃ f q t : Fin 201,
      (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (e : Listing G),
        ((tableRun p f q t e).value = true ↔ combinedTest p G) ∧
        (tableRun p f q t e).work * Algorithm.lookupFactor (Fintype.card G) 201 ≤
          3000 * 204^3 * (Fintype.card G + 1)^210) ∧
      (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (_ : G ≃* H),
        combinedTest p G ↔ combinedTest p H) ∧
      ∀ (r a b c : ℕ) (φ : Formula a b) (ψ : CountingFormula c),
        ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
          r ≤ E ∧ OnePrime.{u} p G H E ∧ combinedTest p G ∧ ¬ combinedTest p H ∧
            (φ.trueOn G ↔ φ.trueOn H) ∧ (ψ.trueOn G ↔ ψ.trueOn H) := by
  have h := tableTest_executable p firstSlot
  rw [card_slots] at h
  obtain ⟨f,q,t,ht⟩ := h
  refine ⟨f,q,t,ht,?_,?_⟩
  · intro G H _ _ _ _ e
    exact Recognition.accept_iff e (ZMod p) _ _ _ _
  intro r a b c φ ψ
  let m := max φ.budget c
  obtain ⟨G,H,g,h,fg,fh,E,he,A⟩ := Results.single.{u} p hp (max r (m * cutoffFactor Slots))
  have hm := (le_max_right r _).trans he
  obtain ⟨k,hk,⟨R⟩⟩ := A.play m hm
  have hc : Nat.card G = Nat.card H := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,A.counting.1]
  exact ⟨G,H,g,h,fg,fh,E,(le_max_left _ _).trans he,A,A.test.1,A.test.2,
    φ.equivalent R ((le_max_left _ _).trans hk) hc,ψ.equivalent R ((le_max_right _ _).trans hk)⟩

end PersistentTrace.Logic
