module
public import Proof.JointLogic
public import Proof.GroupQuotientTest
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Exponent

@[expose] public section

/-!
The input class expressed using Mathlib's nilpotency class, exponent
and p-group predicate. Equality of the center and derived group is a
property of our witnesses. It is not required on the promise class.
-/
noncomputable section
namespace PersistentTrace
open Family Encoding Pattern Recognition
open scoped commutatorElement
set_option autoImplicit false
variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]

def OrdinaryClass (p : ℕ) (G : Type) [Group G] : Prop :=
  IsPGroup p G ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G = 2 ∧ Monoid.exponent G = p

theorem Family.ClassTwo.ordinary (h : ClassTwo p G) : OrdinaryClass p G := by
  obtain ⟨a,b,hab⟩ := h.2.2
  have hg : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
    Subgroup.lowerCentralSeries_succ_eq_bot _ (n := 1) h.2.1.le
  let _ : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2,hg⟩
  have h2 : Group.nilpotencyClass G ≤ 2 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hg
  have h1 : ¬ Group.nilpotencyClass G ≤ 1 := by
    intro hc
    have hm : ⁅a,b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc] at hm
    exact hab hm
  have he := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h.1
  have hex : Monoid.exponent G = p := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ he with one|e
    · have t := Monoid.pow_exponent_eq_one ⁅a,b⁆
      rw [one,pow_one] at t
      exact (hab t).elim
    · exact e
  exact ⟨IsPGroup.of_exponent_dvd_pow (n := 1) (by rwa [pow_one]),
    inferInstance,by omega,hex⟩

namespace Logic

/-- A single statement on all finite groups of class two and exponent p.
The machine parameters are independent of the input and its listing. -/
theorem ordinary_separation (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ f q t : Fin 91,
      (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (e : Listing G),
        ((tableRun p f q t e).value = true ↔ property p G) ∧
        (tableRun p f q t e).work * Algorithm.lookupFactor (Fintype.card G) 91 ≤
          3000 * 94^3 * (Fintype.card G + 1)^100) ∧
      (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (_ : G ≃* H),
        property p G ↔ property p H) ∧
      (¬ ∃ (m n : ℕ) (φ : Formula m n), ∀ (G : Type) [Group G] [Fintype G],
        OrdinaryClass p G → (φ.trueOn G ↔ property p G)) ∧
      (¬ ∃ (m : ℕ) (φ : CountingFormula m), ∀ (G : Type) [Group G] [Fintype G],
        OrdinaryClass p G → (φ.trueOn G ↔ property p G)) := by
  obtain ⟨f,q,t,hm,hi,hf,hc⟩ := polynomial_separation p hp
  refine ⟨f,q,t,hm,hi,?_,?_⟩
  · rintro ⟨m,n,φ,h⟩
    exact hf ⟨m,n,φ,fun G _ _ hg _ => h G hg.ordinary⟩
  · rintro ⟨m,φ,h⟩
    exact hc ⟨m,φ,fun G _ _ hg _ => h G hg.ordinary⟩

end Logic
end PersistentTrace
