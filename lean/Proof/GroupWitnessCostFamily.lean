module
public import Proof.GroupWitnessCostRO
public import Proof.GroupWitnessCostCounts
public import Proof.GroupCertified
public import Proof.CountCorner
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The 18-slot parameters and the actual local script

The maximum tag is 201 and a basis contains exactly 402 elements
at that tag. The fixed central pair is an additional retained bit. A
larger ambient guard, if present, is accounted for by the separate
guard-transfer theorem.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
set_option exponentiation.threshold 512
open Encoding Encoding.Pattern Fourier Counting RO
open scoped Classical

theorem rank_budget : certBudget Slots = 403 := by
  rw [certBudget,card_slots]

section Counting
variable {K n : Type} [Field K] [Fintype n] (A : Slots → Matrix n n K) (b : Slots)

theorem cap (i : Name b) : 2 * (frame A b).tag i ≤ 402 := by
  have h := tag_bound A b i
  rw [card_slots] at h
  omega

theorem cap_attained :
    ∃ i : Name b, (frame A b).tag i = 201 ∧ Fintype.card (Index (frame A b) i) = 402 := by
  have hc : 200 < 11 * Fintype.card Slots + 3 := by rw [card_slots]; decide
  obtain ⟨i,hi⟩ := (numbering b).surjective ⟨200,hc⟩
  have he : (frame A b).tag i = 201 := by
    change (numbering b i).val + 1 = _
    rw [hi]
  exact ⟨i,he,by rw [index_card,he]⟩

theorem fixed_cap (B : Type) [Fintype B] [Nonempty B] {m : ℕ} (hb : Fintype.card B ≤ m)
    (i : Name b) : Fintype.card (Index (frame A b) i → B) ≤ m^402 := by
  rw [partners]
  exact (Nat.pow_le_pow_right Fintype.card_pos (cap A b i)).trans (Nat.pow_le_pow_left hb _)

theorem attained_leaves (B : Type) [Fintype B] :
    ∃ i : Name b, Fintype.card (Index (frame A b) i → B) = Fintype.card B ^ 402 := by
  obtain ⟨i,_,hi⟩ := cap_attained A b
  exact ⟨i,by rw [Fintype.card_fun,hi]⟩

/-- Even if one runs both directional comparisons, they are separate
passes. No leaf chooses a pair of complete partner lists. -/
theorem two_passes {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q]
    {m : ℕ} (hp : Fintype.card P ≤ m) (hq : Fintype.card Q ≤ m) (i j : Name b) :
    Fintype.card (Index (frame A b) i → Q) + Fintype.card (Index (frame A b) j → P)
      ≤ 2 * m^402 := by
  rw [two_mul]
  exact Nat.add_le_add (fixed_cap A b Q hq i) (fixed_cap A b P hp j)

end Counting

section Script
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {m : ℕ}

/-- The common pool of width-five assignment tests contributes at most
192 m^11 lines. All programs have Boolean width at most three. -/
theorem small_pool (ha : Fintype.card P ≤ m) (hb : Fintype.card Q ≤ m) :
    testsBudget P Q 5 ≤ 192 * m^11 := by
  have hm : 1 ≤ m := lt_of_lt_of_le Fintype.card_pos ha
  have h₁ : Fintype.card (P × Q) + 1 ≤ 2*m^2 := by
    rw [Fintype.card_prod,two_mul,pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hm hm)
  have h₂ : Fintype.card P + Fintype.card Q + 4 ≤ 6*m := by omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 5) h₂).trans_eq (by ring)

theorem lines_cap (ha : Fintype.card P ≤ m) (hb : Fintype.card Q ≤ m)
    {N : ℕ} (hn : N ≤ 403*m^402) : testsBudget P Q 5 + 5*N ≤ 2207*m^402 := by
  have hp := (small_pool ha hb).trans
    (Nat.mul_le_mul_left 192 (Nat.pow_le_pow_right (lt_of_lt_of_le Fintype.card_pos ha)
      (show 11 ≤ 402 by decide)))
  omega

end Script
end PersistentTrace.Tests.GramSearch
