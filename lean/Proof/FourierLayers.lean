module
public import Proof.FourierSwap
public import Proof.GroupLayer

@[expose] public section

/-!
Readers for the actual semidirect products. The first exchange inverts
the quotient, and the second preserves it. Both readers operate on the
same source and target.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open Matrix Counting Family Encoding Synch
open scoped Classical

variable {d : ℕ} (A : Full (ZMod 7) d) (B : Full (ZMod 13) d) (j : Fin d)

abbrev sourceTable := Source (Pattern.layer A firstSlot j) (Pattern.layer B firstSlot j)
abbrev targetTable := Target (Pattern.layer A firstSlot j) (Pattern.layer B firstSlot j)

local notation "L" => Pattern.layer A firstSlot j
local notation "R" => Pattern.layer B firstSlot j

variable {bad : Finset (sourceTable A B j × targetTable A B j) → Prop}

def firstReader (hb : BadOnSubgroup bad) :
    Reader A j (2 * Pattern.Bobs Slots) bad :=
  exchangeReader A j hb
    (fun U => swapFirst L R (Pattern.shift A firstSlot U (single j j 1)))
    (fun x => x.left.1) (fun y => y.left.1)
    (fun z => z.1.right⁻¹ = z.2.right ∧ z.1.left.2 = z.2.left.2)
    (fun x y _ => swapFirst_iff L R _ x y)
    (fun U => firstDomain L R _ (Pattern.columnSpace A firstSlot (single j j 1) U))
    (fun _ x hx hy => (first_mem L R _ _ x).mpr ⟨hx,hy⟩)
    (fun U => swapFirst_mul L R _ _ (Pattern.layer_agrees A firstSlot j U))

def secondReader (hb : BadOnSubgroup bad) :
    Reader B j (2 * Pattern.Bobs Slots) bad :=
  exchangeReader B j hb
    (fun U => swapSecond L R (Pattern.shift B firstSlot U (single j j 1)))
    (fun x => x.left.2) (fun y => y.left.2)
    (fun z => z.1.right = z.2.right ∧ z.1.left.1 = z.2.left.1)
    (fun x y _ => swapSecond_iff L R _ x y)
    (fun U => secondDomain L R _ (Pattern.columnSpace B firstSlot (single j j 1) U))
    (fun _ x hx hy => (second_mem L R _ _ x).mpr ⟨hx,hy⟩)
    (fun U => swapSecond_mul L R _ _ (Pattern.layer_agrees B firstSlot j U))

/-- Cardinality uses the two copies in each prime layer. -/
def tableOrder :=
  7^(Family.exponent A firstSlot) * 7^(Family.exponent A firstSlot) *
  (13^(Family.exponent B firstSlot) * 13^(Family.exponent B firstSlot)) * 3

lemma source_card : Nat.card (sourceTable A B j) = tableOrder A B := by
  rw [Synch.source_order]
  change Nat.card (Table A firstSlot j 0 × Table A firstSlot j 1) *
    Nat.card (Table B firstSlot j 0 × Table B firstSlot j 1) * 3 = _
  rw [Nat.card_prod, Nat.card_prod, order, order, order, order, ZMod.card, ZMod.card]
  rfl

lemma target_card : Nat.card (targetTable A B j) = tableOrder A B := by
  rw [Synch.target_order, ← Synch.source_order]
  exact source_card A B j

theorem tableOrder_pos : 2 < tableOrder A B := by
  have h₁ : 0 < 7^(Family.exponent A firstSlot) := Nat.pow_pos (by decide)
  have h₂ : 0 < 13^(Family.exponent B firstSlot) := Nat.pow_pos (by decide)
  have h := Nat.mul_pos (Nat.mul_pos h₁ h₁) (Nat.mul_pos h₂ h₂)
  unfold tableOrder
  omega

@[instance_reducible] def sourceFintype : Fintype (sourceTable A B j) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [source_card]; have := tableOrder_pos A B; omega))

@[instance_reducible] def targetFintype : Fintype (targetTable A B j) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [target_card]; have := tableOrder_pos A B; omega))

end PersistentTrace.Fourier
