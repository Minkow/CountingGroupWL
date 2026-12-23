module
public import Proof.FourierVerifyBooks
public import Proof.FourierVerifyMeter

@[expose] public section

/-!
The complete refutation check, including the terminal constant 1.
The checker takes the public input list and common variable order as
parameters. It does not enumerate Boolean inputs.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
open Meter
variable {X F : Type} [Field F] [DecidableEq F] [DecidableEq X] {L : ℕ}
    (C : System X F) (book : List (Word X C.width))

def terminal (s : List (Line X C.width L)) : Meter (budget C) :=
  someCheck s.head? fun p => eqM F C.order p.1 (gate C.width ∅)

theorem terminal_iff (s : List (Line X C.width L)) :
    (terminal C s).ok = true ↔ ∃ l, lines C s = 1 :: l := by
  cases s with
  | nil => simp [terminal, lines]
  | cons p s =>
    simp [terminal, lines, equal_iff, gate_value F C.order C.positive]

def totalWork (n w b l : ℕ) := work n w b l + checkBudget n w

def refute (s : List (Line X C.width L)) :
    Meter (totalWork C.order.vars.length C.width book.length s.length) :=
  both (verifyM C book s) (terminal C s)

theorem refute_sound (h : Inputs C book) (s : List (Line X C.width L))
    (hs : (refute C book s).ok = true) :
    ∃ l, lines C s = 1::l ∧ C.Script (1::l) := by
  rw [refute, both] at hs
  obtain ⟨hv, he⟩ := Bool.and_eq_true _ _ |>.mp hs
  obtain ⟨l, e⟩ := (terminal_iff C s).mp he
  exact ⟨_, e, e ▸ verified C book h hv⟩

theorem refute_complete (h : Inputs C book) {l : List (Fn X F)}
    (hl : C.Script (1::l)) (hL : (1::l).length ≤ L) :
    ∃ s : Files X C.width L, lines C s.val = 1::l ∧ (refute C book s.val).ok = true := by
  obtain ⟨s, e, hv, _⟩ := certified _ _ h le_rfl hl hL
  exact ⟨s, e, Bool.and_eq_true _ _ |>.mpr ⟨hv, (terminal_iff C s.val).mpr ⟨_, e⟩⟩⟩

theorem refute_bound {b : ℕ} (hb : book.length ≤ b) (s : Files X C.width L) :
    (refute C book s.val).operations ≤ totalWork C.order.vars.length C.width b L :=
  (refute C book s.val).within.trans
    (Nat.add_le_add_right (work_mono hb s.property) _)

/-- The largest input book length required by either ordinary instance. -/
def publicBudget (n : ℕ) := 1 + 2*n + n^2 + (n+1)^3

theorem public_table (n : ℕ) : 1 + 2*n + n^2 + n^3 ≤ publicBudget n :=
  Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.le_succ _) _) _

theorem public_graph (n : ℕ) : 1 + 2*n + n^2 + n^2 ≤ publicBudget n :=
  Nat.add_le_add_left ((Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3))) _

end PersistentTrace.RO.Tape
