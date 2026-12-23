import Proof.FourierVerifyDecode

/-!
A one-variable contradiction. The input list contains X and 1-X.
Their sum is 1 at both Boolean inputs. The incorrect sum X+X fails at
the false input. Commands are stored with the conclusion first.
Run with `lake env lean ExamplesVerifier.lean`.
-/
namespace VerifierExample
open PersistentTrace.RO PersistentTrace.RO.Tape

def order : Order Unit := ⟨[()], by simp, by simp⟩
def system : System Unit ℚ where
  order := order
  width := 1
  ax f := f = 0 ∨ f = lit ℚ () ∨ f = 1 - lit ℚ ()
  positive := le_rfl
  boolean := Or.inl rfl

def x := gate 1 {()}
def complement : Word Unit 1 :=
  (fun _ => sign true, fun _ b _ _ => sign (!b), fun _ => sign true)
def one := gate 1 (∅ : Finset Unit)
def book := [x, complement, blank Unit 1]

theorem publicInputs : Inputs system book := by
  have hx : value ℚ order x = lit ℚ () := by
    rw [x, gate_value ℚ order le_rfl, mask_single]
  have hy : value ℚ order complement = 1 - lit ℚ () := by
    ext b
    cases hb : b () <;>
      simp [value, Machine.eval, Machine.walk, order, machine, complement, read_sign,
        lit, PersistentTrace.Fourier.bit, hb]
  intro c
  change (value ℚ order c = 0 ∨ value ℚ order c = lit ℚ () ∨
    value ℚ order c = 1 - lit ℚ ()) ↔
      ∃ u ∈ book, value ℚ order u = value ℚ order c
  simp [book, hx, hy, eq_comm, or_assoc, or_comm, or_left_comm]

def file (correct : Bool) : Files Unit 1 3 :=
  ⟨[(one, some (0, .inl (false, if correct then 1 else 0))),
     (x, none), (complement, none)], le_rfl⟩

def encoded := serialize order 1 3 (file true)

/-- The final padding bit must be zero. A parser ignoring
padding would recover exactly the same three lines. -/
def malformed : Bits (proofBits 1 1 3) := fun i =>
  if i.val + 1 = proofBits 1 1 3 then true else encoded i

#eval do
  let valid := (binary system book 3 encoded).ok
  let wrong := (refute system book (file false).val).ok
  let badPadding := (binary system book 3 malformed).ok
  let decoded := (deserialize order 1 3).run malformed
  let sameLines := decide (serialize order 1 3 decoded = encoded)
  unless valid && !wrong && !badPadding && sameLines do
    throw (IO.userError "Unexpected verification result")
  IO.println s!"{proofBits 1 1 3} bits. Accepted X + (1-X). Rejected X + X and nonzero padding."

end VerifierExample
