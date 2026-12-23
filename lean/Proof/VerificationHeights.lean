module
public import Proof.VerificationHeightsTape
public import Proof.Resources
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform scalar size for the signed rational binary verifier

This bound holds on the entire fixed-length bit domain. The public
input book and the submitted file need no validity hypothesis.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape.Heights

theorem bitBound_formula (n w : ℕ) :
    bitBound n w = 8 * (w*w + 3*w) * (w*w + 3*w + 2) * (n+2) + 13 := by
  unfold bitBound exponent Pivot.height checkWidth
  dsimp only
  ring

def SignsOK (n w : ℕ) : Prop :=
  ∀ s t : Sign, Small n w (read ℚ s) ∧ Small n w (read ℚ (negateSign s)) ∧
    Small n w (read ℚ (productSign s t)) ∧ Small n w (-read ℚ s) ∧
    Small n w (read ℚ s * read ℚ t)

theorem signs_ok (n w : ℕ) : SignsOK n w := by
  intro s t
  rw [negateSign_read, productSign_read]
  have h : Signed (read ℚ s) := read_ok _
  have k : Signed (read ℚ t) := read_ok _
  exact ⟨small_sign h, small_sign h.neg, small_sign (h.mul k),
    small_sign h.neg, small_sign (h.mul k)⟩

variable {X : Type} [DecidableEq X] (C : System X ℚ) (book : List (Word X C.width))
  (L : ℕ) (u : Bits (proofBits C.order.vars.length C.width L))

/-- The recorded comparisons recover both observable fields of the
checker. Their individual charges sum to the original operations count. -/
structure BinaryOK : Prop where
  signs : SignsOK C.order.vars.length C.width
  observed : (binaryPlan C book L u).observe C.order = project (binary C book L u)
  charges : (binary C book L u).operations =
    ((binaryPlan C book L u).calls.map fun c => (c.result C.order).2).sum
  work : (binary C book L u).operations ≤ totalWork C.order.vars.length C.width book.length L
  safe : ∀ c ∈ (binaryPlan C book L u).calls, c.Safe C.order
  noncanonical : serialize C.order C.width L ((deserialize C.order C.width L).run u) ≠ u →
    (binaryPlan C book L u).calls = [] ∧ project (binary C book L u) = (false,0)

theorem binary_heights : BinaryOK C book L u := by
  have h := binary_observe C book L u
  refine ⟨signs_ok _ _, h, ?_, (binary C book L u).within,
    fun c _ => c.safe C.order, ?_⟩
  · exact (congrArg Prod.snd h.symm).trans (Plan.charges _ _)
  · intro hu
    rw [← h]
    simp only [binaryPlan, ite_eq_right hu, Plan.calls, Plan.observe, and_self]

end PersistentTrace.RO.Tape.Heights

noncomputable section
namespace PersistentTrace.Resources
open Polynomial RO RO.Tape RO.Tape.Heights RO.Pivot Native Fourier
open scoped Polynomial

/-- Both dimensions can themselves be polynomial functions of a
common size parameter. -/
def scalarPolynomial (n w : ℕ[X]) : ℕ[X] :=
  let s := w*w + 3*w
  let b := s*(n+1)
  2 * (4 * ((s+b)*s + 2*s + 2*b + 1) + 1) + 3

theorem scalarPolynomial_eval (n w : ℕ[X]) (m : ℕ) :
    (scalarPolynomial n w).eval m = bitBound (n.eval m) (w.eval m) := by
  simp [scalarPolynomial, bitBound, exponent, height, checkWidth]

def scalarBits (w : ℕ) : ℕ[X] := scalarPolynomial X (C w)

@[simp] theorem scalarBits_eval (n w : ℕ) :
    (scalarBits w).eval n = bitBound n w := by
  simp [scalarBits, scalarPolynomial_eval]

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {q D : ℕ}

/-- The rational specialization keeps the very same input book and
acceptance witnesses as the resource theorem. The scalar guarantee
also applies to rejected strings. -/
def VerifiedHeights (extra : MvPolynomial (A × B) ℚ → Prop) (q D : ℕ) : Prop :=
  let m := Fintype.card (A × B)
  let L := proofLines D m
  let w := room q
  w ≤ 32 * q^3 ∧
  ∀ o : RO.Order (A × B), ∃ (hw : 1 ≤ w) (book : List (Word (A × B) w)),
    let c := program o w hw extra
    Checked c L book ∧
    proofBits o.vars.length w L ≤ (encoding w D).eval m ∧
    book.length * (wordBits o.vars.length w + 1) ≤ (publicBits w).eval m ∧
    bitBound o.vars.length w = (scalarBits w).eval m ∧
    ∀ [DecidableEq (A × B)],
      (∃ u, (binary c book L u).ok = true) ∧
      (∀ u, (binary c book L u).ok = true → ¬ ∃ s, Satisfies (Input extra) s) ∧
      ∀ u, (binary c book L u).operations ≤ (operations w D).eval m ∧ BinaryOK c book L u

theorem Verified.heights {extra : MvPolynomial (A × B) ℚ → Prop}
    (h : Verified extra q D) : VerifiedHeights extra q D := by
  refine ⟨h.1, fun o => ?_⟩
  obtain ⟨hw, book, hc, he, hp, hrun⟩ := h.2 o
  refine ⟨hw, book, hc, he, hp, ?_, ?_⟩
  · rw [order_length, scalarBits_eval]
  · intro _
    obtain ⟨ha, hs, ho⟩ := @hrun inferInstance inferInstance
    exact ⟨ha, hs, fun u => ⟨ho u, binary_heights _ _ _ _⟩⟩

theorem verified_heights {extra : MvPolynomial (A × B) ℚ → Prop}
    (h : BitScripts extra q D) (hq : 0 < q) : VerifiedHeights extra q D :=
  (verified h hq).heights

end PersistentTrace.Resources
