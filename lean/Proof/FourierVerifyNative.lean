module
public import Proof.FourierAccounting
public import Proof.FourierVerifyDecode
public import Proof.FourierVerifyRationalTest

@[expose] public section

/-!
Bit certificates for the literal polynomial inputs. All instance data
and the order are public. A verification budget includes the input
lookup, the earlier-premise checks, and the final test against 1.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
variable {X K : Type} [Fintype X] [Field K]

structure Checked (C : System X K) (L : ℕ) (book : List (Word X C.width)) : Prop where
  inputs : Inputs C book
  book_size : book.length ≤ publicBudget (Fintype.card X)
  bytes : ∀ s : Files X C.width L, ∃ bits : Bits (proofBits C.order.vars.length C.width L),
    ∀ d : Files X C.width L, serialize C.order C.width L d = bits ↔ d = s
  bit_length : proofBits C.order.vars.length C.width L =
    L * (8*Fintype.card X*C.width^2 + 8*C.width + 2*Nat.clog 2 (L+1) + 4)
  polynomial : proofBits C.order.vars.length C.width L ≤
    L * (8*Fintype.card X*C.width^2 + 8*C.width + 2*L + 4)
  accepted : ∀ [DecidableEq K] [DecidableEq X], ∃ s : Files X C.width L,
    (refute C book s.val).ok = true
  sound : ∀ [DecidableEq K] [DecidableEq X] (s : Files X C.width L),
    (refute C book s.val).ok = true → ∃ l, lines C s.val = 1::l ∧ C.Script (1::l)
  operations : ∀ [DecidableEq K] [DecidableEq X] (s : Files X C.width L),
    (refute C book s.val).operations ≤
      totalWork (Fintype.card X) C.width (publicBudget (Fintype.card X)) L

theorem checked {C : System X K} {L : ℕ} {book : List (Word X C.width)}
    (h : Inputs C book) (hb : book.length ≤ publicBudget (Fintype.card X))
    {l : List (Fn X K)} (hl : C.Script (1::l)) (hL : (1::l).length ≤ L) :
    Checked C L book where
  inputs := h
  book_size := hb
  bytes s := ⟨serialize _ _ _ s, fun _ => (serialize _ _ _).injective.eq_iff⟩
  bit_length := by rw [order_length]; exact exact_cost _ _ _
  polynomial := by rw [order_length]; exact polynomial_cost _ _ _
  accepted := by
    intro _ _
    obtain ⟨s, _, hv⟩ := refute_complete _ _ h hl hL
    exact ⟨s,hv⟩
  sound := by intro _ _ s; exact refute_sound C book h _
  operations := by
    intro _ _ s
    have hw := refute_bound C book hb s
    conv_rhs at hw => rw [order_length]
    exact hw
/-- The same evidence is checkable from the binary string alone.
All fixed-size encodings are parsed and validated against their
canonical re-encoding before the algebraic verifier is run. -/
theorem Checked.binary_certificate {C : System X K} {L : ℕ}
    {book : List (Word X C.width)} (h : Checked C L book)
    [DecidableEq K] [DecidableEq X] :
    (∃ u, (binary C book L u).ok = true) ∧
    (∀ u, (binary C book L u).ok = true → ∃ s : Files X C.width L,
      serialize C.order C.width L s = u ∧ ∃ l, lines C s.val = 1::l ∧ C.Script (1::l)) ∧
    ∀ u, (binary C book L u).operations ≤
      totalWork (Fintype.card X) C.width (publicBudget (Fintype.card X)) L := by
  obtain ⟨s, hs⟩ := h.accepted
  refine ⟨⟨_, (binary_iff _ _ _ _).mpr ⟨s,rfl,hs⟩⟩,
    binary_sound C book L h.inputs, fun u => ?_⟩
  apply (binary C book L u).within.trans
  rw [order_length]
  exact Nat.add_le_add_right (work_mono h.book_size le_rfl) _

/-- Encoding the public input programs separately is polynomial too. -/
theorem Checked.public_bits {C : System X K} {L : ℕ}
    {book : List (Word X C.width)} (h : Checked C L book) :
    ∃ bits : Bits (publicBudget (Fintype.card X) * (wordBits C.order.vars.length C.width + 1)),
      ∀ t : Pack.Bounded (Word X C.width) (publicBudget (Fintype.card X)),
        Pack.list _ (wordPack C.order C.width) t = bits ↔ t.val = book := by
  let e := Pack.list (publicBudget (Fintype.card X)) (wordPack C.order C.width)
  refine ⟨e ⟨book,h.book_size⟩, fun t => ?_⟩
  exact e.injective.eq_iff.trans Subtype.ext_iff
end PersistentTrace.RO.Tape

namespace PersistentTrace.Native
open RO RO.Tape
variable {A B K : Type} [Fintype A] [Fintype B] [Field K] [Nonempty A] [Nonempty B]
  {q D : ℕ}

def BitScripts (extra : MvPolynomial (A × B) K → Prop) (q D : ℕ) : Prop :=
  ∀ o : RO.Order (A × B), ∃ (hw : 1 ≤ room q) (book : List (Word (A × B) (room q))),
    Checked (program o (room q) hw extra) (proofLines D (Fintype.card (A × B))) book

theorem room_two (q : ℕ) : 2 ≤ room q := by
  unfold room
  have : 0 < (q+1)^3 := Nat.pow_pos (Nat.succ_pos q)
  omega

section
variable [Group A] [Group B]

theorem Scripts.table_bits (h : Scripts (triple (F := K) (A := A) (B := B)) q D) :
    BitScripts (triple (F := K) (A := A) (B := B)) q D := by
  classical
  intro o
  obtain ⟨hw, l, hl, hL⟩ := h o
  refine ⟨hw, tableBook o (room q), checked ?_ ?_ hl hL⟩
  · have ht := tableBook_exact o K hw (room_two q)
    exact fun c => (tables_exact.interpreted (value K o c)).trans (ht c)
  · rw [← order_length o]
    exact (tableBook_size _ _).trans (public_table _)
end

theorem Scripts.graph_bits {G : SimpleGraph A} {H : SimpleGraph B}
    (h : Scripts (pair (F := K) G H) q D) :
    BitScripts (pair (F := K) G H) q D := by
  classical
  intro o
  obtain ⟨hw, l, hl, hL⟩ := h o
  refine ⟨hw, graphBook o G H (room q), checked ?_ ?_ hl hL⟩
  · have ht := graphBook_exact o G H K hw (room_two q)
    exact fun c => ((graphs_exact G H).interpreted (value K o c)).trans (ht c)
  · rw [← order_length o]
    exact (graphBook_size _ _ _ _).trans (public_graph _)

end PersistentTrace.Native
