module
public import Proof.PublicInputs
public import Proof.VerificationHeights

@[expose] public section

/-! Quantitative verification using only the list generated from the input.
The full field-operation count is kept even on a rejected file. -/
noncomputable section
namespace PersistentTrace.Resources
open Native RO RO.Tape
set_option autoImplicit false
variable {A B K : Type} [Fintype A] [Fintype B] [Field K] [Nonempty A] [Nonempty B]
  {q D : ℕ} {extra : MvPolynomial (A × B) K → Prop}
  {o : RO.Order (A × B)} {hw : 1 ≤ room q}

def Direct (D : ℕ) (p : Public (program o (room q) hw extra)) : Prop :=
  let n := Fintype.card (A × B)
  let t := proofLines D n
  room q ≤ 32 * q^3 ∧
  proofBits o.vars.length (room q) t ≤ (encoding (room q) D).eval n ∧
  p.entries.length * (wordBits o.vars.length (room q) + 1) ≤ (publicBits (room q)).eval n ∧
  ∀ [DecidableEq K] [DecidableEq (A × B)],
    (∃ u, (p.check t u).ok = true) ∧
    (∀ u, (p.check t u).ok = true → ¬ ∃ s, Satisfies (Input extra) s) ∧
    ∀ u, (p.check t u).operations ≤ (operations (room q) D).eval n

theorem Verified.direct (h : Verified extra q D) (p : Public (program o (room q) hw extra)) :
    Direct D p := by
  let t := proofLines D (Fintype.card (A × B))
  obtain ⟨hw',b,hb,hl,_,ha⟩ := h.2 o
  refine ⟨h.1,hl,?_,?_⟩
  · have hs : p.entries.length ≤ publicBudget o.vars.length := p.size
    rw [order_length] at hs
    rw [order_length, public_eval]
    exact Nat.mul_le_mul_right _ hs
  intro _ _
  obtain ⟨⟨u,hu⟩,_,_⟩ := ha
  refine ⟨⟨u,(p.exactInput.same_answer hb.inputs t u).trans hu⟩,?_,?_⟩
  · intro u hu
    obtain ⟨_,proof⟩ := p.sound hu
    exact script_refutes proof
  · intro u
    rw [operations_eval]
    have charge := p.charge t u
    change (p.check t u).operations ≤
      totalWork o.vars.length (room q) (publicBudget o.vars.length) t at charge
    simpa only [order_length,t] using charge

def ForTables (A B : Type) [Group A] [Group B] [Fintype A] [Fintype B] (q D : ℕ) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq A] [DecidableEq B] (o : RO.Order (A × B)),
    Direct D (tableInputs K o (room_two q))) ∧
  VerifiedHeights (triple (A := A) (B := B) (F := ℚ)) q D

def ForGraphs (G : SimpleGraph A) (H : SimpleGraph B) (q D : ℕ) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq A] [DecidableEq B]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (o : RO.Order (A × B)),
    Direct D (graphInputs K o (room_two q) G H)) ∧
  VerifiedHeights (Native.pair (F := ℚ) G H) q D

theorem tables [Group A] [Group B]
    (h : ∀ (K : Type) [Field K], Verified (triple (A := A) (B := B) (F := K)) q D) :
    ForTables A B q D :=
  ⟨fun K _ _ _ o => (h K).direct (tableInputs _ o _), (h ℚ).heights⟩

theorem graphs {G : SimpleGraph A} {H : SimpleGraph B}
    (h : ∀ (K : Type) [Field K], Verified (Native.pair (F := K) G H) q D) :
    ForGraphs G H q D :=
  ⟨fun K _ _ _ _ _ o => (h K).direct (graphInputs _ o _ _ _), (h ℚ).heights⟩

end PersistentTrace.Resources
