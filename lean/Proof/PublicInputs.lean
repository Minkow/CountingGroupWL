module
public import Proof.Resources

@[expose] public section

/-!
# Public inputs and binary files

The only instance-specific data required are the two multiplication
tables or the two adjacency relations. We generate the reference list
from these and the fixed order. The accepted strings are unchanged if
a verifier uses another exact list for the very same input equations.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape

variable {X K : Type} [Field K] {C : System X K} {L : ℕ}
  {b d : List (Word X C.width)}

section
variable [DecidableEq K]

theorem Inputs.action (hb : Inputs C b) (hd : Inputs C d)
    (s : List (Line X C.width L)) (z : Word X C.width) (a : Action X C.width L) :
    run C b s z a = run C d s z a := by
  rcases a with _ | ⟨i, ⟨_|_,j⟩ | m⟩
  · apply Bool.eq_iff_iff.mpr
    simpa only [run, List.any_eq_true, equal_iff] using (hb z).symm.trans (hd z)
  all_goals rfl

theorem Inputs.script (hb : Inputs C b) (hd : Inputs C d)
    (s : List (Line X C.width L)) :
    verify C b s = verify C d s := by
  induction s with
  | nil => rfl
  | cons p s ih => rw [verify, verify, ih, hb.action hd]

theorem Inputs.same_answer [DecidableEq X] (hb : Inputs C b) (hd : Inputs C d)
    (L : ℕ) (u : Bits (proofBits C.order.vars.length C.width L)) :
    (binary C b L u).ok = (binary C d L u).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [binary_iff,binary_iff]
  apply exists_congr
  intro s
  simp only [refute,Meter.both,verifyM_ok,hb.script hd]

end

/-- A finite list of public equations, verified independently of the proof. -/
structure Public (C : System X K) where
  entries : List (Word X C.width)
  exactInput : Inputs C entries
  size : entries.length ≤ publicBudget C.order.vars.length

variable [DecidableEq X] [DecidableEq K]

def Public.check (p : Public C) (L : ℕ) (u : Bits (proofBits C.order.vars.length C.width L)) :=
  binary C p.entries L u

theorem Public.invariant (p r : Public C) (L : ℕ)
    (u : Bits (proofBits C.order.vars.length C.width L)) :
    (p.check L u).ok = (r.check L u).ok :=
  p.exactInput.same_answer r.exactInput _ _

theorem Public.charge (p : Public C) (L : ℕ)
    (u : Bits (proofBits C.order.vars.length C.width L)) :
    (p.check L u).operations ≤
      totalWork C.order.vars.length C.width (publicBudget C.order.vars.length) L :=
  (p.check L u).within.trans (Nat.add_le_add_right (work_mono p.size le_rfl) _)

theorem Public.sound (p : Public C) {u : Bits (proofBits C.order.vars.length C.width L)}
    (h : (p.check L u).ok = true) :
    ∃ l, C.Script (1::l) := by
  obtain ⟨_,_,l,_,hl⟩ := binary_sound _ _ L p.exactInput u h
  exact ⟨l,hl⟩

end PersistentTrace.RO.Tape

namespace PersistentTrace.Native
open RO Tape
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [DecidableEq A] [DecidableEq B] {w L : ℕ} (K : Type) [Field K]
  (o : RO.Order (A × B)) (hw : 2 ≤ w)

def graphInputs (G : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Public (program o w (by omega) (pair (F := K) G H)) where
  entries := graphBook o G H w
  exactInput := fun c => ((graphs_exact G H).interpreted (value K o c)).trans
    (graphBook_exact o G H K (by omega) hw c)
  size := (graphBook_size _ _ _ _).trans (public_graph _)

def tableInputs [Group A] [Group B] :
    Public (program o w (by omega) (triple (F := K))) where
  entries := tableBook o w
  exactInput := fun c => (tables_exact.interpreted (value K o c)).trans
    (tableBook_exact o K (by omega) hw c)
  size := (tableBook_size _ _).trans (public_table _)

variable [DecidableEq K]

theorem reject_graph {G : SimpleGraph A} {H : SimpleGraph B}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (L : ℕ) (u : Bits (proofBits o.vars.length w L)) :
    ((graphInputs K o hw G H).check L u).ok = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,hl⟩ := (graphInputs K o hw G H).sound h
  exact script_refutes hl ⟨matrix e.toEquiv,(graph_solutions G H).mpr ⟨e,rfl⟩⟩

theorem reject_table [Group A] [Group B] (e : A ≃* B)
    (L : ℕ) (u : Bits (proofBits o.vars.length w L)) :
    ((tableInputs K o hw).check L u).ok = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,hl⟩ := (tableInputs K o hw).sound h
  exact script_refutes hl ⟨matrix e.toEquiv,table_solutions.mpr ⟨e,rfl⟩⟩

end PersistentTrace.Native
