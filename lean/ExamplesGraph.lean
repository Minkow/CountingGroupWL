import Proof.PublicInputs

/-!
# A graph proof with the input list generated from adjacency

Take the two-vertex complete graph and the edgeless graph. Name the
permutation variables in the first row x,y and in the second row u,v.
A column conflict or a forbidden edge makes each of xu, xv, yu, yv
zero. For each t in x,y subtract t(u+v-1) from tu+tv. This proves t.
Add x and y, then subtract the first row equation. Every line, including
the two explicit multipliers, has width two.

The control changes only the second graph to the complete graph.
Now xv and yu are allowed. The original input list is regenerated,
so the same proof must fail.
-/
set_option autoImplicit false
namespace GraphExample
open PersistentTrace PersistentTrace.RO PersistentTrace.RO.Tape

abbrev V := Bool
abbrev Bit := V × V
abbrev W := Word Bit 2

def x : Bit := (false, false)
def y : Bit := (false, true)
def u : Bit := (true,  false)
def v : Bit := (true,  true)

def rowOrder : Order Bit := ⟨[x,y,u,v], by decide, by decide⟩
def mixedOrder : Order Bit := ⟨[v,y,x,u], by decide, by decide⟩

/-- Sum the bits in a row, omitting the constant term of its equation. -/
def positiveRow (a : V) : W :=
  let r := rowTape V 2 a
  (r.1, r.2.1, fun i => sign (i.val == 0))

/-- Apply a literal gate directly to one layer of a program. -/
def times (z : Bit) (r : W) : W :=
  (r.1, fun i b j k => if i = z ∧ b = false then sign false else r.2.1 i b j k, r.2.2)

def combine (c : W) (i : Address 14) (sub : Bool) (j : Address 14) : Line Bit 2 14 :=
  (c, some (i, .inl (sub, j)))

/-- Newest first. Address 0 denotes the immediately preceding line.
Both graphs use this one fixed list of commands. -/
def proof : Files Bit 2 14 :=
  ⟨[combine (gate 2 ∅) 1 true 0,
    (rowTape V 2 false, none),
    combine (positiveRow false) 5 false 0,
    combine (gate 2 {y}) 1 true 0,
    (times y (rowTape V 2 true), some (8, .inr (gate 2 {y}))),
    combine (times y (positiveRow true)) 1 false 0,
    (gate 2 {y,v}, none),
    (gate 2 {y,u}, none),
    combine (gate 2 {x}) 1 true 0,
    (times x (rowTape V 2 true), some (3, .inr (gate 2 {x}))),
    combine (times x (positiveRow true)) 1 false 0,
    (gate 2 {x,v}, none),
    (gate 2 {x,u}, none),
    (rowTape V 2 true, none)], le_rfl⟩

def check (o : Order Bit) (H : SimpleGraph V) [DecidableRel H.Adj] : Bool :=
  ((Native.graphInputs ℚ o (w := 2) le_rfl ⊤ H).check 14 (serialize o 2 14 proof)).ok

/-- On the control instance every bit string must be rejected. -/
theorem control (o : Order Bit) (L : ℕ) (b : Bits (proofBits o.vars.length 2 L)) :
    ((Native.graphInputs ℚ o (w := 2) le_rfl ⊤ ⊤).check L b).ok = false :=
  Native.reject_graph ℚ o le_rfl SimpleGraph.Iso.refl L b

#eval do
  unless check rowOrder ⊥ && check mixedOrder ⊥ && !(check rowOrder ⊤) do
    throw (IO.userError "Unexpected result on two graphs")
  IO.println s!"14 lines, width 2, {proofBits 4 2 14} bits. Accepted two orders and rejected the isomorphic control."

end GraphExample
