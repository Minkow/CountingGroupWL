import Proof.EffectiveTest

/-!
# A small executable test of the one-table code

Run with `lake env lean ExamplesGroup.lean` after building Proof.EffectiveTest.

This example uses the cyclic group of order three. It is deliberately
small enough to inspect. It is not a member of the large separating
family. A two-index test rejects this abelian table
because every commutator row is constant.

We then isolate the matrix calculation. The first membership set is
empty, and the second is the whole table. The corresponding spaces
of additive functions are one-dimensional and zero-dimensional.
Taking Q to be the zero space, the additional condition g(T) ⊆ Q
cuts the dimension by one for T equal to the full space. It has no
effect for T equal to zero. These are supplied membership bits for
testing the two outcomes of the elimination stage.

We also execute both fixed signatures on a one-element table.
There is then exactly one candidate for each signature.
-/
set_option autoImplicit false
namespace ExamplesGroup
open PersistentTrace.Encoding.Pattern PersistentTrace.Encoding.Recognition

abbrev Small := Multiplicative (ZMod 3)

def elements : Listing Small :=
  ⟨[.ofAdd 0, .ofAdd 1, .ofAdd 2], by decide, by decide⟩

def memberships (i : Fin 2) (_ : Small) : Bool := i == 1

def compareAt (t : Fin 2) : Comparison :=
  RawTest.compare elements (Listing.fin 2) memberships (fun _ => false) 0 1 t (ZMod 3)

def trivialTable : Listing (Multiplicative (ZMod 1)) :=
  ⟨[.ofAdd 0], by decide, by decide⟩

def checkExamples : IO Unit := do
  let eight := decideTable 3 8 trivialTable
  let eighteen := decideTable 3 18 trivialTable
  unless !eight.value && !eighteen.value do
    throw (IO.userError "Trivial group must fail both tests")
  IO.println "One-element table rejected by both the 91-tag and 201-tag tests."
  let full := tableRun 3 (0 : Fin 2) 1 0 elements
  let strict := compareAt 0
  let equal := compareAt 1
  IO.println s!"Cyclic table accepted = {full.value}"
  IO.println s!"T is full, ranks = ({strict.first}, {strict.second})"
  IO.println s!"T is zero, ranks = ({equal.first}, {equal.second})"
  unless !full.value && strict.first == 2 && strict.second == 3 &&
      equal.first == 2 && equal.second == 2 do
    throw (IO.userError "Unexpected result in the group examples")

#eval checkExamples

end ExamplesGroup
