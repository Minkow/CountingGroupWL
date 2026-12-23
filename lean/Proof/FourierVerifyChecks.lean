module
public import Proof.FourierVerifyTape

@[expose] public section

/-! Equality and inference checks use the same variable order for every
operand, including the supplied multiplication program. -/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape

variable {X : Type} {w : ℕ}

def singles (w : ℕ) := List.finRange w
def pairs (w : ℕ) := ((singles w).map (Sum.inl (β := Fin w))) ++ (singles w).map Sum.inr
def triples (w : ℕ) :=
  ((pairs w).map (Sum.inl (β := Fin w))) ++ (singles w).map Sum.inr
def products (w : ℕ) :=
  (((singles w) ×ˢ (singles w)).map (Sum.inl (β := Fin w))) ++ (singles w).map Sum.inr

theorem covered_pair (i : Fin w ⊕ Fin w) : i ∈ pairs w := by
  cases i <;> simp [pairs, singles]

theorem covered_triple (i : (Fin w ⊕ Fin w) ⊕ Fin w) : i ∈ triples w := by
  cases i <;> simp [triples, singles, covered_pair]

theorem covered_product (i : (Fin w × Fin w) ⊕ Fin w) : i ∈ products w := by
  rcases i with ⟨i,j⟩|i <;> simp [products, singles]

theorem sizes (w : ℕ) :
    (pairs w).length = 2*w ∧ (triples w).length = 3*w ∧ (products w).length = w*w+w := by
  simp [triples, pairs, products, singles, List.length_product]
  omega

variable (F : Type) [Field F] [DecidableEq F] (o : Order X) (u v z : Word X w)

def equal : Bool :=
  ((machine F u).sum (machine F v).opposite).zeroTest (pairs w) o

def addOK : Bool :=
  (((machine F u).sum (machine F v)).sum (machine F z).opposite).zeroTest (triples w) o

def subOK : Bool :=
  (((machine F u).sum (machine F v).opposite).sum
    (machine F z).opposite).zeroTest (triples w) o

def mulOK : Bool :=
  (((machine F u).prod (machine F v)).sum (machine F z).opposite).zeroTest (products w) o

theorem equal_iff : equal F o u v = true ↔ value F o u = value F o v := by
  rw [equal, Machine.zeroTest_iff _ _ covered_pair, Machine.sum_eval, Machine.opposite_eval,
    ← sub_eq_add_neg, sub_eq_zero]
  rfl

theorem addOK_iff :
    addOK F o u v z = true ↔ value F o u + value F o v = value F o z := by
  rw [addOK, Machine.zeroTest_iff _ _ covered_triple, Machine.sum_eval, Machine.sum_eval,
    Machine.opposite_eval, ← sub_eq_add_neg, sub_eq_zero]
  rfl

theorem subOK_iff :
    subOK F o u v z = true ↔ value F o u - value F o v = value F o z := by
  rw [subOK, Machine.zeroTest_iff _ _ covered_triple, Machine.sum_eval, Machine.sum_eval,
    Machine.opposite_eval, Machine.opposite_eval, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero]
  rfl

theorem mulOK_iff :
    mulOK F o u v z = true ↔ value F o u * value F o v = value F o z := by
  rw [mulOK, Machine.zeroTest_iff _ _ covered_product, Machine.sum_eval, Machine.prod_eval,
    Machine.opposite_eval, ← sub_eq_add_neg, sub_eq_zero]
  rfl

end PersistentTrace.RO.Tape
