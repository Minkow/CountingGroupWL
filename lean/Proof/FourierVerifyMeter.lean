module
public import Proof.FourierVerifyWork
public import Proof.FourierVerifySigns

@[expose] public section

/-! Compositional counting for the script checker. -/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
open Machine

structure Meter (bound : ℕ) where
  ok : Bool
  operations : ℕ
  within : operations ≤ bound

namespace Meter
variable {A : Type} {b c : ℕ}

def grow (h : b ≤ c) (m : Meter b) : Meter c := ⟨m.ok, m.operations, m.within.trans h⟩
def negate (m : Meter b) : Meter b := ⟨!m.ok, m.operations, m.within⟩
def accept (b : ℕ) : Meter b := ⟨true, 0, Nat.zero_le _⟩
def reject (b : ℕ) : Meter b := ⟨false, 0, Nat.zero_le _⟩
def both (x : Meter b) (y : Meter c) : Meter (b+c) :=
  ⟨x.ok && y.ok, x.operations+y.operations, Nat.add_le_add x.within y.within⟩

def someCheck (o : Option A) (f : A → Meter b) : Meter b :=
  match o with
  | none => reject b
  | some x => f x

@[simp] theorem some_ok (o : Option A) (f : A → Meter b) :
    (someCheck o f).ok = o.any (fun x => (f x).ok) := by cases o <;> rfl

def every (f : A → Meter b) (xs : List A) : Meter (xs.length*b) :=
  match xs with
  | [] => accept _
  | x::l =>
    let z := both (f x) (every f l)
    ⟨z.ok, z.operations, z.within.trans (by rw [List.length_cons, Nat.succ_mul]; omega)⟩

@[simp] theorem every_ok (f : A → Meter b) (xs : List A) :
    (every f xs).ok = xs.all (fun x => (f x).ok) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [every, both, ih]

def anyCheck (f : A → Meter b) (xs : List A) : Meter (xs.length*b) :=
  negate (every (fun x => negate (f x)) xs)

@[simp] theorem any_ok (f : A → Meter b) (xs : List A) :
    (anyCheck f xs).ok = xs.any (fun x => (f x).ok) := by
  simp [anyCheck, negate]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

end Meter

variable {X S : Type} (F : Type) [Field F] [DecidableEq F] (o : Order X)
variable {w : ℕ}

/-- Covers pair comparison, addition, subtraction and product checks. -/
def checkWidth (w : ℕ) := w*w + 3*w
def checkBudget (n w : ℕ) := testCost n (checkWidth w)

def measured [Fintype S] [DecidableEq S] (P : Machine X F S)
    (cols : List S) (hc : ∀ i, i ∈ cols)
    (h₁ : Fintype.card S ≤ checkWidth w) (h₂ : cols.length ≤ checkWidth w) :
    Meter (checkBudget o.vars.length w) :=
  let t := P.counted cols o
  ⟨t.1, t.2, P.counted_bound cols hc h₁ h₂ o⟩

@[simp] theorem measured_ok [Fintype S] [DecidableEq S] (P : Machine X F S)
    (cols : List S) (hc : ∀ i, i ∈ cols)
    (h₁ : Fintype.card S ≤ checkWidth w) (h₂ : cols.length ≤ checkWidth w) :
    (measured F o P cols hc h₁ h₂).ok = P.zeroTest cols o :=
  P.counted_eq cols hc o

variable (u v z : Word X w)

def eqM : Meter (checkBudget o.vars.length w) :=
  measured F o ((machine F u).sum (negative F v)) (pairs w) covered_pair
    (by simp [Fintype.card_sum, checkWidth]; omega)
    (by rw [(sizes w).1]; unfold checkWidth; omega)

def addM : Meter (checkBudget o.vars.length w) :=
  measured F o (((machine F u).sum (machine F v)).sum (negative F z)) (triples w)
    covered_triple (by simp [Fintype.card_sum, checkWidth]; omega)
    (by rw [(sizes w).2.1]; unfold checkWidth; omega)

def subM : Meter (checkBudget o.vars.length w) :=
  measured F o (((machine F u).sum (negative F v)).sum (negative F z))
    (triples w) covered_triple (by simp [Fintype.card_sum, checkWidth]; omega)
    (by rw [(sizes w).2.1]; unfold checkWidth; omega)

def mulM : Meter (checkBudget o.vars.length w) :=
  measured F o ((tensor F u v).sum (negative F z)) (products w)
    covered_product (by simp [Fintype.card_sum, Fintype.card_prod, checkWidth]; omega)
    (by rw [(sizes w).2.2]; unfold checkWidth; omega)

@[simp] theorem eqM_ok : (eqM F o u v).ok = equal F o u v := by
  simp only [eqM, measured_ok, equal, negative_eq]

@[simp] theorem addM_ok : (addM F o u v z).ok = addOK F o u v z := by
  simp only [addM, measured_ok, addOK, negative_eq]

@[simp] theorem subM_ok : (subM F o u v z).ok = subOK F o u v z := by
  simp only [subM, measured_ok, subOK, negative_eq]

@[simp] theorem mulM_ok : (mulM F o u v z).ok = mulOK F o u v z := by
  simp only [mulM, measured_ok, mulOK, negative_eq, tensor_eq]

section
open Meter
variable {F : Type} [Field F] [DecidableEq F] (C : System X F)
  (book : List (Word X C.width)) {L : ℕ}

abbrev budget := checkBudget C.order.vars.length C.width
abbrev premiseCost := (book.length+1)*budget C

def runM (s : List (Line X C.width L)) (z : Word X C.width) :
    Action X C.width L → Meter (premiseCost C book)
  | none => grow (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (anyCheck (fun u => eqM F C.order u z) book)
  | some (i,.inl (false,j)) =>
    grow (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (someCheck s[i.val]? fun u => someCheck s[j.val]? fun v => addM F C.order u.1 v.1 z)
  | some (i,.inl (true,j)) =>
    grow (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (someCheck s[i.val]? fun u => someCheck s[j.val]? fun v => subM F C.order u.1 v.1 z)
  | some (i,.inr m) =>
    grow (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (someCheck s[i.val]? fun u => mulM F C.order u.1 m z)

@[simp] theorem runM_ok (s : List (Line X C.width L)) (z : Word X C.width)
    (a : Action X C.width L) :
    (runM C book s z a).ok = run C book s z a := by
  rcases a with _ | ⟨i, ⟨_|_,j⟩ | m⟩ <;> simp only [runM, grow, run, any_ok,
    some_ok, eqM_ok, addM_ok, subM_ok, mulM_ok]

def work (n w b l : ℕ) := l * ((l+b+1)*checkBudget n w)

theorem more (n w b l : ℕ) :
    work n w b l + l*checkBudget n w + (b+1)*checkBudget n w ≤ work n w b (l+1) := by
  unfold work
  rw [Nat.succ_mul l]
  have h : (l+b+1)*checkBudget n w ≤ (l+1+b+1)*checkBudget n w :=
    Nat.mul_le_mul_right _ (by omega)
  rw [add_assoc, ← add_mul, ← add_assoc l b 1]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) h

def verifyM (s : List (Line X C.width L)) :
    Meter (work C.order.vars.length C.width book.length s.length) :=
  match s with
  | [] => accept _
  | p::l =>
    let a := verifyM l
    let b := every (fun u => negate (eqM F C.order u.1 p.1)) l
    grow (more _ _ _ _) (both (both a b) (runM C book l p.1 p.2))

theorem verifyM_ok (s : List (Line X C.width L)) :
    (verifyM C book s).ok = verify C book s := by
  induction s with
  | nil => rfl
  | cons p l ih =>
    simp only [verifyM, verify, grow, both, ih, every_ok, negate, eqM_ok, runM_ok]

theorem work_mono {n w b c l L : ℕ} (hb : b ≤ c) (hl : l ≤ L) :
    work n w b l ≤ work n w c L := by
  unfold work
  exact Nat.mul_le_mul hl (Nat.mul_le_mul_right _ (by omega))

theorem verified {s : List (Line X C.width L)} (h : Inputs C book) :
    (verifyM C book s).ok = true → C.Script (lines C s) := by
  rw [verifyM_ok]
  exact verify_sound h

theorem certified {b : ℕ} (h : Inputs C book) (hb : book.length ≤ b)
    {l : List (Fn X F)} (hl : C.Script l) (hL : l.length ≤ L) :
    ∃ s : Files X C.width L, lines C s.val = l ∧
      (verifyM C book s.val).ok = true ∧
      (verifyM C book s.val).operations ≤ work C.order.vars.length C.width b L ∧
      ∃ bits : Bits (proofBits C.order.vars.length C.width L),
        ∀ d : Files X C.width L, serialize C.order C.width L d = bits ↔ d = s := by
  obtain ⟨bits, s, ⟨he, hv, e⟩, _⟩ := (serialized_script h hL).mp hl
  exact ⟨s, e, (verifyM_ok _ _ _).trans hv,
    (verifyM C book s.val).within.trans (work_mono hb s.property),
    bits, fun d => by rw [← he]; exact (serialize _ _ _).injective.eq_iff⟩

end
end PersistentTrace.RO.Tape
