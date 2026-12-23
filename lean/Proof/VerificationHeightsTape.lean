module
public import Proof.VerificationHeightsMachine
public import Proof.FourierVerifyDecode

@[expose] public section

/-!
# Comparisons charged by the binary checker

A comparison carries the actual signed words. Both the observation and
the scalar condition use the same machine and the same column order.
The plan retains every charged call, including the full book search
and all earlier-line comparisons.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape.Heights
variable {X : Type} {w L : ℕ}

inductive Comparison (X : Type) (w : ℕ)
  | equal (u v : Word X w)
  | add (u v z : Word X w)
  | sub (u v z : Word X w)
  | mul (u v z : Word X w)

namespace Comparison

def withMachine {T : Type}
    (f : ∀ {S : Type} [Fintype S] [DecidableEq S], Machine X ℚ S → List S → T) :
    Comparison X w → T
  | .equal u v => f ((machine ℚ u).sum (negative ℚ v)) (pairs w)
  | .add u v z => f (((machine ℚ u).sum (machine ℚ v)).sum (negative ℚ z)) (triples w)
  | .sub u v z => f (((machine ℚ u).sum (negative ℚ v)).sum (negative ℚ z)) (triples w)
  | .mul u v z => f ((tensor ℚ u v).sum (negative ℚ z)) (products w)

def result (o : Order X) (c : Comparison X w) : Bool × ℕ :=
  c.withMachine (fun P cols => P.counted cols o)

def Safe (o : Order X) (c : Comparison X w) : Prop :=
  c.withMachine (fun P cols => MachineOK o.vars.length w o P cols)

theorem safe (o : Order X) (c : Comparison X w) : c.Safe o := by
  cases c <;> simp only [Safe, withMachine]
  · exact machine_ok _ _ o covered_pair
      (by simp [Fintype.card_sum, checkWidth]; omega)
      (by rw [(sizes w).1]; unfold checkWidth; omega)
  · exact machine_ok _ _ o covered_triple
      (by simp [Fintype.card_sum, checkWidth]; omega)
      (by rw [(sizes w).2.1]; unfold checkWidth; omega)
  · exact machine_ok _ _ o covered_triple
      (by simp [Fintype.card_sum, checkWidth]; omega)
      (by rw [(sizes w).2.1]; unfold checkWidth; omega)
  · exact machine_ok _ _ o covered_product
      (by simp [Fintype.card_sum, Fintype.card_prod, checkWidth]; omega)
      (by rw [(sizes w).2.2]; unfold checkWidth; omega)

end Comparison

inductive Plan (X : Type) (w : ℕ)
  | done (b : Bool)
  | check (c : Comparison X w)
  | neg (p : Plan X w)
  | both (p q : Plan X w)

def project {b : ℕ} (m : Meter b) : Bool × ℕ := (m.ok, m.operations)

namespace Comparison
variable (o : Order X) (u v z : Word X w)

theorem result_equal : (equal u v).result o = project (eqM ℚ o u v) := rfl

theorem result_add : (add u v z).result o = project (addM ℚ o u v z) := rfl

theorem result_sub : (sub u v z).result o = project (subM ℚ o u v z) := rfl

theorem result_mul : (mul u v z).result o = project (mulM ℚ o u v z) := rfl

end Comparison

namespace Plan
variable {A : Type} {b d : ℕ} {o : Order X}

def observe (o : Order X) : Plan X w → Bool × ℕ
  | .done y => (y,0)
  | .check c => c.result o
  | .neg p => (!(p.observe o).1, (p.observe o).2)
  | .both p q => ((p.observe o).1 && (q.observe o).1, (p.observe o).2 + (q.observe o).2)

def calls : Plan X w → List (Comparison X w)
  | .done _ => []
  | .check c => [c]
  | .neg p => p.calls
  | .both p q => p.calls ++ q.calls

theorem charges (o : Order X) (p : Plan X w) :
    (p.observe o).2 = (p.calls.map fun c => (c.result o).2).sum := by
  induction p with
  | done => rfl
  | check => simp [observe, calls]
  | neg p ih => exact ih
  | both p q ih ij => simp only [observe, calls, List.map_append, List.sum_append, ih, ij]

def every (f : A → Plan X w) : List A → Plan X w
  | [] => .done true
  | a::l => .both (f a) (every f l)

def optional (a : Option A) (f : A → Plan X w) : Plan X w :=
  match a with
  | none => .done false
  | some x => f x

theorem observe_neg {p : Plan X w} {m : Meter b} (h : p.observe o = project m) :
    (neg p).observe o = project m.negate := by rw [observe, h]; rfl

theorem observe_both {p q : Plan X w} {m : Meter b} {k : Meter d}
    (hp : p.observe o = project m) (hq : q.observe o = project k) :
    (both p q).observe o = project (m.both k) := by rw [observe, hp, hq]; rfl

theorem observe_every {f : A → Plan X w} {g : A → Meter b}
    (hf : ∀ a, (f a).observe o = project (g a)) (l : List A) :
    (every f l).observe o = project (Meter.every g l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact observe_both (hf a) ih

theorem observe_optional {f : A → Plan X w} {g : A → Meter b}
    (a : Option A) (hf : ∀ x, (f x).observe o = project (g x)) :
    (optional a f).observe o = project (Meter.someCheck a g) := by
  cases a with
  | none => rfl
  | some x => exact hf x

end Plan

def actionPlan (book : List (Word X w)) (s : List (Line X w L)) (z : Word X w) :
    Action X w L → Plan X w
  | none => .neg (Plan.every (fun u => .neg (.check (.equal u z))) book)
  | some (i,.inl (false,j)) =>
    Plan.optional s[i.val]? fun u => Plan.optional s[j.val]? fun v => .check (.add u.1 v.1 z)
  | some (i,.inl (true,j)) =>
    Plan.optional s[i.val]? fun u => Plan.optional s[j.val]? fun v => .check (.sub u.1 v.1 z)
  | some (i,.inr m) =>
    Plan.optional s[i.val]? fun u => .check (.mul u.1 m z)

def scriptPlan (book : List (Word X w)) : List (Line X w L) → Plan X w
  | [] => .done true
  | p::s => .both (.both (scriptPlan book s)
      (Plan.every (fun u => .neg (.check (.equal u.1 p.1))) s)) (actionPlan book s p.1 p.2)

variable (C : System X ℚ) (book : List (Word X C.width))

private theorem project_grow {b d : ℕ} (h : b ≤ d) (m : Meter b) :
    project (Meter.grow h m) = project m := rfl

theorem action_observe (s : List (Line X C.width L)) (z : Word X C.width)
    (a : Action X C.width L) :
    (actionPlan book s z a).observe C.order = project (runM C book s z a) := by
  rcases a with _ | ⟨i, ⟨_|_,j⟩ | m⟩ <;> rw [actionPlan, runM, project_grow]
  · unfold Meter.anyCheck
    apply Plan.observe_neg
    apply Plan.observe_every
    intro u
    rfl
  · apply Plan.observe_optional
    intro u
    apply Plan.observe_optional
    intro v
    rfl
  · apply Plan.observe_optional
    intro u
    apply Plan.observe_optional
    intro v
    rfl
  · apply Plan.observe_optional
    intro u
    rfl

theorem script_observe (s : List (Line X C.width L)) :
    (scriptPlan book s).observe C.order = project (verifyM C book s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [scriptPlan, verifyM, project_grow]
    apply Plan.observe_both _ (action_observe C book s p.1 p.2)
    apply Plan.observe_both ih
    apply Plan.observe_every
    intro u
    rfl

variable [DecidableEq X]

def filePlan (book : List (Word X w)) (s : List (Line X w L)) : Plan X w :=
  .both (scriptPlan book s)
    (Plan.optional s.head? fun p => .check (.equal p.1 (gate w ∅)))

theorem file_observe (s : List (Line X C.width L)) :
    (filePlan book s).observe C.order = project (refute C book s) := by
  unfold filePlan refute terminal
  apply Plan.observe_both (script_observe C book s)
  apply Plan.observe_optional
  intro p
  rfl

variable (L : ℕ)

def binaryPlan (u : Bits (proofBits C.order.vars.length C.width L)) : Plan X C.width :=
  let s := (deserialize C.order C.width L).run u
  if serialize C.order C.width L s = u then filePlan book s.val else .done false

theorem binaryPlan_serialized (s : Files X C.width L) :
    binaryPlan C book L (serialize C.order C.width L s) = filePlan book s.val := by
  simp only [binaryPlan, roundTrip, ↓reduceIte]

theorem binary_observe (u : Bits (proofBits C.order.vars.length C.width L)) :
    (binaryPlan C book L u).observe C.order = project (binary C book L u) := by
  unfold binaryPlan binary
  dsimp only
  split
  · exact file_observe C book _
  · rfl

end PersistentTrace.RO.Tape.Heights
