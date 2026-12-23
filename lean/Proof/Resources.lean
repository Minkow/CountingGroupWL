module
public import Proof.FourierVerifyNative
public import Proof.PortPCCompress
public import Proof.InputSemantics

@[expose] public section

/-! Actual polynomials bounding the line count, encoded length, public
data and arithmetic verification work of the dynamic refutations.
The indeterminate counts native bits. Composition with X² converts all
these bounds to the common size of the two structures. -/
noncomputable section
namespace PersistentTrace.Resources
set_option autoImplicit false
open Polynomial RO RO.Tape RO.Machine RO.Pivot Fourier
open scoped Polynomial

def query (m ν : ℕ[X]) := 1 + m * (ν+1) + (m+4+1) + 1

def lines (D : ℕ) : ℕ[X] :=
  let b := 1 + X * 3
  let u := query X b
  let p := query X (query X u)
  let z := (1 + X * (u + 3)) + (1 + X*X * (p + 3)) + 3
  let a := z + 1 + b + 1
  (X+1)^D * (X+X+4) + query X (query X a)

def encoding (w D : ℕ) : ℕ[X] :=
  let l := lines D
  l * (8*X*(C w)^2 + 8*C w + 2*l + 4)

def inputs : ℕ[X] := 1 + 2*X + X^2 + (X+1)^3

def publicBits (w : ℕ) : ℕ[X] :=
  let a : ℕ[X] := C w
  inputs * (a*2 + (X*(2*(a*(a*2))) + a*2) + 1)

def operations (w D : ℕ) : ℕ[X] :=
  let s := checkWidth w
  let l := lines D
  let check := (X+1)*C (layerCost s) + C (s*(2*s+1))
  l * ((l+inputs+1)*check) + check

def traditional (D : ℕ) : ℕ[X] :=
  let n := (X+1)^D
  1 + n*(n+2) + (n+1)

@[simp] theorem lines_eval (n D : ℕ) : (lines D).eval n = proofLines D n := by
  simp [lines,query,proofLines,queryCost,eliminationCost,assignmentCost,spanCost,productCost,
    unaryCost,branchCost]

@[simp] theorem inputs_eval (n : ℕ) : inputs.eval n = publicBudget n := by
  simp [inputs,publicBudget]

theorem encoding_bound (n w D : ℕ) : proofBits n w (proofLines D n) ≤ (encoding w D).eval n := by
  simpa [encoding] using polynomial_cost n w (proofLines D n)

@[simp] theorem public_eval (n w : ℕ) :
    (publicBits w).eval n = publicBudget n * (wordBits n w + 1) := by
  simp [publicBits,wordBits]

@[simp] theorem operations_eval (n w D : ℕ) :
    (operations w D).eval n = totalWork n w (publicBudget n) (proofLines D n) := by
  simp [operations,totalWork,work,checkBudget,testCost]

@[simp] theorem traditional_eval (n D : ℕ) :
    (traditional D).eval n = PC.budget n D := by simp [traditional,PC.budget]

theorem structure_order (A B : Type) [Fintype A] [Fintype B]
    (h : Fintype.card A = Fintype.card B) (P : ℕ[X]) :
    (P.comp (X^2)).eval (Fintype.card A) = P.eval (Fintype.card (A × B)) := by
  rw [eval_comp,Fintype.card_prod,← h,eval_pow,eval_X,sq]

theorem width_bound (q : ℕ) (hq : 0 < q) : room q ≤ 32 * q^3 := by
  simpa [hq.ne'] using (room_bound q).2.2.2

variable {A B K : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Field K] {q D : ℕ}

open Native

/-- A binary certificate is accepted in every prescribed order. The
verifier's soundness conclusion is semantic unsatisfiability of the
literal input. Work here counts field operations, separately from the
encoded sizes of the proof and public data. -/
def Verified (extra : MvPolynomial (A × B) K → Prop) (q D : ℕ) : Prop :=
  let m := Fintype.card (A × B)
  let L := proofLines D m
  let w := room q
  w ≤ 32 * q^3 ∧
  ∀ o : RO.Order (A × B), ∃ (hw : 1 ≤ w) (book : List (Word (A × B) w)),
    let c := program o w hw extra
    Checked c L book ∧
    proofBits o.vars.length w L ≤ (encoding w D).eval m ∧
    book.length * (wordBits o.vars.length w + 1) ≤ (publicBits w).eval m ∧
    ∀ [DecidableEq K] [DecidableEq (A × B)],
      (∃ u, (binary c book L u).ok = true) ∧
      (∀ u, (binary c book L u).ok = true → ¬ ∃ s, Satisfies (Input extra) s) ∧
      ∀ u, (binary c book L u).operations ≤ (operations w D).eval m

theorem verified {extra : MvPolynomial (A × B) K → Prop} (h : BitScripts extra q D)
    (hq : 0 < q) : Verified extra q D := by
  refine ⟨width_bound _ hq,fun o => ?_⟩
  obtain ⟨hw,book,hb⟩ := h o
  refine ⟨hw,book,hb,?_,?_,?_⟩
  · rw [order_length]; exact encoding_bound _ _ _
  · rw [order_length,public_eval]
    exact Nat.mul_le_mul_right _ hb.book_size
  · intro _ _
    obtain ⟨a,b,c⟩ := hb.binary_certificate
    refine ⟨a,fun u hu => ?_,fun u => ?_⟩
    · obtain ⟨_,_,_,_,hl⟩ := b u hu
      exact script_refutes hl
    · rw [operations_eval]; exact c u

end PersistentTrace.Resources
