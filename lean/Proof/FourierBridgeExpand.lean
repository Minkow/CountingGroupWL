module
public import Proof.FourierBridgeCore

@[expose] public section

/-! Direct expansion of the given ordered programs. Each transition
entry is the affine interpolation of its two Boolean values. -/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.RO.Bridge
open Fourier MvPolynomial Tape

variable {X F I : Type} [Field F]
def interpolate (x : X) (a b : F) : MvPolynomial X F :=
  MvPolynomial.C a + MvPolynomial.X x * MvPolynomial.C (b-a)

theorem interpolate_eval (v : X → Bool) (x : X) (a b : F) :
    eval (bit F v) (interpolate x a b) = if v x then b else a := by
  cases h : v x <;> simp [interpolate, bit, h]

theorem interpolate_degree [DecidableEq X] (x y : X) (a b : F) :
    degreeOf y (interpolate x a b) ≤ if y = x then 1 else 0 := by
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · simp
  · exact (degreeOf_mul_le _ _ _).trans (by simp only [degreeOf_X, degreeOf_C, Nat.add_zero, le_refl])

variable [Fintype I] (P : Machine X F I)
def walkPolynomial : List X → I → MvPolynomial X F
  | [], i => MvPolynomial.C (P.stop i)
  | x::l, i => ∑ j,
      interpolate x (P.step x false i j) (P.step x true i j) * walkPolynomial l j

def expand (o : Order X) : MvPolynomial X F :=
  ∑ i, MvPolynomial.C (P.start i) * walkPolynomial P o.vars i

theorem walk_eval (v : X → Bool) (l : List X) (i : I) :
    eval (bit F v) (walkPolynomial P l i) = P.walk v l i := by
  induction l generalizing i with
  | nil => simp [walkPolynomial, Machine.walk]
  | cons x l ih =>
    rw [walkPolynomial, Machine.walk, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, interpolate_eval, ih]
    cases v x <;> rfl

theorem expand_models (o : Order X) : Models (expand P o) (P.eval o) := by
  intro b
  simp [expand, Machine.eval, walk_eval]

theorem walk_degree [DecidableEq X] (l : List X) (i : I) (y : X) :
    degreeOf y (walkPolynomial P l i) ≤ l.count y := by
  induction l generalizing i with
  | nil => simp [walkPolynomial]
  | cons x l ih =>
    rw [walkPolynomial, List.count_cons]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro j _
    apply (degreeOf_mul_le _ _ _).trans
    rw [Nat.add_comm]
    apply Nat.add_le_add (ih j)
    have ht := interpolate_degree x y (P.step x false i j) (P.step x true i j)
    simpa only [beq_iff_eq, @eq_comm _ x y] using ht

theorem expand_degree (o : Order X) (y : X) : degreeOf y (expand P o) ≤ 1 := by
  classical
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro i _
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C, zero_add]
  exact (walk_degree P _ _ _).trans (List.nodup_iff_count_le_one.mp o.unique y)

theorem expand_squarefree (o : Order X) (m : X →₀ ℕ) (hm : m ∈ (expand P o).support)
    (x : X) : m x ≤ 1 := degreeOf_le_iff.mp (expand_degree P o x) _ hm

variable (F : Type) [Field F] {w : ℕ}
def program (o : Order X) (u : Word X w) : MvPolynomial X F :=
  expand (machine F u) o

theorem program_models (o : Order X) (u : Word X w) :
    Models (program F o u) (value F o u) := expand_models _ _

end PersistentTrace.RO.Bridge
