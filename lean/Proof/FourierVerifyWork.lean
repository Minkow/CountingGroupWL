module
public import Proof.FourierVerifyElimination

@[expose] public section

/-!
The counted verifier. One matrix-vector product is charged two field
operations per entry and one final comparison is charged one zero test.
All charges are upper bounds, including when a Boolean scan exits early.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Machine
open Pivot
variable {S X F : Type} [Field F] [Fintype S] [DecidableEq S] [DecidableEq F]
variable (P : Machine X F S) (cols : List S)

def layered (R : List (Row S F)) : List X → List (Row S F) × ℕ
  | [] => reduce cols R
  | x::l =>
    let t := reduce cols R
    let Y := cachedRows cols (P.children x t.1)
    let z := layered Y l
    (z.1, t.2 + Y.length * (cols.length * (2 * Fintype.card S)) + z.2)

theorem layered_eq (hc : ∀ i, i ∈ cols) (R : List (Row S F)) (l : List X) :
    (P.layered cols R l).1 = P.scan cols R l := by
  induction l generalizing R with
  | nil => exact reduce_eq hc _
  | cons x l ih =>
    rw [layered, scan]
    simp only [ih, reduce_eq hc]
    rw [cachedRows_spec,show (cache cols : Row S F → Row S F) = id from funext (cache_eq hc), List.map_id]

def counted (o : Order X) : Bool × ℕ :=
  let t := P.layered cols [P.start] o.vars
  (t.1.all fun u => decide (dot P.stop u = 0), t.2 + t.1.length * (2 * Fintype.card S + 1))

theorem counted_eq (hc : ∀ i, i ∈ cols) (o : Order X) :
    (P.counted cols o).1 = P.zeroTest cols o := by
  simp only [counted, P.layered_eq cols hc, zeroTest]

def layerCost (w : ℕ) := rankCost (2*w+1) w + 2*w * (w * (2*w))
def testCost (n w : ℕ) := (n+1)*layerCost w + w*(2*w+1)

theorem layered_bound (hc : ∀ i, i ∈ cols) {w : ℕ} (h₁ : Fintype.card S ≤ w)
    (h₂ : cols.length ≤ w) (R : List (Row S F)) (hR : R.length ≤ 2*w+1) (l : List X) :
    (P.layered cols R l).2 ≤ (l.length+1)*layerCost w := by
  induction l generalizing R with
  | nil =>
    rw [layered, List.length_nil, zero_add, one_mul]
    exact (reduce_bound cols R).trans ((rankCost_mono hR h₂).trans (Nat.le_add_right _ _))
  | cons x l ih =>
    let t := reduce cols R
    let Y := cachedRows cols (P.children x t.1)
    have hY : Y.length ≤ 2*w := by
      simp only [Y, cachedRows_spec, List.length_map, t]
      rw [reduce_eq hc]
      exact (P.candidates_width cols x R).trans (Nat.mul_le_mul_left _ h₂)
    rw [layered, List.length_cons, Nat.succ_mul (l.length+1), Nat.add_comm ((l.length+1) * _)]
    apply Nat.add_le_add _ (ih Y (hY.trans (Nat.le_succ _)))
    exact Nat.add_le_add ((reduce_bound cols R).trans (rankCost_mono hR h₂))
      (Nat.mul_le_mul hY (Nat.mul_le_mul h₂ (Nat.mul_le_mul_left _ h₁)))

theorem counted_bound (hc : ∀ i, i ∈ cols) {w : ℕ} (h₁ : Fintype.card S ≤ w)
    (h₂ : cols.length ≤ w) (o : Order X) :
    (P.counted cols o).2 ≤ testCost o.vars.length w := by
  unfold counted testCost
  apply Nat.add_le_add (P.layered_bound cols hc h₁ h₂ _ (by simp) o.vars)
  rw [P.layered_eq cols hc]
  exact Nat.mul_le_mul ((P.scan_width cols _ _).trans h₂)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _)

theorem testCost_mono {n w v : ℕ} (h : w ≤ v) : testCost n w ≤ testCost n v := by
  have h₂ := Nat.mul_le_mul_left 2 h
  have h₃ := Nat.add_le_add_right h₂ 1
  unfold testCost layerCost
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (rankCost_mono h₃ h)
      (Nat.mul_le_mul h₂ (Nat.mul_le_mul h h₂)))) (Nat.mul_le_mul h h₃)

end PersistentTrace.RO.Machine
