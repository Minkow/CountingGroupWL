module
public import Proof.FourierVerifyHeight

@[expose] public section

/-!
Eager implementation of the pivot test. Caching is explicit: a new
residual row is evaluated coordinate by coordinate before the next
column is processed. Charges count field operations and zero tests.
A scan to find a pivot is charged for the whole input list.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Pivot
variable {S F : Type} [Field F] [DecidableEq S]

def cache (cols : List S) (u : Row S F) : Row S F :=
  let t := cols.map fun i => (i, u i)
  fun i => (t.lookup i).getD 0

theorem cache_eq {cols : List S} (hc : ∀ i, i ∈ cols) (u : Row S F) :
    cache cols u = u := by
  funext i
  have h (l : List S) (hi : i ∈ l) : (l.map fun j => (j, u j)).lookup i = some (u i) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rw [List.map_cons, List.lookup_cons]
      by_cases e : i = j
      · subst j
        simp
      · rw [show (i == j) = false from by simp [e]]
        exact ih ((List.mem_cons.mp hi).resolve_left e)
  simp [cache, h _ (hc i)]

/-- Keep the finite list as data across the boundary between computing
new entries and reading them. A curried row by itself can delay the
construction of a list until each coordinate is queried. -/
@[noinline] def storeRow (cols : List S) (u : Row S F) : List (S × F) :=
  cols.map fun i => (i, u i)

@[noinline] def readRow (t : List (S × F)) (i : S) : F := (t.lookup i).getD 0

theorem read_store (cols : List S) (u : Row S F) :
    readRow (storeRow cols u) = cache cols u := rfl

/-- The first pass stores every coordinate. Only the second pass
constructs lookup functions. The two passes compute the same rows
as the pointwise specification, including on an incomplete list. -/
@[noinline] def storeAll (cols : List S) (R : List (Row S F)) : List (List (S × F)) :=
  R.map (storeRow cols)

def cachedRows (cols : List S) (R : List (Row S F)) : List (Row S F) :=
  (storeAll cols R).map readRow

theorem cachedRows_spec (cols : List S) (R : List (Row S F)) :
    cachedRows cols R = R.map (cache cols) := by
  rw [cachedRows, storeAll, List.map_map]
  rfl

def update (cols : List S) (i : S) (v : Row S F) (Y : List (Row S F × Row S F)) :=
  let inv := (v i)⁻¹
  Y.map fun p =>
    let a := p.2 i * inv
    (p.1, readRow (storeRow cols fun j => p.2 j - a * v j))

omit [DecidableEq S] in
def batch (L : List (Row S F)) (r : Transform S F) := L.map fun u => (u, r u)

theorem update_batch {cols : List S} (hc : ∀ i, i ∈ cols) (i : S) (v : Row S F)
    (L : List (Row S F)) (r : Transform S F) :
    update cols i (r v) (batch L r) = batch L ((erase i (r v)).comp r) := by
  simp only [update, batch, List.map_map, Function.comp_def, read_store, cache_eq hc,
    LinearMap.comp_apply, erase_apply, smul_smul]
  rfl

variable [DecidableEq F]

def eliminate (cols : List S) (Y : List (Row S F × Row S F)) :
    List S → List (Row S F) × ℕ
  | [] => ([],0)
  | i :: l =>
    match Y.find? (fun p => decide (p.2 i ≠ 0)) with
    | none =>
      let t := eliminate cols Y l
      (t.1, Y.length + t.2)
    | some (v,y) =>
      let t := eliminate cols (update cols i y Y) l
      (v::t.1, (Y.length + 1 + Y.length * (1 + 2*cols.length)) + t.2)

theorem eliminate_eq {cols : List S} (hc : ∀ i, i ∈ cols) (L : List (Row S F))
    (r : Transform S F) (l : List S) :
    (eliminate cols (batch L r) l).1 = select L r l := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    rw [eliminate, select]
    have hf : (batch L r).find? (fun p => decide (p.2 i ≠ 0)) =
        (L.find? (fun u => decide (r u i ≠ 0))).map (fun u => (u, r u)) := by
      rw [batch, List.find?_map]
      rfl
    rw [hf]
    cases L.find? (fun u => decide (r u i ≠ 0)) with
    | none => exact ih r
    | some v =>
      change v :: (eliminate cols (update cols i (r v) (batch L r)) l).1 = _
      rw [update_batch hc, ih]

def columnCost (m w : ℕ) := m + 1 + m * (1+2*w)
def rankCost (m w : ℕ) := w * columnCost m w

theorem eliminate_bound (cols : List S) (Y : List (Row S F × Row S F)) (l : List S) :
    (eliminate cols Y l).2 ≤ l.length * columnCost Y.length cols.length := by
  induction l generalizing Y with
  | nil => simp [eliminate]
  | cons i l ih =>
    rw [eliminate, List.length_cons, Nat.succ_mul l.length, Nat.add_comm (l.length * _)]
    split
    · exact Nat.add_le_add (by unfold columnCost; omega) (ih _)
    · rename_i v y _
      apply Nat.add_le_add le_rfl
      simpa only [update, List.length_map] using ih (update cols i y Y)

def reduce (cols : List S) (L : List (Row S F)) :=
  eliminate cols (batch L LinearMap.id) cols

theorem reduce_eq {cols : List S} (hc : ∀ i, i ∈ cols) (L : List (Row S F)) :
    (reduce cols L).1 = basis L cols := eliminate_eq hc _ _ _

theorem reduce_bound (cols : List S) (L : List (Row S F)) :
    (reduce cols L).2 ≤ rankCost L.length cols.length := by
  simpa [reduce, rankCost, batch] using eliminate_bound cols (batch L LinearMap.id) cols

theorem rankCost_mono {m m' w w' : ℕ} (hm : m ≤ m') (hw : w ≤ w') :
    rankCost m w ≤ rankCost m' w' :=
  Nat.mul_le_mul hw (Nat.add_le_add (Nat.add_le_add_right hm 1)
    (Nat.mul_le_mul hm (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) 1)))

end PersistentTrace.RO.Pivot
