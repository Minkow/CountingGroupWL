module
public import Proof.PortExpansion
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting a fixed-side enumeration in the table exclusion calculus

A query specifies which element is fixed. There is one child per
possible partner, including children that would close by a conflict.
The tree ends when the specified query set is exhausted. A separate
proof may now close each terminal assignment, after which the rows or
columns are eliminated from the bottom up.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Tests.GramSearch
open scoped Classical
variable {A B I T : Type}

/-- The uniform tree retains its actual assignment set at each node. -/
inductive Tree (ask : I → T → A × B) (D : ℕ) (done : Finset (A × B) → Prop) :
    Finset I → Finset (A × B) → Type
  | leaf {s} (hd : s.card ≤ D) (h : done s) : Tree ask D done ∅ s
  | query {r s} (i : I) (hi : i ∉ r) (hd : s.card + 1 ≤ D)
      (children : ∀ y, Tree ask D done r (insert (ask i y) s)) :
      Tree ask D done (insert i r) s

variable {ask : I → T → A × B} {D : ℕ} {done : Finset (A × B) → Prop}
    {r : Finset I} {s : Finset (A × B)}

namespace Tree

/-- The indexing and update are the same as in Exclude.query. -/
theorem build [Nonempty T] (hd : s.card + r.card ≤ D)
    (h : ∀ y : I → T, done (s ∪ r.image (fun i => ask i (y i)))) :
    Nonempty (Tree ask D done r s) := by
  induction r using Finset.induction_on generalizing s with
  | empty =>
    let a := Classical.arbitrary T
    exact ⟨.leaf (by simpa using hd) (by simpa using h (fun _ => a))⟩
  | @insert i r hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd
    refine ⟨.query i hi (by omega) (fun b => Classical.choice (ih ?_ ?_))⟩
    · have hb := Finset.card_insert_le (ask i b) s
      omega
    · intro y
      have he : r.image (fun j => ask j (Function.update y i b j)) =
          r.image (fun j => ask j (y j)) := by
        apply Finset.image_congr
        intro j hj
        dsimp only
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      have ht := h (Function.update y i b)
      rw [Finset.image_insert,Function.update_self,he,Finset.union_insert] at ht
      rw [Finset.insert_union]
      exact ht

theorem eliminate {bad : Finset (A × B) → Prop} (tree : Tree ask D done r s)
    (step : ∀ i (a : Finset (A × B)), a.card + 1 ≤ D →
      (∀ b, Exclude bad D (insert (ask i b) a)) → Exclude bad D a)
    (last : ∀ a, a.card ≤ D → done a → Exclude bad D a) : Exclude bad D s := by
  induction tree with
  | leaf hd h => exact last _ hd h
  | query i _ hd _ ih => exact step i _ hd ih

theorem rows (x : I → A) {bad : Finset (A × B) → Prop}
    (tree : Tree (fun i b => (x i,b)) D done r s)
    (last : ∀ a, a.card ≤ D → done a → Exclude bad D a) : Exclude bad D s :=
  tree.eliminate (fun i _ => Exclude.row (x i)) last

theorem columns (x : I → B) {bad : Finset (A × B) → Prop}
    (tree : Tree (fun i a => (a,x i)) D done r s)
    (last : ∀ a, a.card ≤ D → done a → Exclude bad D a) : Exclude bad D s :=
  tree.eliminate (fun i _ => Exclude.column (x i)) last

variable [Fintype T]

def leaves {r : Finset I} {s : Finset (A × B)} : Tree ask D done r s → ℕ
  | .leaf _ _ => 1
  | .query _ _ _ child => ∑ y, (child y).leaves

def nodes {r : Finset I} {s : Finset (A × B)} : Tree ask D done r s → ℕ
  | .leaf _ _ => 1
  | .query _ _ _ child => 1 + ∑ y, (child y).nodes

def edges {r : Finset I} {s : Finset (A × B)} : Tree ask D done r s → ℕ
  | .leaf _ _ => 0
  | .query _ _ _ child => Fintype.card T + ∑ y, (child y).edges

def total (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + m * total m k

theorem leaf_count (tree : Tree ask D done r s) :
    tree.leaves = Fintype.card T ^ r.card := by
  induction tree with
  | leaf => simp [leaves]
  | query i hi _ _ ih => simp [leaves,ih,Finset.card_insert_of_notMem hi,pow_succ']

theorem node_count (tree : Tree ask D done r s) :
    tree.nodes = total (Fintype.card T) r.card := by
  induction tree with
  | leaf => simp [nodes,total]
  | query i hi _ _ ih => simp [nodes,ih,Finset.card_insert_of_notMem hi,total]

theorem edge_count (tree : Tree ask D done r s) :
    tree.edges + 1 = tree.nodes := by
  induction tree with
  | leaf => rfl
  | query i hi hd child ih =>
    have he : ∑ y, ((child y).edges + 1) = ∑ y, (child y).nodes :=
      Finset.sum_congr rfl (fun y _ => ih y)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at he
    rw [edges,nodes,← he]
    omega

theorem total_bound (m k : ℕ) (hm : 1 ≤ m) : total m k ≤ (k+1) * m^k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total]
    have a : 1 ≤ m^(k+1) := Nat.one_le_pow _ _ hm
    calc
      _ ≤ m^(k+1) + m * ((k+1)*m^k) := Nat.add_le_add a (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [pow_succ]; ring

/-- Local bookkeeping only. A terminal checks at most b² Gram entries,
then allows one weakening per retained assignment. At a query the
charge covers the row or column, multiplying by its retained bits,
one subtraction per child, and the final sign change. Proof costs
inside the individual word tests are deliberately outside this count. -/
def outer (b : ℕ) {r : Finset I} {s : Finset (A × B)} : Tree ask D done r s → ℕ
  | .leaf _ _ => b^2 + s.card + 1
  | .query _ _ _ child => 2 + s.card + Fintype.card T + ∑ y, (child y).outer b

theorem outer_account (tree : Tree ask D done r s) (b : ℕ) :
    tree.outer b ≤ (b^2 + D + 2) * tree.nodes + tree.edges := by
  induction tree with
  | leaf hd h => rw [outer,nodes,edges]; omega
  | query i hi hd child ih =>
    have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => ih y)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
    rw [outer,nodes,edges,mul_add,mul_one]
    omega

theorem outer_bound [Nonempty T] (tree : Tree ask D done r s) (b : ℕ) :
    tree.outer b ≤ (b^2 + D + 3) * ((r.card + 1) * Fintype.card T ^ r.card) := by
  have h₁ := tree.outer_account b
  have h₂ := tree.edge_count
  have h₃ := (tree.node_count).le.trans (total_bound _ _ Fintype.card_pos)
  apply le_trans _ (Nat.mul_le_mul_left _ h₃)
  rw [show b^2 + D + 3 = (b^2 + D + 2) + 1 by omega,add_mul,one_mul]
  omega

end Tree
end PersistentTrace.Tests.GramSearch
