module
public import Proof.GroupWitnessCostTree

@[expose] public section

/-!
# Fixed-side and unrestricted assignment counts
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
open scoped Classical

variable {A B I T : Type} {m k : ℕ}

theorem mixed_fixed_sides [Fintype I] (U : I → Type) [∀ i, Fintype (U i)]
    (h : ∀ i, Fintype.card (U i) ≤ m) :
    Fintype.card ((i : I) → U i) ≤ m ^ Fintype.card I := by
  rw [Fintype.card_pi]
  simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun i => Fintype.card (U i))
    (g := fun _ => m) (fun i _ => h i))

section
variable [Fintype A] [Fintype B]

/-- When both endpoints vary freely, a slot costs up to m² choices. -/
theorem unrestricted_pairs (ha : Fintype.card A ≤ m) (hb : Fintype.card B ≤ m) (k : ℕ) :
    Fintype.card (Fin k → A × B) ≤ m^(2*k) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,pow_mul,pow_two]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) _

/-- Choosing a side afresh at each slot and then a partner. -/
theorem variable_sides (ha : Fintype.card A ≤ m) (hb : Fintype.card B ≤ m) (k : ℕ) :
    Fintype.card (Fin k → A ⊕ B) ≤ (2*m)^k := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,two_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add ha hb) _

end

variable {ask : I → T → A × B} {D : ℕ} {done : Finset (A × B) → Prop}
    {r : Finset I} {s : Finset (A × B)} [Fintype T] [Nonempty T]

/-- This bound also applies to a search over partners in an embedded
subgroup of a larger table of order m. -/
theorem Tree.bounded (tree : Tree ask D done r s) (h : Fintype.card T ≤ m) (hr : r.card ≤ k) :
    tree.leaves ≤ m^k ∧ tree.nodes ≤ (k+1)*m^k ∧
      tree.outer r.card ≤ (k^2 + D + 3)*((k+1)*m^k) := by
  have ht := Fintype.card_pos (α := T)
  have hp : Fintype.card T ^ r.card ≤ m ^ k :=
    (Nat.pow_le_pow_right ht hr).trans (Nat.pow_le_pow_left h _)
  have hn := Nat.mul_le_mul (Nat.succ_le_succ hr) hp
  exact ⟨tree.leaf_count.le.trans hp,
    tree.node_count.le.trans ((total_bound _ _ ht).trans hn),
    (tree.outer_bound r.card).trans (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hr _) _) _) hn)⟩

end PersistentTrace.Tests.GramSearch
