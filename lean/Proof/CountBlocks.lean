module
public import Proof.CountCorner
public import Proof.CountShift
public import Proof.CountKill

@[expose] public section

/-! The eighteen matrices. Removing one slot always leaves either an intact
full-size comparison tuple or both shifts. This gives exact marginal
uniformity under the homogeneous equation, and hence a common restriction. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Matrix Module

variable {K ι : Type} [Field K] {e d : ℕ}

theorem comparison_data (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Sample K d, Data (delta A) cost := by
  obtain ⟨A, hA⟩ := comparison K d hd
  exact ⟨A, data_of_comparison A hA⟩

def blocks (h : e ≤ d) (A : Sample K e) (B : Sample K d) : Full K d :=
  Sum.elim (fun i => corner h (A i))
    (Sum.elim B (fun j => if j = 0 then shift K d else (shift K d)ᵀ))

theorem blocks_data (h : e ≤ d) (A : Sample K e) (B : Sample K d)
    (hB : Data (delta B) cost) : Data (delta (blocks h A B)) cost := by
  apply data_of_comparison
  intro T
  obtain ⟨a, ha⟩ := hB.cmp T
  refine ⟨a, ha.trans (Nat.mul_le_mul_left _ (cost_le.mpr ?_))⟩
  intro i
  exact rank_le_cost (delta (blocks h A B) T) (.inr (.inl i))

theorem boundary_iota (h : e ≤ d) (A : Sample K e) (B : Sample K d) (Z : Sample K e) :
    boundary (blocks h A B) (iota h Z) = corner h (boundary A Z) := by
  change (∑ i : Slots, (blocks h A B i * iota h Z i - iota h Z i * blocks h A B i)) =
    corner h (∑ i, (A i * Z i - Z i * A i))
  rw [Fintype.sum_sum_type]
  simp [blocks, map_sum, map_sub, corner_mul]

/-- Exact error identity on the entire free corner. -/
theorem restriction (h : e ≤ d) (A : Sample K e) (B : Sample K d)
    (U : LinearMap.ker (boundary (blocks h A B))) (Z : Sample K e) (i : Fin e) :
    boundary (blocks h A B) (U.val + iota h Z) -
      single (Fin.castLE h i) (Fin.castLE h i) 1 =
        corner h (boundary A Z - single i i 1) := by
  rw [map_add, LinearMap.mem_ker.mp U.property, zero_add, boundary_iota,
    map_sub, corner_single]

/-- Every common centralizer after deleting one position is scalar. -/
def Deletion (A : ι → Mat K d) : Prop :=
  ∀ i : ι, ∀ T : Mat K d, (∀ j ≠ i, T * A j = A j * T) → ∃ a : K, T = a • (1 : Mat K d)

theorem blocks_deletion (h : e ≤ d) (A : Sample K e) (B : Sample K d)
    (hB : Data (delta B) cost) (hd : 2 ≤ d) : Deletion (blocks h A B) := by
  let : NeZero d := ⟨by omega⟩
  intro i T hT
  rcases i with i | (i | i)
  · exact shift_scalar T (hT (.inr (.inr 0)) (by simp)) (hT (.inr (.inr 1)) (by simp))
  · exact shift_scalar T (hT (.inr (.inr 0)) (by simp)) (hT (.inr (.inr 1)) (by simp))
  · apply ker_scalar hB T
    funext j
    exact sub_eq_zero.mpr (hT (.inr (.inl j)) (by simp))

section Deletion
variable [Fintype ι] [DecidableEq ι]

def mask (i : ι) (A : ι → Mat K d) : ι → Mat K d := fun j => if j = i then 0 else A j

theorem masked_range (A : ι → Mat K d) (hA : Deletion A) (i : ι) :
    LinearMap.range (boundary (mask i A)) =
      LinearMap.ker (traceLinearMap (Fin d) K K) := by
  apply boundary_range_of_scalar
  intro T hT
  apply hA i T
  intro j hj
  have h : T * mask i A j - mask i A j * T = 0 := congrFun hT j
  simpa only [mask, ite_eq_right hj, sub_eq_zero] using h

theorem boundary_mask (A V : ι → Mat K d) (i : ι) :
    boundary A (mask i V) = boundary (mask i A) V := by
  change (∑ j, (A j * mask i V j - mask i V j * A j)) =
    ∑ j, (mask i A j * V j - V j * mask i A j)
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i <;> simp [mask, hj]

/-- Set a prescribed slot and cancel its commutator with the others. -/
theorem marginal_of_deletion (A : ι → Mat K d) (hA : Deletion A) :
    Marginal (LinearMap.ker (boundary A)) := by
  intro i X
  let Y : ι → Mat K d := Pi.single i X
  have hm : -boundary A Y ∈ LinearMap.range (boundary (mask i A)) := by
    rw [masked_range A hA, LinearMap.mem_ker, map_neg, traceLinearMap_apply,
      trace_boundary, neg_zero]
  obtain ⟨V, hV⟩ := hm
  have hk : Y + mask i V ∈ LinearMap.ker (boundary A) := by
    rw [LinearMap.mem_ker, map_add, boundary_mask, hV, add_neg_cancel]
  use ⟨Y + mask i V, hk⟩
  change (Y + mask i V) i = X
  simp [Y, mask]

end Deletion

theorem blocks_marginal (h : e ≤ d) (A : Sample K e) (B : Sample K d)
    (hB : Data (delta B) cost) (hd : 2 ≤ d) :
    Marginal (LinearMap.ker (boundary (blocks h A B))) :=
  marginal_of_deletion _ (blocks_deletion h A B hB hd)

/-- The slot count and the quantitative slack used after the two encodings. -/
theorem block_parameters (e : ℕ) (he : 413696 ≤ e) :
    11 * Fintype.card Slots + 3 = 201 ∧
    4 * (2 + 2 * 201) ≤ e / 256 ∧ 48 * (4 * (e / 256)) < e := by
  rw [card_slots]
  omega

/-- All matrix choices precede the choice of monomials. The offset is then
common to the entire collection and is independent of the free corner. -/
theorem homogeneous_restriction (K : Type) [Field K] [Fintype K] (e d : ℕ)
    (he : 2 ≤ e) (hd : d = 8192 * e) (h : e ≤ d) :
    ∃ (A : Sample K e) (B : Sample K d),
      Data (delta A) cost ∧ Data (delta (blocks h A B)) cost ∧ Deletion (blocks h A B) ∧
      Marginal (LinearMap.ker (boundary (blocks h A B))) ∧
      ∀ (α : Type) (F : α → Spec K Slots d) (s : Finset α),
        s.card < Fintype.card K ^ (8 * (e * e)) →
        ∃ U : LinearMap.ker (boundary (blocks h A B)),
          (∀ a ∈ s, e / 256 < (F a).rho → ∀ Z, ¬ (F a).Holds (U.val + iota h Z)) ∧
          (∀ (Z : Sample K e) (i : Fin e),
            boundary (blocks h A B) (U.val + iota h Z) - single (Fin.castLE h i) (Fin.castLE h i) 1 =
              corner h (boundary A Z - single i i 1)) := by
  obtain ⟨A, hA⟩ := comparison_data K e he
  obtain ⟨B, hB⟩ := comparison_data K d (he.trans h)
  have hu := blocks_marginal h A B hB (he.trans h)
  refine ⟨A, B, hA, blocks_data h A B hB, blocks_deletion h A B hB (he.trans h), hu, ?_⟩
  intro α F s hs
  obtain ⟨U, hU⟩ := kill hd _ hu (iota h) F s hs
  exact ⟨U, hU, restriction h A B U⟩

end PersistentTrace.Counting
