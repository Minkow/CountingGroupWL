module
public import Proof.CountComparison
public import Proof.CountJordan

@[expose] public section

/-! Section 2 with the geometric-series union bound and the
algebraic-closure centralizer proof. All estimates are integral,
with the denominator of each probability cleared. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

theorem geometric {a N : ℕ} (ha : 1 ≤ a) (f : ℕ → ℕ)
    (hf : ∀ j, f j * a^(j+1) ≤ N) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) * (a-1) ≤ N := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have t := ih (fun i => f (i+1)*a) (fun i => by
      rw [Nat.mul_assoc, ← pow_succ']
      exact hf (i+1))
    rw [← Finset.sum_mul] at t
    have h₀ := hf 0
    rw [pow_one] at h₀
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a from ha)
    rw [Finset.sum_range_succ']
    calc
      _ = (∑ i ∈ Finset.range n, f (i+1)) * a * (a-1) + f 0 * a * (a-1) := by ring
      _ ≤ N + N * (a-1) := Nat.add_le_add t (Nat.mul_le_mul_right _ h₀)
      _ = N * a := by rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]

variable {K : Type} [Field K] [Fintype K] {d j : ℕ}

theorem failure (T : Mat K d) (hT : T ∈ band K d j) :
    (failed T j).card * Fintype.card K ^ (3 * (d * j)) ≤ Fintype.card (Sample K d) := by
  have h := centralizer_matrix T j ((Finset.mem_filter.mp hT).2.2)
  have hm := Nat.mul_le_mul_left d (Nat.mul_div_le j 16)
  rw [← Nat.mul_assoc d 16, Nat.mul_comm d 16, Nat.mul_assoc] at hm
  refine (Nat.mul_le_mul_right _ (failed_card T j)).trans ?_
  rw [← pow_add, sample_card]
  exact Nat.pow_le_pow_right Fintype.card_pos (by unfold budget; omega)

theorem band_failure (K : Type) [Field K] [Fintype K] (d j : ℕ) :
    (failedAt K d j).card * (Fintype.card K ^ d) ^ j ≤
      Fintype.card K * Fintype.card (Sample K d) := by
  let q := Fintype.card K
  let N := Fintype.card (Sample K d)
  let F := fun T : Mat K d => failed T j
  have hu := Nat.mul_le_mul_right (q^(3*(d*j)))
    (Finset.card_biUnion_le (s := band K d j) (t := F))
  rw [Finset.sum_mul] at hu
  have hb := hu.trans (Finset.sum_le_sum (fun T ht => failure T ht))
  rw [Finset.sum_const, smul_eq_mul] at hb
  have he := hb.trans (Nat.mul_le_mul_right N (band_card K d j))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2*(d*j)) (show 0 < q from Fintype.card_pos))
  rw [← pow_mul, Nat.mul_assoc, ← pow_add, show d*j + 2*(d*j) = 3*(d*j) by omega]
  rw [pow_add,pow_one] at he
  exact he.trans_eq (by unfold N q; ring)

def allFailures (K : Type) [Field K] [Fintype K] (d : ℕ) :=
  (Finset.range d).biUnion (fun i => failedAt K d (i+1))

theorem failure_ratio (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (allFailures K d).card * (Fintype.card K ^ d - 1) ≤
      Fintype.card K * Fintype.card (Sample K d) :=
  (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    (geometric (Nat.one_le_pow _ _ Fintype.card_pos) (fun i => (failedAt K d (i+1)).card)
      (fun i => band_failure K d (i+1)) d)

theorem positive_success (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    (allFailures K d).card < Fintype.card (Sample K d) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hg := Nat.pow_le_pow_right (show 0 < Fintype.card K from Fintype.card_pos) hd
  have h : Fintype.card K < Fintype.card K ^ d - 1 := by
    rw [sq] at hg
    have hl := Nat.mul_le_mul_left (Fintype.card K) hq
    omega
  have hh := (failure_ratio K d).trans_lt (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos)
  rw [Nat.mul_comm] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem comparison (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Sample K d, ∀ T : Mat K d, ∃ a : K,
        (T - a • (1 : Mat K d)).rank ≤
          16 * Finset.univ.sup (fun i => (T * A i - A i * T).rank) := by
  have hs := positive_success K d hd
  rw [← Finset.card_univ] at hs
  obtain ⟨A,_,hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  refine ⟨A, fun T => ?_⟩
  let dist := fun a : K => (T - a • (1 : Mat K d)).rank
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ dist Finset.univ_nonempty
  use a
  by_contra! h
  let j := dist a
  have h₀ : 0 < j := Nat.zero_lt_of_lt h
  have hj : j ≤ d := by simpa using (T - a • (1 : Mat K d)).rank_le_card_width
  have hT : T ∈ band K d j := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨a, le_rfl⟩, fun b => ha b (Finset.mem_univ _)⟩
  apply hA
  refine Finset.mem_biUnion.mpr ⟨j-1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel h₀]
  refine Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 16), Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (Finset.le_sup
    (f := fun i => (T * A i - A i * T).rank) (Finset.mem_univ i))).trans h.le

end PersistentTrace.Counting.Jordan
