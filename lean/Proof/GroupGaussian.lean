module
public import Proof.GroupRows

@[expose] public section

/-!
# Incremental elimination and a projection onto the common kernel

Given a projection P onto the current solution space, a new equation r
is tested on each column of P. If d = rP has a nonzero entry d_z, replace
P_j by P_j − (d_j/d_z) P_z. Thus one pivot produces the next projection
without choosing any basis. No division occurs on the zero row.

Work counts expression nodes, field operations, zero tests, and finite
table reads and writes. Each keyed read can also be implemented by a
linear scan over the coordinate list, as in Listing.Store.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition

structure Elim (n K : Type) where
  stored : Listing.Store n (Listing.Store n K)
  rank : ℕ
  work : ℕ

namespace Elim
open Module
variable {n K : Type} [Field K] [DecidableEq n] [DecidableEq K] (e : Listing n)

def col (s : Elim n K) (j : n) : n → K := (s.stored.read j).read

omit [DecidableEq K] in
@[simp] theorem col_stored (s : Elim n K) (r w : ℕ) :
    (Elim.mk s.stored r w).col = s.col := rfl

omit [DecidableEq K] in
@[simp] theorem col_square (A : n → n → K) (r w : ℕ) :
    (Elim.mk (e.square A) r w).col = A := by
  funext j
  simp [col,Listing.square]

def start : Elim n K :=
  ⟨e.square (fun j i => if i = j then 1 else 0), 0, 2 * e.seq.length ^ 2 + e.seq.length⟩

def pivot (d : n → K) : Option n := e.seq.find? fun j => decide (d j ≠ 0)

omit [DecidableEq n] in
theorem pivot_none {d : n → K} (h : pivot e d = none) : ∀ j, d j = 0 := by
  intro j
  simpa using (List.find?_eq_none.mp h j (e.full j))

omit [DecidableEq n] in
theorem pivot_some {d : n → K} {z : n} (h : pivot e d = some z) : d z ≠ 0 :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (d j ≠ 0)) h)

/-- Two reads per variable node allow for both levels of the cached
column. The linear term includes a write and a scan for the pivot. -/
def testWork (m w : ℕ) := m * (2 * w + 3)

/-- Read two matrix entries at two levels each and two residuals,
then perform division, multiplication, subtraction, and storage. -/
def updateWork (m : ℕ) := 10 * m ^ 2 + m

def step (s : Elim n K) (r : Row n K) : Elim n K :=
  let tab := e.save fun j => Row.eval (s.col j) r
  let d := tab.read
  let t := s.work + testWork e.seq.length r.weight
  match pivot e d with
  | none => ⟨s.stored,s.rank,t⟩
  | some z => ⟨e.square (fun j i => s.col j i - d j / d z * s.col z i),
      s.rank + 1, t + updateWork e.seq.length⟩

def run : List (Row n K) → Elim n K
  | [] => start e
  | r :: rs => step e (run rs) r

theorem step_eq (s : Elim n K) (r : Row n K) :
    step e s r =
      let d := fun j => r.linear (s.col j)
      let t := s.work + testWork e.seq.length r.weight
      match pivot e d with
      | none => ⟨s.stored,s.rank,t⟩
      | some z => ⟨e.square (fun j => s.col j - (d j / d z) • s.col z),
          s.rank + 1, t + updateWork e.seq.length⟩ := by
  simp only [step, Listing.save_eq, Row.linear_apply]
  rfl

theorem step_work (s : Elim n K) (r : Row n K) :
    (step e s r).work ≤ s.work + testWork e.seq.length r.weight + updateWork e.seq.length := by
  rw [step_eq]
  dsimp only
  split <;> simp

theorem work_bound (rs : List (Row n K)) (w : ℕ) (hw : ∀ r ∈ rs, r.weight ≤ w) :
    (run e rs).work ≤ 2 * e.seq.length ^ 2 + e.seq.length +
      rs.length * (testWork e.seq.length w + updateWork e.seq.length) := by
  induction rs with
  | nil => simp [run,start]
  | cons r rs ih =>
    have a := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    have b : testWork e.seq.length r.weight ≤ testWork e.seq.length w :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hw _ (by simp))) _)
    have c := step_work e (run e rs) r
    rw [run, List.length_cons, add_mul, one_mul]
    omega

variable [Fintype n]
/-- All displayed columns satisfy the equations and the projection
fixes every solution. The last equation identifies the pivot count
with the codimension of the solution space. -/
structure Correct (s : Elim n K) (rs : List (Row n K)) : Prop where
  sound : ∀ j, s.col j ∈ Row.sol rs
  fixed : ∀ x ∈ Row.sol rs, (∑ j, x j • s.col j) = x
  codim : s.rank + finrank K (Row.sol rs) = Fintype.card n

omit [DecidableEq K] in
theorem start_correct : Correct (start (K := K) e) [] := by
  refine ⟨fun j => by simp,?_,?_⟩
  · intro x _
    funext i
    simp [start,Finset.sum_apply,Pi.smul_apply]
  · rw [Row.sol_nil, finrank_top, finrank_pi]; exact zero_add _

omit [DecidableEq K] in
theorem span {s : Elim n K} {rs : List (Row n K)} (h : Correct s rs)
    {f : (n → K) →ₗ[K] K} (hz : ∀ j, f (s.col j) = 0) (x : n → K) (hx : x ∈ Row.sol rs) :
    f x = 0 := by
  rw [← h.fixed x hx]
  simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

omit [DecidableEq K] [DecidableEq n] in
theorem drop_one (U : Submodule K (n → K)) (f : (n → K) →ₗ[K] K)
    (x : n → K) (hx : x ∈ U) (hne : f x ≠ 0) :
    finrank K ↥(f.ker ⊓ U) + 1 = finrank K U := by
  have ht : f.ker ⊔ U = ⊤ := by
    apply top_unique
    intro y _
    let a := (f y / f x) • x
    have ea : f a = f y := by
      simp only [a,map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]
    exact Submodule.mem_sup.mpr ⟨y - a, LinearMap.mem_ker.mpr (by rw [map_sub,ea,sub_self]),
      a, U.smul_mem _ hx, sub_add_cancel _ _⟩
  have hr : f.range = ⊤ := by
    apply top_unique
    intro y _
    exact ⟨(y / f x) • x, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq f.ker U
  have b := f.finrank_range_add_finrank_ker
  rw [ht, finrank_top] at a
  rw [hr, finrank_top, finrank_self] at b
  omega

theorem step_correct {s : Elim n K} {rs : List (Row n K)} (h : Correct s rs) (r : Row n K) :
    Correct (step e s r) (r :: rs) := by
  rw [step_eq]
  dsimp only
  split
  next hp =>
    have h0 : ∀ j, r.linear (s.col j) = 0 := pivot_none e hp
    have he : Row.sol (r :: rs) = Row.sol rs := by
      rw [Row.sol_cons, inf_eq_right]
      exact fun x hx => LinearMap.mem_ker.mpr (span h h0 _ hx)
    constructor
    · rw [he]; exact h.sound
    · rw [he]; exact h.fixed
    · rw [he]; exact h.codim
  next z hp =>
    have hn : r.linear (s.col z) ≠ 0 := pivot_some e hp
    constructor
    · intro i
      rw [col_square,Row.sol_cons]
      refine ⟨LinearMap.mem_ker.mpr ?_, (Row.sol rs).sub_mem (h.sound i)
        ((Row.sol rs).smul_mem _ (h.sound z))⟩
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
    · intro x hx
      rw [Row.sol_cons] at hx
      have e₁ := h.fixed x hx.2
      have e₂ : ∑ j, x j * r.linear (s.col j) = 0 := by
        have hh := congrArg r.linear e₁
        rw [map_sum, LinearMap.mem_ker.mp hx.1] at hh
        simp only [map_smul,smul_eq_mul] at hh
        exact hh
      simp only [col_square]
      simp_rw [smul_sub,smul_smul, ← mul_div_assoc]
      rw [Finset.sum_sub_distrib,e₁,← Finset.sum_smul]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, e₂,zero_mul,zero_smul,sub_zero]
    · dsimp only
      rw [Row.sol_cons, add_assoc, add_comm 1, drop_one _ _ _ (h.sound z) hn, h.codim]

theorem correct (rs : List (Row n K)) : Correct (run e rs) rs := by
  induction rs with
  | nil => exact start_correct e
  | cons r rs ih => exact step_correct e ih r

theorem rank_compare (rs extra : List (Row n K)) :
    (run e rs).rank < (run e (rs ++ extra)).rank ↔
      ∃ x ∈ Row.sol rs, x ∉ Row.sol extra := by
  have h := (correct e rs).codim
  have d := (correct e (rs ++ extra)).codim
  constructor
  · intro hlt
    by_contra! hsub
    have hle : Row.sol rs ≤ Row.sol extra := hsub
    rw [Row.sol_append, inf_eq_left.mpr hle] at d
    omega
  · rintro ⟨x,hx,hn⟩
    have hlt : Row.sol (rs ++ extra) < Row.sol rs := by
      rw [Row.sol_append]
      exact lt_of_le_not_ge inf_le_left (fun he => hn (he hx).2)
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    omega

end Elim
end PersistentTrace.Encoding.Recognition
