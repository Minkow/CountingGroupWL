module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
@[expose] public noncomputable section
namespace PersistentTrace
open Matrix Submodule
variable {K W n : Type} [Field K] [Fintype n]
variable [AddCommGroup W] [Module K W]
local notation "M" => Matrix n n K
lemma radd (X Y : M) : (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (finrank_mono (LinearMap.range_add_le _ _)).trans (finrank_add_le_finrank_add_finrank _ _)

lemma rscale (a : K) (X : M) : (a • X).rank ≤ X.rank := by
  by_cases ha : a = 0
  · simp [ha]
  exact le_of_eq (rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero ha))

variable [DecidableEq n]
lemma unitRank (i j : n) : (single i j (1 : K)).rank ≤ 1 := by
  simpa using rank_le_card_of_support_subset (single i j (1 : K)) {i} (by
    intro l hl
    by_contra h
    apply hl
    funext k
    simp [Matrix.row, Ne.symm (show l ≠ i by simpa using h)])

-- D is the linear commutator tuple, c its maximum component rank.
structure Data (D : M →ₗ[K] W) (c : W → ℕ) : Prop where
  upper : ∀ T, c (D T) ≤ 2 * T.rank
  scalar : D 1 = 0
  cmp : ∀ T, ∃ a : K, (T - a • (1 : M)).rank ≤ 16 * c (D T)

variable {D : Matrix n n K →ₗ[K] W} {c : W → ℕ} {s v : ℕ}
lemma ker_scalar (h : Data D c) (T : M) (ht : D T = 0) : ∃ a : K, T = a • (1 : M) := by
  obtain ⟨a, ha⟩ := h.cmp T
  have h0 := h.upper 0
  simp only [map_zero, rank_zero, mul_zero, nonpos_iff_eq_zero] at h0
  rw [ht, h0, mul_zero, nonpos_iff_eq_zero, Matrix.rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at ha
  refine ⟨a, sub_eq_zero.mp ?_⟩
  ext i j
  simpa [mulVecLin_apply, Pi.single_apply, Matrix.one_apply] using congrFun (LinearMap.congr_fun ha (Pi.single j 1)) i

lemma unique (h : Data D c) {T U : M} (e : D T = D U)
    (small : T.rank + U.rank < Fintype.card n) : T = U := by
  obtain ⟨a, ha⟩ := ker_scalar h (T - U) (by rw [map_sub, e, sub_self])
  by_cases hz : a = 0
  · exact sub_eq_zero.mp (by simpa [hz] using ha)
  have b := radd T ((-1 : K) • U)
  have k := rscale (-1 : K) U
  rw [neg_one_smul, ← sub_eq_add_neg, ha, rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hz), rank_one] at b
  rw [neg_one_smul] at k
  omega

def κ (h : Data D c) (T : M) := T - (h.cmp T).choose • (1 : M)
lemma lift_spec (h : Data D c) (T : M) :
    D (κ h T) = D T ∧ (κ h T).rank ≤ 16 * c (D T) :=
  ⟨by simp [κ, h.scalar], (h.cmp T).choose_spec⟩

theorem kappa_unique (h : Data D c) (hv : 48 * v < Fintype.card n)
    (T : M) (ht : c (D T) ≤ v) : ∃! U : M, D U = D T ∧ U.rank ≤ 16 * c (D T) := by
  refine ⟨κ h T, lift_spec h T, fun U hu => unique h (hu.1.trans (lift_spec h T).1.symm) ?_⟩
  have := (lift_spec h T).2
  have := hu.2
  omega

-- Evaluate a formal symbol against every locally linear scalar test.
structure Test (D : M →ₗ[K] W) (c : W → ℕ) (v : ℕ) where
  f : M → K
  same : ∀ T U, D T = D U → f T = f U
  add : ∀ T U, c (D T) ≤ v → c (D U) ≤ v → c (D (T + U)) ≤ v → f (T + U) = f T + f U
  smul : ∀ a : K, ∀ T, c (D T) ≤ v → c (D (a • T)) ≤ v → f (a • T) = a * f T

def witness (h : Data D c) (hv : 48 * v < Fintype.card n) (i : n) : Test D c v where
  f T := if c (D T) ≤ v then κ h T i i else 0
  same T U e := by
    simp only [e]
    split
    · have a := lift_spec h T
      have b := lift_spec h U
      rw [e] at a
      rw [unique h (a.1.trans b.1.symm) (by omega)]
    · rfl
  add T U t u tu := by
    simp only [t, u, tu, ↓reduceIte]
    have a := lift_spec h T
    have b := lift_spec h U
    have d := lift_spec h (T + U)
    have r := radd (κ h T) (κ h U)
    rw [show κ h (T + U) = κ h T + κ h U from unique h (by rw [d.1, map_add, map_add, a.1, b.1]) (by omega)]
    rfl
  smul a T t at' := by
    simp only [t, at', ↓reduceIte]
    have b := lift_spec h T
    have d := lift_spec h (a • T)
    have r := rscale a (κ h T)
    rw [show κ h (a • T) = a • κ h T from unique h (by rw [d.1, map_smul, map_smul, b.1]) (by omega)]
    rfl

-- Linear interpolation on the matrix units. Partial row/column sums cannot raise rank.
def J (D : M →ₗ[K] W) (c : W → ℕ) (v : ℕ) : M →ₗ[K] (Test D c v → K) where
  toFun T f := ∑ i, ∑ j, T i j * f.f (single i j 1)
  map_add' T U := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a T := by ext; simp [Finset.mul_sum, mul_assoc]

lemma expand (h : Data D c) (hv : 2 ≤ v) (f : Test D c v) (T : M)
    (ht : 2 * T.rank ≤ v) : J D c v T f = f.f T := by
  have fsum (g : n → M) (b : ∀ t : Finset n, 2 * (∑ i ∈ t, g i).rank ≤ v) (t : Finset n) :
      f.f (∑ i ∈ t, g i) = ∑ i ∈ t, f.f (g i) := by
    have q (u : Finset n) := (h.upper _).trans (b u)
    induction t using Finset.induction_on with
    | empty =>
      have e := q ∅
      simp only [Finset.sum_empty] at e ⊢
      simpa using f.smul 0 0 e (by simpa using e)
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, f.add _ _ (by simpa using q {a}) (q t)
        (by simpa [Finset.sum_insert ha] using q (insert a t)), ih]
  have a := fsum (fun i => single i i 1 * T) (fun t => by
    rw [← Finset.sum_mul]; exact (Nat.mul_le_mul_left 2 (rank_mul_le_right _ _)).trans ht) .univ
  rw [← Finset.sum_mul, sum_single_one, Matrix.one_mul] at a
  rw [a]
  apply Finset.sum_congr rfl
  intro i _
  have b := fsum (fun j => single i i 1 * T * single j j 1) (fun t => by
    rw [← Finset.mul_sum]
    exact (Nat.mul_le_mul_left 2 ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))).trans ht) .univ
  rw [← Finset.mul_sum, sum_single_one, Matrix.mul_one] at b
  rw [b]
  apply Finset.sum_congr rfl
  intro j _
  have t := unitRank (K := K) i j
  have u := rscale (T i j) (single i j 1)
  simpa [single_mul_mul_single, smul_single] using (f.smul (T i j) (single i j 1)
    ((h.upper _).trans (by omega)) ((h.upper _).trans (by omega))).symm

-- Graph span retains both the forgotten symbol and its evaluation at radius v.
def G (D : M →ₗ[K] W) (c : W → ℕ) (s v : ℕ) : Submodule K (W × (Test D c v → K)) :=
  span K {p | ∃ T : M, c (D T) ≤ s ∧ p = (D T, fun f => f.f T)}

-- A combination from the smaller ball persists in the kernel if its first coordinate is zero.
def persistent (D : M →ₗ[K] W) (c : W → ℕ) (s v : ℕ) :=
  (G D c s v).comap (LinearMap.inr K W _)

theorem dimension (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v) (hv : 48 * v < Fintype.card n) :
    Module.finrank K (persistent D c s v) = 1 := by
  let P := D.prod (J D c v)
  have sub : G D c s v ≤ LinearMap.range P := by
    apply span_le.mpr
    rintro _ ⟨T, ht, rfl⟩
    have b := lift_spec h T
    refine ⟨κ h T, Prod.ext b.1 (funext fun f => ?_)⟩
    exact (expand h (by omega) f (κ h T) (by omega)).trans (f.same _ _ b.1)
  have low (i : n) : P (single i i 1) ∈ G D c s v := by
    have b := unitRank (K := K) i i
    refine subset_span ⟨_, (h.upper _).trans (by omega), Prod.ext rfl (funext fun f => ?_)⟩
    exact expand h (by omega) f (single i i 1) (by omega)
  have eq : persistent D c s v = K ∙ (J D c v 1) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨T, ht⟩ := sub (mem_comap.mp hy)
      obtain ⟨a, rfl⟩ := ker_scalar h T (congrArg Prod.fst ht)
      exact mem_span_singleton.mpr ⟨a, (map_smul (J D c v) a 1).symm.trans (congrArg Prod.snd ht)⟩
    · apply span_le.mpr
      rintro _ (rfl : _ = _)
      have b : P 1 ∈ G D c s v := by
        rw [← sum_single_one, map_sum]; exact sum_mem fun i _ => low i
      simpa [persistent, P, LinearMap.prod_apply, h.scalar] using b
  rw [eq]
  apply finrank_span_singleton
  intro ez
  obtain ⟨i⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have e := congrFun ez (witness h hv i)
  rw [← sum_single_one, map_sum, Finset.sum_apply] at e
  have step (j : n) : J D c v (single j j 1) (witness h hv i) = single j j (1 : K) i i := by
    have b := unitRank (K := K) j j
    have a := h.upper (single j j 1)
    have k := lift_spec h (single j j 1)
    rw [expand h (by omega) _ _ (by omega)]
    simp [witness, show c (D (single j j 1)) ≤ v by omega, unique h k.1 (by omega)]
  simp_rw [step] at e
  simp [← Matrix.sum_apply, sum_single_one] at e

theorem trace_zero {t : Type} [Fintype t] (A U : t → M) (a : K) (i : n)
    (h : ∑ j, (A j * U j - U j * A j) = a • single i i 1) : a = 0 := by
  simpa [trace_sum, trace_sub, trace_mul_comm (A _), trace_smul] using (congrArg trace h).symm

-- x and y are the values of the two rows at an arbitrary Boolean input.
theorem residue {F : Type} [Field F] [DecidableEq K] (x y : K) :
    (if x = 0 then 1 else 0 : F) * (if y = 0 then 1 else 0) *
      (1 - if x + y = 0 then 1 else 0) = 0 := by
  by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp [a, b]

end PersistentTrace
