module
public import PersistentTrace
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Matrix tuples, their maximum rank, trace duality, and the commutator. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix
variable {K n t : Type} [Field K] [Fintype n] [Fintype t]
local notation "M" => Matrix n n K

def delta (A : t → M) : M →ₗ[K] (t → M) where
  toFun T i := T * A i - A i * T
  map_add' T S := by ext i : 1; simp [add_mul, mul_add]; abel
  map_smul' a T := by ext i : 1; simp [smul_mul_assoc, mul_smul_comm, smul_sub]

def boundary (A : t → M) : (t → M) →ₗ[K] M where
  toFun U := ∑ i, (A i * U i - U i * A i)
  map_add' U V := by simp [add_mul, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' a U := by simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.smul_sum]

def cost (ξ : t → M) : ℕ := Finset.univ.sup fun i => (ξ i).rank
def pair (ξ U : t → M) : K := ∑ i, trace (ξ i * U i)

theorem rank_le_cost (ξ : t → M) (i : t) : (ξ i).rank ≤ cost ξ :=
  Finset.le_sup (f := fun j => (ξ j).rank) (Finset.mem_univ i)

theorem cost_le {ξ : t → M} {r : ℕ} : cost ξ ≤ r ↔ ∀ i, (ξ i).rank ≤ r := by
  simp [cost]

@[simp] theorem cost_zero : cost (0 : t → M) = 0 := by simp [cost]
theorem cost_add (ξ η : t → M) : cost (ξ + η) ≤ cost ξ + cost η := by
  apply cost_le.mpr
  intro i
  exact (radd _ _).trans (Nat.add_le_add (rank_le_cost ξ i) (rank_le_cost η i))

theorem cost_smul_le (a : K) (ξ : t → M) : cost (a • ξ) ≤ cost ξ := by
  apply cost_le.mpr
  intro i
  exact (rscale a (ξ i)).trans (rank_le_cost ξ i)

@[simp] theorem cost_neg (ξ : t → M) : cost (-ξ) = cost ξ := by
  apply le_antisymm
  · simpa using cost_smul_le (-1 : K) ξ
  · simpa using cost_smul_le (-1 : K) (-ξ)

theorem cost_sub (ξ η : t → M) : cost (ξ - η) ≤ cost ξ + cost η := by
  simpa only [cost_neg, sub_eq_add_neg] using cost_add ξ (-η)

theorem pair_add_left (ξ η U : t → M) : pair (ξ + η) U = pair ξ U + pair η U := by
  simp [pair, add_mul, Finset.sum_add_distrib]
theorem pair_add_right (ξ U V : t → M) : pair ξ (U + V) = pair ξ U + pair ξ V := by
  simp [pair, mul_add, Finset.sum_add_distrib]
theorem pair_smul_left (a : K) (ξ U : t → M) : pair (a • ξ) U = a * pair ξ U := by
  simp [pair, smul_mul_assoc, Finset.mul_sum]
theorem pair_smul_right (a : K) (ξ U : t → M) : pair ξ (a • U) = a * pair ξ U := by
  simp [pair, mul_smul_comm, Finset.mul_sum]
@[simp] theorem pair_zero_left (U : t → M) : pair 0 U = 0 := by simp [pair]
@[simp] theorem pair_zero_right (ξ : t → M) : pair ξ 0 = 0 := by simp [pair]
theorem pair_comm (ξ U : t → M) : pair ξ U = pair U ξ := by
  exact Finset.sum_congr rfl fun i _ => trace_mul_comm _ _

def pairing : (t → M) →ₗ[K] Module.Dual K (t → M) where
  toFun ξ := ⟨⟨pair ξ, pair_add_right ξ⟩, fun a U => pair_smul_right a ξ U⟩
  map_add' ξ η := LinearMap.ext fun U => pair_add_left ξ η U
  map_smul' a ξ := LinearMap.ext fun U => pair_smul_left a ξ U

@[simp] theorem pairing_apply (ξ U : t → M) : pairing ξ U = pair ξ U := rfl

theorem adjoint (A : t → M) (T : M) (U : t → M) :
    pair (delta A T) U = trace (T * boundary A U) := by
  change (∑ i, trace ((T * A i - A i * T) * U i)) =
    trace (T * ∑ i, (A i * U i - U i * A i))
  rw [Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm (A i), mul_assoc]

theorem delta_upper (A : t → M) (T : M) : cost (delta A T) ≤ 2 * T.rank := by
  rw [two_mul]
  apply cost_le.mpr
  intro i
  change (T * A i - A i * T).rank ≤ _
  rw [sub_eq_add_neg, ← neg_one_smul K]
  exact (radd _ _).trans (Nat.add_le_add (rank_mul_le_left _ _)
    ((rscale _ _).trans (rank_mul_le_right _ _)))


theorem pair_ext {U V : t → M} (h : ∀ ξ, pair ξ U = pair ξ V) : U = V := by
  classical
  funext i
  ext j k
  let T : t → M := fun l => if l = i then single k j 1 else 0
  have aux (X : t → M) : pair T X = X i j k := by
    unfold pair
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [T, trace_single_mul]
    · intro l _ hl
      simp [T, hl]
  simpa only [aux] using h T

private theorem ontoDual {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : V →ₗ[K] Module.Dual K V} (h : Function.Injective f) : Function.Surjective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm (f := f)).mp h

theorem pairing_bijective : Function.Bijective (pairing (K := K) (n := n) (t := t)) := by
  have hi : Function.Injective (pairing (K := K) (n := n) (t := t)) := by
    intro x y h
    apply pair_ext
    intro ξ
    rw [pair_comm ξ x, pair_comm ξ y]
    exact LinearMap.congr_fun h ξ
  exact ⟨hi, ontoDual (K := K) (V := t → M) (f := pairing (K := K) (n := n) (t := t)) hi⟩

theorem pair_rep (f : Module.Dual K (t → M)) : ∃ U : t → M, ∀ x, pair x U = f x := by
  obtain ⟨U, rfl⟩ := pairing_bijective.2 f
  exact ⟨U, fun x => pair_comm x U⟩

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]

/-- A functional factors through a linear map iff it kills the kernel. -/
theorem factor_iff (D : X →ₗ[K] Y) (f : Module.Dual K X) :
    (∃ g : Module.Dual K Y, g.comp D = f) ↔ LinearMap.ker D ≤ LinearMap.ker f := by
  change f ∈ LinearMap.range D.dualMap ↔ _
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  exact ⟨fun h x hx => h x hx, fun h x hx => h hx⟩

end

omit [Fintype t] in
theorem trace_ext {X Y : M} (h : ∀ T, trace (T * X) = trace (T * Y)) : X = Y := by
  classical
  ext i j
  simpa [trace_single_mul] using h (single j i 1)

def traceDual (X : M) : Module.Dual K M where
  toFun T := trace (T * X)
  map_add' T S := by simp [add_mul]
  map_smul' a T := by simp [smul_mul_assoc]

@[simp] theorem trace_boundary (A U : t → M) : trace (boundary A U) = 0 := by
  change trace (∑ i, (A i * U i - U i * A i)) = 0
  simp [trace_sum, trace_sub, trace_mul_comm (A _)]

/-- Explicit annihilator equality, applicable also to a tuple after deletion. -/
theorem boundary_mem_iff (A : t → M) (X : M) :
    X ∈ LinearMap.range (boundary A) ↔ ∀ T, delta A T = 0 → trace (T * X) = 0 := by
  constructor
  · rintro ⟨U, rfl⟩ T h
    rw [← adjoint, h, pair_zero_left]
  · intro h
    obtain ⟨f, hf⟩ := (factor_iff (delta A) (traceDual X)).mpr fun T hT => h T hT
    obtain ⟨U, hU⟩ := pair_rep f
    refine ⟨U, trace_ext fun T => ?_⟩
    rw [← adjoint, hU]
    exact LinearMap.congr_fun hf T

variable [DecidableEq n]

theorem boundary_range_of_scalar {A : t → M}
    (hs : ∀ T, delta A T = 0 → ∃ a : K, T = a • (1 : M)) :
    LinearMap.range (boundary A) = LinearMap.ker (traceLinearMap n K K) := by
  ext X
  rw [boundary_mem_iff, LinearMap.mem_ker, traceLinearMap_apply]
  constructor
  · intro h
    simpa using h 1 (by funext i; change 1 * A i - A i * 1 = 0; simp)
  · intro h T hT
    obtain ⟨a, rfl⟩ := hs T hT
    simp [h]

theorem boundary_range {A : t → M} (h : Data (delta A) cost) :
    LinearMap.range (boundary A) = LinearMap.ker (traceLinearMap n K K) :=
  boundary_range_of_scalar (ker_scalar h)


omit [Fintype t] in
theorem delta_scalar (A : t → M) : delta A 1 = 0 := by
  funext i
  change 1 * A i - A i * 1 = 0
  simp

theorem data_of_comparison (A : t → M)
    (hc : ∀ T : M, ∃ a : K, (T - a • (1 : M)).rank ≤ 16 * cost (delta A T)) :
    Data (delta A) cost := ⟨delta_upper A, delta_scalar A, hc⟩

end PersistentTrace
