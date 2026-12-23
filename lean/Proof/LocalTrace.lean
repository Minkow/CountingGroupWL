module
public import Proof.Lift

@[expose] public section

/-! The local trace functional on the actual parameter space.

`theta` is made total by a choice of lift. None of the statements involving
linearity uses its values outside the designated part of the image. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix Submodule
variable {K n t : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype t]
variable {A : t → Matrix n n K} {v : ℕ}
local notation "M" => Matrix n n K

def theta (h : Data (delta A) cost) (i : n) (x : t → M) : K :=
  κ h (Function.invFun (delta A) x) i i

theorem theta_delta (h : Data (delta A) cost) (i : n) (hv : 48 * v < Fintype.card n)
    (T : M) (ht : cost (delta A T) ≤ v) : theta h i (delta A T) = κ h T i i := by
  have e := Function.invFun_eq (f := delta A) (show delta A T ∈ Set.range (delta A) from ⟨T, rfl⟩)
  rw [theta, ← kappa_same h hv ht e.symm]

theorem theta_low (h : Data (delta A) cost) (i : n) (T : M)
    (ht : 33 * T.rank < Fintype.card n) : theta h i (delta A T) = T i i := by
  let S := Function.invFun (delta A) (delta A T)
  have e : delta A S = delta A T := Function.invFun_eq ⟨T, rfl⟩
  have b := lift_spec h S
  rw [e] at b
  have a := h.upper T
  change κ h S i i = _
  rw [unique h b.1 (by omega)]

@[simp] theorem theta_zero (h : Data (delta A) cost) (i : n) : theta h i 0 = 0 := by
  have hn : Nonempty n := ⟨i⟩
  simpa using theta_low h i 0 (by simpa using Fintype.card_pos (α := n))

theorem theta_add (h : Data (delta A) cost) (i : n) (hv : 48 * v < Fintype.card n)
    {x y : t → M} (hx : x ∈ LinearMap.range (delta A)) (hy : y ∈ LinearMap.range (delta A))
    (ax : cost x ≤ v) (ay : cost y ≤ v) (az : cost (x + y) ≤ v) :
    theta h i (x + y) = theta h i x + theta h i y := by
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := hy
  rw [← map_add] at az ⊢
  rw [theta_delta h i hv _ az, theta_delta h i hv _ ax, theta_delta h i hv _ ay,
    kappa_add h hv ax ay az]
  rfl

theorem theta_smul (h : Data (delta A) cost) (i : n) (hv : 48 * v < Fintype.card n)
    (a : K) {x : t → M} (hx : x ∈ LinearMap.range (delta A)) (ax : cost x ≤ v) :
    theta h i (a • x) = a * theta h i x := by
  obtain ⟨X, rfl⟩ := hx
  have ay := (cost_smul_le a (delta A X)).trans ax
  rw [← map_smul] at ay ⊢
  rw [theta_delta h i hv _ ay, theta_delta h i hv _ ax, kappa_smul h hv a ax ay]
  rfl

/-- Even the diagonal units, whose cost is at most two, obstruct a global parameter. -/
theorem theta_not_global (h : Data (delta A) cost) (i : n) (hn : 33 < Fintype.card n) :
    ¬ ∃ U : t → M, ∀ x ∈ LinearMap.range (delta A), cost x ≤ 2 → pair x U = theta h i x := by
  rintro ⟨U, hU⟩
  have e (j : n) : pair (delta A (single j j 1)) U = (single j j (1 : K)) i i := by
    have r := unitRank (K := K) j j
    rw [hU _ ⟨_, rfl⟩ ((h.upper _).trans (by omega)), theta_low h i _ (by omega)]
  have e' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => e j)
  simp_rw [pair_comm _ U, ← pairing_apply] at e'
  rw [← map_sum, ← map_sum, sum_single_one, delta_scalar, map_zero, ← Matrix.sum_apply,
    sum_single_one, Matrix.one_apply_eq] at e'
  exact zero_ne_one e'

/-- Restrict the partial functional to any linear space contained in the ball. -/
def localFunctional (h : Data (delta A) cost) (i : n) (hv : 48 * v < Fintype.card n)
    (H : Submodule K (t → M)) (L : H ≤ LinearMap.range (delta A))
    (r : ∀ x ∈ H, cost x ≤ v) : Module.Dual K H where
  toFun x := theta h i x.val
  map_add' x y := theta_add h i hv (L x.property) (L y.property) (r _ x.property)
    (r _ y.property) (r _ (H.add_mem x.property y.property))
  map_smul' a x := theta_smul h i hv a (L x.property) (r _ x.property)

theorem realize_local (h : Data (delta A) cost) (i : n) (hv : 48 * v < Fintype.card n)
    (H : Submodule K (t → M)) (L : H ≤ LinearMap.range (delta A))
    (r : ∀ x ∈ H, cost x ≤ v) : ∃ U : t → M, ∀ x ∈ H, pair x U = theta h i x := by
  obtain ⟨f, hf⟩ := (localFunctional h i hv H L r).exists_extend
  obtain ⟨U, hU⟩ := pair_rep f
  refine ⟨U, fun x hx => ?_⟩
  rw [hU]
  exact LinearMap.congr_fun hf ⟨x, hx⟩

end PersistentTrace
