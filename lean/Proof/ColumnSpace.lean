module
public import Proof.LocalTrace

@[expose] public section

/-! The frequency subspace K_H and the column equations for the corner.

The consistency argument uses the local-functional extension on K_H. This
gives a solution and identifies the entire affine solution space in one step. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix Submodule
variable {K n t : Type} [Field K] [Fintype n] [Fintype t]
local notation "M" => Matrix n n K

def columns (H : Submodule K (n → K)) : Submodule K M where
  carrier := {T | ∀ x : n → K, T *ᵥ x ∈ H}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro T S hT hS x
    rw [add_mulVec]
    exact H.add_mem (hT x) (hS x)
  smul_mem' := by
    intro a T hT x
    rw [smul_mulVec]
    exact H.smul_mem a (hT x)

omit [Fintype t] in
theorem rank_columns {H : Submodule K (n → K)} {T : M} (hT : T ∈ columns H) :
    T.rank ≤ Module.finrank K H := by
  apply Submodule.finrank_mono (show LinearMap.range T.mulVecLin ≤ H from ?_)
  rintro _ ⟨x, rfl⟩
  exact hT x

omit [Fintype t] in
theorem outer_mem_columns {H : Submodule K (n → K)} {x : n → K} (hx : x ∈ H) (y : n → K) :
    vecMulVec x y ∈ columns H := by
  intro w
  have e : vecMulVec x y *ᵥ w = (y ⬝ᵥ w) • x := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [e]
  exact H.smul_mem _ hx

def columnSpace (A : t → M) (H : Submodule K (n → K)) : Submodule K (t → M) :=
  (columns H).map (delta A)

omit [Fintype t] in
theorem columnSpace_le (A : t → M) (H : Submodule K (n → K)) :
    columnSpace A H ≤ LinearMap.range (delta A) := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

theorem columnSpace_cost (A : t → M) (H : Submodule K (n → K)) (ξ : t → M)
    (hξ : ξ ∈ columnSpace A H) : cost ξ ≤ 2 * Module.finrank K H := by
  obtain ⟨X, hX, rfl⟩ := hξ
  exact (delta_upper A X).trans (Nat.mul_le_mul_left _ (rank_columns hX))

variable [DecidableEq n]

omit [Fintype t] in
theorem trace_columns_iff (H : Submodule K (n → K)) (X Y : M) :
    (∀ T ∈ columns H, trace (T * X) = trace (T * Y)) ↔
    ∀ x ∈ H, X *ᵥ x = Y *ᵥ x := by
  constructor
  · intro h x hx
    ext j
    have he := h _ (outer_mem_columns hx (Pi.single j 1))
    rwa [trace_mul_comm, trace_mul_comm _ Y, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec,
      trace_vecMulVec, dotProduct_single_one, dotProduct_single_one] at he
  · intro h T hT
    rw [trace_mul_comm, trace_mul_comm _ Y]
    apply congrArg trace
    ext i j
    have a := h (T *ᵥ Pi.single j 1) (hT _)
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at a
    exact congrFun a i

variable {A : t → Matrix n n K} {s : ℕ}

theorem columnSpace_iff (h : Data (delta A) cost) (i : n) (H : Submodule K (n → K))
    (hd : 33 * Module.finrank K H < Fintype.card n) (U : t → M) :
    (∀ ξ ∈ columnSpace A H, pair ξ U = theta h i ξ) ↔
    ∀ x ∈ H, boundary A U *ᵥ x = single i i 1 *ᵥ x := by
  rw [← trace_columns_iff]
  have step (T : M) (hT : T ∈ columns H) :
      theta h i (delta A T) = trace (T * single i i 1) := by
    have hr := rank_columns hT
    rw [theta_low h i T (by omega), trace_mul_comm, trace_single_mul, one_smul]
  constructor
  · intro e T hT
    rw [← adjoint, e _ ⟨T, hT, rfl⟩, step T hT]
  · rintro e _ ⟨T, hT, rfl⟩
    rw [adjoint, step T hT, e T hT]

/-- All the column equations are simultaneously feasible. Orthogonality
on K_H describes every perturbation that preserves them. -/
theorem column_coset (h : Data (delta A) cost) (i : n)
    (hs : 48 * (2 * s) < Fintype.card n) (H : Submodule K (n → K))
    (hd : Module.finrank K H ≤ s) :
    ∃ U : t → M, (∀ ξ ∈ columnSpace A H, pair ξ U = theta h i ξ) ∧
      ∀ Z : t → M, (∀ ξ ∈ columnSpace A H, pair ξ Z = 0) ↔
        ∀ x ∈ H, boundary A (U + Z) *ᵥ x = single i i 1 *ᵥ x := by
  obtain ⟨U, hU⟩ := realize_local h i hs _ (columnSpace_le A H)
    (fun ξ hξ => (columnSpace_cost _ _ ξ hξ).trans (by omega))
  refine ⟨U, hU, fun Z => ?_⟩
  rw [← columnSpace_iff h i H (by omega)]
  constructor
  · intro hz ξ hξ
    rw [pair_add_right, hz ξ hξ, add_zero, hU ξ hξ]
  · intro hz ξ hξ
    have he := hz ξ hξ
    rw [pair_add_right, hU ξ hξ] at he
    exact add_left_cancel (he.trans (add_zero _).symm)

end PersistentTrace
