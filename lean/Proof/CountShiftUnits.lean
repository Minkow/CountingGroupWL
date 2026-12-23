module
public import Proof.CountShift

@[expose] public section

/-! Matrix units from the upper shift and its transpose.
The two powers in the formula have the zero-based row and column
indices as exponents. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Matrix
variable (K : Type) [Field K] {d : ℕ} [NeZero d]

theorem shift_projector :
    1 - (shift K d)ᵀ * shift K d = single 0 0 (1 : K) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, single_apply]
  by_cases hj : j = 0
  · subst j
    rw [mul_shift_zero, sub_zero]
    simp [eq_comm]
  let k : Fin d := ⟨j.val-1,by omega⟩
  have hv : j.val = k.val + 1 := by
    have h₀ : j.val ≠ 0 := fun he => hj (Fin.ext he)
    exact (Nat.sub_add_cancel (show 1 ≤ j.val by omega)).symm
  rw [mul_shift _ i k j hv, transpose_apply]
  have he : (i.val = k.val+1) ↔ i = j := by rw [← hv, Fin.ext_iff]
  simp [shift, he, Ne.symm hj]

omit [NeZero d] in
theorem unit_shift (i j j' : Fin d) (hj : j'.val = j.val + 1) :
    single i j (1 : K) * shift K d = single i j' 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have he : b.val = j.val + 1 ↔ j' = b := by rw [← hj, Fin.ext_iff, eq_comm]
    by_cases hi : i = a <;> simp [shift, single_apply,hi,he]
  intro k _ hk
  simp [Ne.symm hk]

theorem unit_shift_power (i j : Fin d) :
    single i 0 (1 : K) * shift K d ^ j.val = single i j 1 := by
  by_cases hj : j = 0
  · subst j
    simp
  let k : Fin d := ⟨j.val-1,by omega⟩
  have hv : j.val = k.val + 1 := by
    have h₀ : j.val ≠ 0 := fun he => hj (Fin.ext he)
    exact (Nat.sub_add_cancel (show 1 ≤ j.val by omega)).symm
  rw [hv, pow_succ, ← mul_assoc, unit_shift_power i k, unit_shift K i k j hv]
termination_by j.val
decreasing_by omega

theorem shift_units (i j : Fin d) :
    (shift K d)ᵀ ^ i.val * (1 - (shift K d)ᵀ * shift K d) * shift K d ^ j.val =
      single i j 1 := by
  have ht := congrArg Matrix.transpose (unit_shift_power K (0 : Fin d) i)
  rw [transpose_mul,transpose_pow,transpose_single,transpose_single] at ht
  rw [shift_projector,ht,unit_shift_power]

theorem shift_generate :
    Algebra.adjoin K ({shift K d, (shift K d)ᵀ} : Set (Mat K d)) = ⊤ := by
  let S := Algebra.adjoin K ({shift K d, (shift K d)ᵀ} : Set (Mat K d))
  have h : shift K d ∈ S := Algebra.subset_adjoin (by simp)
  have ht : (shift K d)ᵀ ∈ S := Algebra.subset_adjoin (by simp)
  apply eq_top_iff.mpr
  intro T _
  rw [Matrix.matrix_eq_sum_single T]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have hm : single i j (1 : K) ∈ S := by
    rw [← shift_units]
    exact S.mul_mem (S.mul_mem (S.pow_mem ht _) (S.sub_mem S.one_mem (S.mul_mem ht h)))
      (S.pow_mem h _)
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using S.smul_mem hm (T i j)

theorem shift_scalar_via_units (T : Mat K d) (h : T * shift K d = shift K d * T)
    (ht : T * (shift K d)ᵀ = (shift K d)ᵀ * T) :
    ∃ a : K, T = a • (1 : Mat K d) := by
  have h₁ : Commute T (shift K d) := h
  have h₂ : Commute T (shift K d)ᵀ := ht
  have hm (i j : Fin d) : Commute T (single i j 1) := by
    rw [← shift_units]
    exact ((h₂.pow_right _).mul_right
      ((Commute.one_right T).sub_right (h₂.mul_right h₁))).mul_right (h₁.pow_right _)
  refine ⟨T 0 0, ?_⟩
  ext i j
  have he := congrArg (fun M : Mat K d => M i 0) (hm j 0).eq
  rw [mul_single_apply_same,mul_one] at he
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hi : i = j
  · subst j
    rw [single_mul_apply_same, one_mul] at he
    simp [he]
  rw [single_mul_apply_of_ne _ _ _ _ _ hi] at he
  simp [hi,he]

end PersistentTrace.Counting
