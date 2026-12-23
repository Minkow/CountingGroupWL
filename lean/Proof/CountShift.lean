module
public import Proof.CountMatrices

@[expose] public section

/-! The two shifts have scalar common centralizer. Entry propagation along
diagonals avoids adjoining matrix units or assuming a good characteristic. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Matrix
variable {K : Type} [Field K] {d : ℕ}

def shift (K : Type) [Field K] (d : ℕ) : Mat K d :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

theorem shift_mul (T : Mat K d) (i i' j : Fin d) (hi : i'.val = i.val + 1) :
    (shift K d * T) i j = T i' j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i' (Finset.mem_univ _)]
  · simp [shift, hi]
  · intro l _ hl
    have hn : l.val ≠ i.val + 1 := fun he => hl (Fin.ext (he.trans hi.symm))
    simp [shift, hn]

theorem mul_shift (T : Mat K d) (i j j' : Fin d) (hj : j'.val = j.val + 1) :
    (T * shift K d) i j' = T i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [shift, hj]
  · intro l _ hl
    have hn : j'.val ≠ l.val + 1 :=
      fun he => hl (Fin.ext (Nat.add_right_cancel (he.symm.trans hj)))
    simp [shift, hn]

theorem mul_shift_zero [NeZero d] (T : Mat K d) (i : Fin d) : (T * shift K d) i 0 = 0 := by
  simp [Matrix.mul_apply, shift]

variable [NeZero d]

private theorem predecessor (i : Fin d) (hi : i ≠ 0) :
    ∃ i' : Fin d, i.val = i'.val + 1 := by
  have h : i.val ≠ 0 := fun he => hi (Fin.ext he)
  exact ⟨⟨i.val-1, by omega⟩, (Nat.sub_add_cancel (by omega : 1 ≤ i.val)).symm⟩

private theorem first_col (T : Mat K d) (h : T * shift K d = shift K d * T)
    (i : Fin d) (hi : i ≠ 0) : T i 0 = 0 := by
  obtain ⟨i', hi'⟩ := predecessor i hi
  rw [← shift_mul T i' i 0 hi', ← h, mul_shift_zero]

private theorem diagonal_entry (T : Mat K d) (h : T * shift K d = shift K d * T)
    (ht : T * (shift K d)ᵀ = (shift K d)ᵀ * T) (i j : Fin d) :
    T i j = if i = j then T 0 0 else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [hj]
    · have h' : Tᵀ * shift K d = shift K d * Tᵀ := by
        simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose ht.symm
      rw [ite_eq_right (Ne.symm hj)]
      exact first_col Tᵀ h' j hj
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_right hi, first_col T h i hi]
  obtain ⟨i', hi'⟩ := predecessor i hi
  obtain ⟨j', hj'⟩ := predecessor j hj
  have he : i = j ↔ i' = j' := by
    rw [Fin.ext_iff, Fin.ext_iff, hi', hj', Nat.add_right_cancel_iff]
  rw [← shift_mul T i' i j hi', ← h, mul_shift T i' j' j hj', if_congr he rfl rfl]
  exact diagonal_entry T h ht i' j'
termination_by i.val
decreasing_by omega

theorem shift_scalar (T : Mat K d) (h : T * shift K d = shift K d * T)
    (ht : T * (shift K d)ᵀ = (shift K d)ᵀ * T) : ∃ a : K, T = a • (1 : Mat K d) := by
  use T 0 0
  ext i j
  rw [diagonal_entry T h ht, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

end PersistentTrace.Counting
