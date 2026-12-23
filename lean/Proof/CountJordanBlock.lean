module
public import Proof.CountFrobenius

@[expose] public section

/-! Jordan blocks and powers of their nilpotent parts. Blocks are
indexed by the predecessor n of their positive size n + 1. Coordinate
zero is the bottom of the chain. The cyclic generator is coordinate n. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

abbrev Block (K : Type) (n : ℕ) := Fin (n+1) → K

variable {K : Type} [Field K] {n : ℕ}

def shift (K : Type) [Field K] (n : ℕ) : Module.End K (Block K n) where
  toFun v i := if h : i.val + 1 < n+1 then v ⟨i.val+1,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val+1 < n+1 <;>
      simp only [Pi.add_apply, h, ↓reduceDIte, zero_add]
  map_smul' a v := by
    funext i
    by_cases h : i.val+1 < n+1 <;>
      simp only [Pi.smul_apply, RingHom.id_apply, h, ↓reduceDIte, smul_zero]

def block (a : K) (n : ℕ) : Module.End K (Block K n) := shift K n + a • 1

theorem block_sub (a : K) (n : ℕ) : block a n - a • 1 = shift K n :=
  add_sub_cancel_right _ _

theorem shift_apply (v : Block K n) (i : Fin (n+1)) :
    shift K n v i = if h : i.val + 1 < n+1 then v ⟨i.val+1,h⟩ else 0 := rfl

theorem power_coord (m : ℕ) (v : Block K n) (i : Fin (n+1)) :
    (shift K n ^ m) v i = if h : i.val + m < n+1 then v ⟨i.val+m,h⟩ else 0 := by
  induction m generalizing i with
  | zero => rw [pow_zero, one_apply_eq_self, dite_eq_left (by omega)]; rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply]
    by_cases hi : i.val + 1 < n+1
    · rw [dite_eq_left hi, ih]
      simp only [Nat.add_right_comm i.val 1 m, Nat.add_assoc]
    · have hn : ¬ i.val + (m+1) < n+1 := by omega
      rw [dite_eq_right hi,dite_eq_right hn]

theorem shift_nilpotent (K : Type) [Field K] (n : ℕ) :
    (shift K n)^(n+1) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [power_coord, dite_eq_right (by omega)]
  rfl

theorem power_zero_iff (m : ℕ) (v : Block K n) :
    (shift K n ^ m) v = 0 ↔ ∀ i : Fin (n+1), m ≤ i.val → v i = 0 := by
  constructor
  · intro h i hi
    let j : Fin (n+1) := ⟨i.val-m, by omega⟩
    have hj : j.val + m = i.val := Nat.sub_add_cancel hi
    have h₀ := congrFun h j
    rw [power_coord, dite_eq_left (by omega), Pi.zero_apply] at h₀
    exact (congrArg v (show (⟨j.val+m,by omega⟩ : Fin (n+1)) = i from Fin.ext hj)).symm.trans h₀
  · intro h
    funext i
    rw [power_coord, Pi.zero_apply]
    split
    · exact h _ (Nat.le_add_left _ _)
    · rfl

def fill (K : Type) [Field K] (n m : ℕ) :
    (Fin (min m (n+1)) → K) →ₗ[K] Block K n where
  toFun v i := if h : i.val < min m (n+1) then v ⟨i.val,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val < min m (n+1) <;>
      simp only [Pi.add_apply, h, ↓reduceDIte, zero_add]
  map_smul' a v := by
    funext i
    by_cases h : i.val < min m (n+1) <;>
      simp only [Pi.smul_apply, RingHom.id_apply, h, ↓reduceDIte, smul_zero]

theorem fill_inj (K : Type) [Field K] (n m : ℕ) : Function.Injective (fill K n m) := by
  intro v w h
  funext i
  have h₀ := congrFun h ⟨i.val,by omega⟩
  simpa only [fill, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left i.isLt] using h₀

theorem fill_range (K : Type) [Field K] (n m : ℕ) :
    LinearMap.range (fill K n m) = LinearMap.ker (shift K n ^ m) := by
  ext v
  rw [LinearMap.mem_ker,power_zero_iff]
  constructor
  · rintro ⟨w,rfl⟩ i hi
    have h : ¬ i.val < min m (n+1) := by omega
    simp only [fill, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h]
  · intro h
    refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
    funext i
    by_cases hi : i.val < min m (n+1)
    · simp only [fill, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hi]
    · simp only [fill, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hi, h i (by omega)]

theorem kernel_power (K : Type) [Field K] (n m : ℕ) :
    finrank K (LinearMap.ker (shift K n ^ m)) = min m (n+1) := by
  rw [← fill_range, LinearMap.finrank_range_of_inj (fill_inj _ _ _), finrank_pi, Fintype.card_fin]

theorem off_injective {a b : K} (h : a ≠ b) (n : ℕ) :
    Function.Injective (block b n - a • 1 : Module.End K (Block K n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : shift K n v = (a-b) • v := by
    unfold block at hv
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hv
    rw [sub_smul, ← hv, add_sub_cancel_right]
  have hp (r : ℕ) : (shift K n ^ r) v = (a-b)^r • v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, ← pow_succ']
  have hz := hp (n+1)
  rw [shift_nilpotent, LinearMap.zero_apply] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h))

theorem injective_power {V : Type} [AddCommGroup V] [Module K V]
    {Y : Module.End K V} (hy : Function.Injective Y) (m : ℕ) :
    Function.Injective (Y^m) := by
  induction m with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ m ih =>
    rw [pow_succ']
    exact hy.comp ih

/-- Distinct eigenvalues contribute no kernel in any positive power. -/
theorem block_kernel (a b : K) (n m : ℕ) :
    finrank K (LinearMap.ker ((block b n - a • 1)^m)) =
      if a = b then min m (n+1) else 0 := by
  by_cases h : a = b
  · subst b
    rw [block_sub, kernel_power, ite_eq_left rfl]
  rw [LinearMap.ker_eq_bot.mpr (injective_power (off_injective h n) m),
    finrank_bot, ite_eq_right h]

end PersistentTrace.Counting.Jordan
