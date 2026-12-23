module
public import Proof.CountJordanOrbit

@[expose] public section

/-! A longest generalized eigenvector chain splits off as a direct
summand. To find a complementary invariant space, separate the bottom
of the chain from the image of the next power by a linear functional.
Its translates give a map in the opposite direction to the cyclic map. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem bottom {u : Block K n} (hu : shift K n u = 0) :
    u = u 0 • unitVec K 0 := by
  rw [← pow_one (shift K n), power_zero_iff] at hu
  funext i
  by_cases h : i = 0
  · subst i
    simp [unitVec]
  have hi : (1:ℕ) ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun he => h (Fin.ext he)
  simp [unitVec, Pi.single_eq_of_ne h, hu i hi]

private theorem last_nonzero (Y : Module.End K V) (v : V) (hv : v ≠ 0)
    (n : ℕ) (hn : (Y^n) v = 0) : ∃ k : ℕ, (Y^k) v ≠ 0 ∧ (Y^(k+1)) v = 0 := by
  induction n with
  | zero => exact False.elim (hv (by simpa using hn))
  | succ n ih =>
    by_cases h : (Y^n) v = 0
    · exact ih h
    exact ⟨n,h,hn⟩

theorem chain_injective (F : Module.End K (Block K n))
    (hf : F ∈ intertwine (shift K n) (shift K n)) (h0 : F (unitVec K 0) ≠ 0) :
    Function.Injective F := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := last_nonzero (shift K n) v hn (n+1)
    (by rw [shift_nilpotent, LinearMap.zero_apply])
  rw [pow_succ', mul_apply_eq_comp] at hk'
  have h : ∀ i : ℕ, F ((shift K n ^ i) v) = 0 := by
    intro i
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, hf _, ih, map_zero]
  have h₁ := h k
  rw [bottom hk',map_smul] at h₁
  have h₂ := (smul_eq_zero.mp h₁).resolve_right h0
  exact hk ((bottom hk').trans (by rw [h₂,zero_smul]))

/-- The maximal nonzero chain has a bottom functional which annihilates
the entire image of the next power. This works in the full vector space,
including all generalized eigenspaces for the other eigenvalues. -/
theorem longest [FiniteDimensional K V] (Y : Module.End K V)
    (h : ∃ v, v ≠ 0 ∧ Y v = 0) :
    ∃ (n : ℕ) (x : V) (f : Module.Dual K V), (Y^(n+1)) x = 0 ∧
      f ((Y^n) x) ≠ 0 ∧ ∀ v, f ((Y^(n+1)) v) = 0 := by
  let P := fun n : ℕ => ∃ x : V, (Y^n) x ≠ 0 ∧ (Y^(n+1)) x = 0
  have h₀ : P 0 := by simpa [P] using h
  let N := finrank K V
  have hb (i : ℕ) (hi : P i) : i < N := by
    obtain ⟨u,hu,he⟩ := hi
    have hz := LinearMap.mem_ker.mp (Y.ker_pow_le_ker_pow_finrank (i+1)
      (LinearMap.mem_ker.mpr he))
    by_contra! hk
    apply hu
    rw [← Nat.sub_add_cancel hk, pow_add, mul_apply_eq_comp, show Y^N = Y^(finrank K V) from rfl,
      hz,map_zero]
  let n := Nat.findGreatest P N
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨x,hx,hx'⟩ := hn
  have hm : (Y^n) x ∉ LinearMap.range (Y^(n+1)) := by
    rintro ⟨z,hz⟩
    have hlong : P (n+1) := by
      refine ⟨z,by rwa [hz], ?_⟩
      rw [pow_succ' Y (n+1), mul_apply_eq_comp, hz, ← mul_apply_eq_comp, ← pow_succ', hx']
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self n) (hb _ hlong).le hlong
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_le_ker_of_notMem hm
  exact ⟨n,x,f,hx',hf,fun v => LinearMap.mem_ker.mp (hf' ⟨v,rfl⟩)⟩

def projection (Y : Module.End K V) (f : Module.Dual K V) (n : ℕ) : V →ₗ[K] Block K n where
  toFun v i := f ((Y^i.val) v)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

theorem projection_apply (Y : Module.End K V) (f : Module.Dual K V) (v : V) (i : Fin (n+1)) :
    projection Y f n v i = f ((Y^i.val) v) := rfl

theorem projection_shift (Y : Module.End K V) (f : Module.Dual K V)
    (hf : ∀ v, f ((Y^(n+1)) v) = 0) (v : V) :
    projection Y f n (Y v) = shift K n (projection Y f n v) := by
  funext i
  rw [projection_apply, ← mul_apply_eq_comp, ← pow_succ, shift_apply]
  split
  · rfl
  · rw [show i.val = n by omega, hf]

end PersistentTrace.Counting.Jordan
