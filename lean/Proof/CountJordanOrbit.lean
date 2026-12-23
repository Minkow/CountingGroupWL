module
public import Proof.CountJordanBlock

@[expose] public section

/-! One cyclic source. An intertwiner sends the last basis vector into
the kernel of the corresponding target power. Conversely each such
choice defines an intertwiner on the full chain. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {n : ℕ}

def unitVec (K : Type) [Field K] (i : Fin (n+1)) : Block K n := Pi.single i 1

theorem basis_unit (K : Type) [Field K] (i : Fin (n+1)) :
    (Pi.basisFun K (Fin (n+1))) i = unitVec K i := Pi.basisFun_apply _ _ _

theorem shift_bottom (K : Type) [Field K] (n : ℕ) :
    shift K n (unitVec K 0) = 0 := by
  rw [← pow_one (shift K n), power_zero_iff]
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ 0 by intro h; subst i; simp at hi) _

theorem shift_succ (K : Type) [Field K] (i : Fin n) :
    shift K n (unitVec K i.succ) = unitVec K i.castSucc := by
  funext j
  rw [shift_apply]
  by_cases h : j = i.castSucc
  · subst j
    rw [dite_eq_left (by simp)]
    change unitVec K i.succ i.succ = _
    simp [unitVec]
  · rw [unitVec, unitVec, Pi.single_eq_of_ne h]
    split
    · apply Pi.single_eq_of_ne
      intro e
      apply h
      apply Fin.ext
      exact Nat.add_right_cancel (congrArg Fin.val e)
    · rfl

theorem cyclic (K : Type) [Field K] (i : Fin (n+1)) :
    (shift K n ^ (n-i.val)) (unitVec K (Fin.last n)) = unitVec K i := by
  funext j
  rw [power_coord, unitVec, unitVec]
  by_cases h : j = i
  · subst j
    rw [dite_eq_left (by omega), Pi.single_eq_same]
    have e : (⟨i.val + (n - i.val), by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp; omega)
    rw [e, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    split
    · apply Pi.single_eq_of_ne
      intro e
      have he := congrArg Fin.val e
      simp only [Fin.val_last] at he
      exact h (Fin.ext (by omega))
    · rfl

def orbit (Y : Module.End K V) (n : ℕ) (v : V) : Block K n →ₗ[K] V :=
  (Pi.basisFun K (Fin (n+1))).constr K fun i => (Y^(n-i.val)) v

theorem orbit_unit (Y : Module.End K V) (v : V) (i : Fin (n+1)) :
    orbit Y n v (unitVec K i) = (Y^(n-i.val)) v := by
  rw [← basis_unit, orbit, Module.Basis.constr_basis]

theorem orbit_last (Y : Module.End K V) (n : ℕ) (v : V) :
    orbit Y n v (unitVec K (Fin.last n)) = v := by simp [orbit_unit]

theorem orbit_shift (Y : Module.End K V) {v : V} (hv : (Y^(n+1)) v = 0) (u : Block K n) :
    orbit Y n v (shift K n u) = Y (orbit Y n v u) := by
  have he : orbit Y n v ∘ₗ shift K n = Y ∘ₗ orbit Y n v := by
    apply (Pi.basisFun K (Fin (n+1))).ext
    intro i
    rw [basis_unit, LinearMap.comp_apply, LinearMap.comp_apply, orbit_unit]
    induction i using Fin.cases with
    | zero =>
      rw [shift_bottom, map_zero, Fin.val_zero, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ', hv]
    | succ i =>
      rw [shift_succ, orbit_unit, Fin.val_castSucc, Fin.val_succ, ← mul_apply_eq_comp,
        ← pow_succ', show n - (i.val+1) + 1 = n-i.val by omega]
  exact LinearMap.congr_fun he u

/-- The linear space of all maps intertwining the two endomorphisms. -/
def intertwine (T : Module.End K V) (S : Module.End K W) : Submodule K (V →ₗ[K] W) where
  carrier := {f | ∀ x, f (T x) = S (f x)}
  zero_mem' _ := (map_zero S).symm
  add_mem' hf hg x := by rw [LinearMap.add_apply, hf, hg, LinearMap.add_apply, map_add]
  smul_mem' a _ hf x := by rw [LinearMap.smul_apply, hf, LinearMap.smul_apply, map_smul]

theorem inter_sub {T : Module.End K V} {S : Module.End K W} {f : V →ₗ[K] W}
    (hf : f ∈ intertwine T S) (a : K) (x : V) :
    f ((T - a • 1) x) = (S - a • 1) (f x) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
    hf x, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]

theorem inter_power {T : Module.End K V} {S : Module.End K W} {f : V →ₗ[K] W}
    (hf : f ∈ intertwine T S) (a : K) (m : ℕ) (x : V) :
    f (((T - a • 1)^m) x) = ((S - a • 1)^m) (f x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, inter_sub hf, ih, pow_succ', mul_apply_eq_comp]

def read (S : Module.End K W) (a : K) (n : ℕ) :
    intertwine (block a n) S →ₗ[K] LinearMap.ker ((S - a • 1)^(n+1)) where
  toFun f := ⟨f.val (unitVec K (Fin.last n)), by
    rw [LinearMap.mem_ker, ← inter_power f.property, block_sub, shift_nilpotent,
      LinearMap.zero_apply, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective (S : Module.End K W) (a : K) (n : ℕ) :
    Function.Injective (read S a n) := by
  intro f g he
  have h : f.val (unitVec K (Fin.last n)) = g.val (unitVec K (Fin.last n)) :=
    congrArg Subtype.val he
  apply Subtype.ext
  apply (Pi.basisFun K (Fin (n+1))).ext
  intro i
  rw [basis_unit, ← cyclic, ← block_sub a, inter_power f.property, inter_power g.property, h]

theorem orbit_intertwines (S : Module.End K W) (a : K) {v : W}
    (hv : ((S - a • 1)^(n+1)) v = 0) :
    orbit (S - a • 1) n v ∈ intertwine (block a n) S := by
  intro u
  rw [block, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_add, map_smul, orbit_shift _ hv, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_add_cancel]

theorem read_surjective (S : Module.End K W) (a : K) (n : ℕ) :
    Function.Surjective (read S a n) := by
  intro v
  refine ⟨⟨_,orbit_intertwines S a (LinearMap.mem_ker.mp v.property)⟩,Subtype.ext ?_⟩
  exact orbit_last _ _ _

/-- Choosing a cyclic generator image gives precisely the full
kernel, with no additional linear equations. -/
theorem hom_block (S : Module.End K W) (a : K) (n : ℕ) :
    finrank K (intertwine (block a n) S) =
      finrank K (LinearMap.ker ((S - a • 1)^(n+1))) :=
  (LinearEquiv.ofBijective (read S a n) ⟨read_injective S a n, read_surjective S a n⟩).finrank_eq

/-- Entrywise form of the Jordan block count. -/
theorem hom_pair (a b : K) (n m : ℕ) :
    finrank K (intertwine (block a n) (block b m)) =
      if a = b then min (n+1) (m+1) else 0 := by
  rw [hom_block, block_kernel]

end PersistentTrace.Counting.Jordan
