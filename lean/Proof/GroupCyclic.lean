module
public import Proof.GroupLaw
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The order-three quotient and the two prime layers

An action has weights one and two on the input and the center of a
factor. The two factors in a layer use inverse characters.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct

abbrev C₃ := Multiplicative (ZMod 3)
def gen : C₃ := Multiplicative.ofAdd 1
theorem gen_ne : gen ≠ 1 := by decide
theorem cube (x : C₃) : x ^ 3 = 1 := by
  revert x
  decide

theorem orientations (x : C₃) (hx : x ≠ 1) : x = gen ∨ x = gen⁻¹ := by
  revert x
  decide

variable {K : Type} [Field K]

def character (a : Kˣ) (ha : a ^ 3 = 1) : C₃ →* Kˣ where
  toFun j := a ^ j.toAdd.val
  map_one' := by change a ^ (0 : ZMod 3).val = 1; simp
  map_mul' x y := by
    change a ^ (x.toAdd + y.toAdd).val = a ^ x.toAdd.val * a ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    generalize x.toAdd.val + y.toAdd.val = n
    have h := congrArg (fun n : ℕ => a ^ n) (Nat.mod_add_div n 3)
    rwa [pow_add, pow_mul, ha, one_pow, mul_one] at h

@[simp] theorem character_gen (a : Kˣ) (ha : a ^ 3 = 1) : character a ha gen = a := by
  exact pow_one a

instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
instance primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

def lam₇ : (ZMod 7)ˣ := ⟨2,4, by decide, by decide⟩
def lam₁₃ : (ZMod 13)ˣ := ⟨3,9, by decide, by decide⟩
def χ₇ : C₃ →* (ZMod 7)ˣ := character (K := ZMod 7) lam₇ (by decide)
def χ₁₃ : C₃ →* (ZMod 13)ˣ := character (K := ZMod 13) lam₁₃ (by decide)

@[simp] theorem χ₇_gen : χ₇ gen = lam₇ := by unfold χ₇; exact character_gen _ _
@[simp] theorem χ₁₃_gen : χ₁₃ gen = lam₁₃ := by unfold χ₁₃; exact character_gen _ _
theorem lam₇_distinct : (lam₇ : ZMod 7) ≠ (↑(lam₇⁻¹) : ZMod 7) := by decide
theorem lam₁₃_distinct : (lam₁₃ : ZMod 13) ≠ (↑(lam₁₃⁻¹) : ZMod 13) := by decide

section PairAction
variable {G H : Type} [Group G] [Group H]

def parallel (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) : C₃ →* MulAut (G × H) where
  toFun j := (φ j).prodCongr (ψ j)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change (φ 1 x.1, ψ 1 x.2) = x
    simp
  map_mul' j k := by
    apply MulEquiv.ext
    intro x
    change (φ (j*k) x.1, ψ (j*k) x.2) = (φ j (φ k x.1), ψ j (ψ k x.2))
    rw [map_mul, map_mul]
    rfl

theorem parallel_apply (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) (j : C₃) (x : G × H) :
    parallel φ ψ j x = (φ j x.1, ψ j x.2) := rfl

abbrev Join (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) :=
  (G × H) ⋊[parallel φ ψ] C₃

/-- Reorder the layers while keeping the common quotient. -/
def flip (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) : Join φ ψ ≃* Join ψ φ :=
  SemidirectProduct.congr MulEquiv.prodComm (MulEquiv.refl C₃)
    (fun _ => MulEquiv.ext fun _ => rfl)

theorem flip_apply (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) (x : Join φ ψ) :
    flip φ ψ x = ⟨(x.left.2, x.left.1),x.right⟩ := rfl

theorem join_card (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) :
    Nat.card (Join φ ψ) = Nat.card G * Nat.card H * 3 := by
  have c : Nat.card C₃ = 3 :=
    (Nat.card_congr (Multiplicative.ofAdd (α := ZMod 3)).symm).trans (Nat.card_zmod 3)
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod, c]

theorem both_powers {a : G} {p q : ℕ} (hp : a ^ p = 1) (hq : a ^ q = 1)
    (hc : Nat.Coprime p q) : a = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hq)

theorem right_of_pow {φ : C₃ →* MulAut G} {ψ : C₃ →* MulAut H}
    {a : Join φ ψ} {p : ℕ} (ha : a ^ p = 1) (hp : Nat.Coprime p 3) : a.right = 1 := by
  apply both_powers _ (cube _) hp
  change rightHom a ^ p = 1
  rw [← map_pow, ha, map_one]

theorem right_nontrivial {φ : C₃ →* MulAut G} {ψ : C₃ →* MulAut H}
    {p q : ℕ} (hg : ∀ x : G, x ^ p = 1) (hh : ∀ x : H, x ^ q = 1)
    (hp : Nat.Coprime p 3) (hq : Nat.Coprime q 3) {a : Join φ ψ}
    (ha : a ^ 3 = 1) (hne : a ≠ 1) : a.right ≠ 1 := by
  intro hr
  have e : a = inl a.left := SemidirectProduct.ext rfl hr
  rw [e, ← map_pow] at ha
  have hd : a.left ^ 3 = 1 := inl_injective (ha.trans (map_one _).symm)
  have el := both_powers (hg a.left.1) (congrArg Prod.fst hd) hp
  have er := both_powers (hh a.left.2) (congrArg Prod.snd hd) hq
  exact hne (SemidirectProduct.ext (Prod.ext el er) hr)

theorem join_solvable [Group.IsSolvable G] [Group.IsSolvable H]
    (φ : C₃ →* MulAut G) (ψ : C₃ →* MulAut H) : Group.IsSolvable (Join φ ψ) :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

end PairAction

structure Layer (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  lo : Form K V W
  hi : Form K V W

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
namespace Layer
variable (L : Layer K V W)
abbrev Base := L.lo.Point × L.hi.Point

def act (χ : C₃ →* Kˣ) : C₃ →* MulAut L.Base :=
  parallel (L.lo.dilation.comp χ) (L.hi.dilation.comp χ⁻¹)

theorem act_apply (χ : C₃ →* Kˣ) (j : C₃) (x : L.Base) :
    L.act χ j x = (L.lo.dilation (χ j) x.1, L.hi.dilation (χ j)⁻¹ x.2) := rfl

theorem pow_char {p : ℕ} [CharP K p] (x : L.Base) : x ^ p = 1 :=
  Prod.ext (Form.pow_char x.1) (Form.pow_char x.2)

theorem point_solvable [NeZero (2 : K)] (b : Form K V W) : Group.IsSolvable b.Point := by
  refine ⟨2, ?_⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y _
  exact (Subgroup.mem_center_iff.mp (Form.derived_central hx)) y

instance [NeZero (2 : K)] : Group.IsSolvable L.Base := by
  let _ := point_solvable L.lo
  let _ := point_solvable L.hi
  unfold Base
  infer_instance

def Reduced : Prop :=
  (∀ a : L.lo.Point, a ∈ Subgroup.center L.lo.Point ↔ a.x = 0) ∧
    (∀ a : L.hi.Point, a ∈ Subgroup.center L.hi.Point ↔ a.x = 0)

/-- The guarded subgroups include the entire center of the opposite
factor. The particular frames used in the construction are rigid even
after adjoining this extra elementary abelian factor. -/
def Rigid : Prop := L.Reduced ∧
  IsEmpty ((L.lo.Point × Multiplicative W) ≃* (L.hi.Point × Multiplicative W))
end Layer

abbrev Stage {Z : Type} [Group Z] (L : Layer K V W) (χ : C₃ →* Kˣ)
    (ψ : C₃ →* MulAut Z) := Join (L.act χ) ψ

section TwoPrimes
variable {V₇ W₇ V₁₃ W₁₃ : Type}
    [AddCommGroup V₇] [Module (ZMod 7) V₇] [AddCommGroup W₇] [Module (ZMod 7) W₇]
    [AddCommGroup V₁₃] [Module (ZMod 13) V₁₃] [AddCommGroup W₁₃] [Module (ZMod 13) W₁₃]
    (L : Layer (ZMod 7) V₇ W₇) (R : Layer (ZMod 13) V₁₃ W₁₃)

abbrev Source := Stage L χ₇ (R.act χ₁₃)
abbrev Target := Stage L χ₇ (R.act χ₁₃⁻¹)
def generator : Source L R := inr gen
@[simp] theorem generator_cube : generator L R ^ 3 = 1 := by
  unfold generator
  rw [← map_pow, cube, map_one]
@[simp] theorem generator_ne : generator L R ≠ 1 := by
  intro h
  exact gen_ne (congrArg SemidirectProduct.right h)

theorem source_order : Nat.card (Source L R) = Nat.card L.Base * Nat.card R.Base * 3 :=
  join_card _ _
theorem target_order : Nat.card (Target L R) = Nat.card L.Base * Nat.card R.Base * 3 :=
  join_card _ _

theorem source_solvable : Group.IsSolvable (Source L R) := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  exact join_solvable _ _
theorem target_solvable : Group.IsSolvable (Target L R) := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  exact join_solvable _ _

theorem target_orient (y : Target L R) (hy : y ^ 3 = 1) (hne : y ≠ 1) :
    y.right = gen ∨ y.right = gen⁻¹ :=
  orientations _ (right_nontrivial (p := 7) (q := 13)
    (L.pow_char) (R.pow_char) (by decide) (by decide) hy hne)

end TwoPrimes
end PersistentTrace.Encoding.Synch
