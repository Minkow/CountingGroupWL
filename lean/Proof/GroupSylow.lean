module
public import Proof.GroupConflict
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# The two unique Sylow subgroups and the common quotient

All p-power torsion lies in the chosen layer. The quotient coordinate
of any isomorphism has a single orientation on the entire group.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct

def UniqueLayer (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ P : Sylow p G, (∀ Q : Sylow p G, Q = P) ∧ (∀ x : G, x ∈ P ↔ x^p = 1)

theorem Isolation.powers {p : ℕ} {Z : Type} [Group Z] (hz : Isolation p Z)
    (z : Z) (k : ℕ) (h : z^(p^k) = 1) : z = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul] at h
    exact ih (hz.2 _ h)

namespace Layer
variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Group Z]
    (L : Layer K V W) (χ : C₃ →* Kˣ) (ψ : C₃ →* MulAut Z)
    {p : ℕ} [CharP K p] (hz : Isolation p Z)

include hz in
omit [CharP K p] in
theorem all_torsion (a : Stage L χ ψ) (k : ℕ) (h : a^(p^k) = 1) :
    a ∈ (L.embed χ ψ).range := by
  have hr := right_of_pow h (hz.1.pow_left k)
  have he : a = inl a.left := SemidirectProduct.ext rfl hr
  rw [he,← map_pow] at h
  have hh : a.left^(p^k) = 1 := inl_injective (h.trans (map_one _).symm)
  have hZ := hz.powers a.left.2 k (congrArg Prod.snd hh)
  exact ⟨a.left.1,SemidirectProduct.ext (Prod.ext rfl hZ.symm) hr.symm⟩

include hz in
theorem unique_layer {G : Type} [Group G] (e : G ≃* Stage L χ ψ) :
    UniqueLayer p G := by
  let B := (L.embed χ ψ).range.comap e.toMonoidHom
  have hb (x : G) : x ∈ B ↔ x^p = 1 := by
    change e x ∈ (L.embed χ ψ).range ↔ _
    rw [MonoidHom.mem_range,← L.power_iff χ ψ hz,← map_pow,← map_one e,e.injective.eq_iff]
  have hi : IsPGroup p B := by
    intro x
    refine ⟨1,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow,pow_one]
    exact (hb _).mp x.property
  have hm (H : Subgroup G) (hH : IsPGroup p H) : H ≤ B := by
    intro x hx
    obtain ⟨k,hk⟩ := hH ⟨x,hx⟩
    have h : x^(p^k) = 1 := congrArg Subtype.val hk
    exact L.all_torsion χ ψ hz (e x) k (by rw [← map_pow,h,map_one])
  refine ⟨⟨B,hi,fun H hH _ => hm H hH⟩,?_,hb⟩
  intro Q
  have le := hm Q.toSubgroup Q.isPGroup
  exact Sylow.ext (le_antisymm le (Q.maximal_isPGroup.le_of_ge hi le))
end Layer

section Pair
variable {V₇ W₇ V₁₃ W₁₃ : Type}
    [AddCommGroup V₇] [Module (ZMod 7) V₇] [AddCommGroup W₇] [Module (ZMod 7) W₇]
    [AddCommGroup V₁₃] [Module (ZMod 13) V₁₃] [AddCommGroup W₁₃] [Module (ZMod 13) W₁₃]
    (L : Layer (ZMod 7) V₇ W₇) (R : Layer (ZMod 13) V₁₃ W₁₃)

theorem two_sylows (χ : C₃ →* (ZMod 13)ˣ) :
    UniqueLayer 7 (Stage L χ₇ (R.act χ)) ∧ UniqueLayer 13 (Stage L χ₇ (R.act χ)) :=
  ⟨L.unique_layer χ₇ (R.act χ) (isolation₇ R) (MulEquiv.refl _),
    R.unique_layer χ (L.act χ₇) (isolation₁₃ L) (flip _ _)⟩

theorem kernel_exponent (x : L.Base × R.Base) :
    (inl x : Source L R)^91 = 1 := by
  have h : x^91 = 1 := by
    apply Prod.ext
    · change x.1^(7*13) = 1
      rw [pow_mul,L.pow_char (p := 7),one_pow]
    · change x.2^(13*7) = 1
      rw [pow_mul,R.pow_char (p := 13),one_pow]
  rw [← map_pow,h,map_one]

theorem quotient_coordinate (f : Source L R ≃* Target L R) (x : Source L R) :
    (f x).right = (f (inr x.right)).right := by
  have h : (f (inl x.left))^91 = 1 := by rw [← map_pow,kernel_exponent,map_one]
  have e := right_of_pow h (by decide)
  conv => lhs; rw [← inl_left_mul_inr_right x,map_mul,mul_right,e,one_mul]

theorem common_orientation (f : Source L R ≃* Target L R) :
    (∀ x, (f x).right = x.right) ∨ (∀ x, (f x).right = x.right⁻¹) := by
  let y := f (generator L R)
  have hy : y^3 = 1 := by unfold y; rw [← map_pow,generator_cube,map_one]
  have hn : y ≠ 1 := fun he => generator_ne L R (f.injective (he.trans (map_one f).symm))
  have o (j : C₃) : j = 1 ∨ j = gen ∨ j = gen⁻¹ :=
    or_iff_not_imp_left.mpr (orientations j)
  obtain he|he := target_orient L R y hy hn
  · left
    intro x
    rw [quotient_coordinate]
    rcases o x.right with hx|hx|hx
    · rw [hx,map_one,map_one]; rfl
    · rw [hx]; exact he
    · rw [hx,map_inv,map_inv,inv_right]; exact congrArg Inv.inv he
  · right
    intro x
    rw [quotient_coordinate]
    rcases o x.right with hx|hx|hx
    · rw [hx,map_one,map_one,inv_one]; rfl
    · rw [hx]; exact he
    · rw [hx,map_inv,map_inv,inv_right]; exact congrArg Inv.inv he
end Pair
end PersistentTrace.Encoding.Synch
