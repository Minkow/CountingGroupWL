module
public import Proof.GroupSylow

@[expose] public section

/-!
# The derived series and the central summand in a guard

The commutator subgroup of a guarded factor lies in the original
factor. When that factor has center equal to its commutator subgroup,
projecting away the extra abelian summand recovers an isomorphism of
the original factors.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct
open scoped commutatorElement

section General
variable {A B D : Type} [Group A] [Group B] [CommGroup D]

theorem abelian_kernel (f : A →* D) : commutator A ≤ f.ker := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [MonoidHom.mem_ker,map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

theorem derived_three (i : A →* B) (f : B →* D) (hs : f.ker ≤ i.range)
    (hc : commutator A ≤ Subgroup.center A) :
    Subgroup.derivedSeries B 3 = ⊥ := by
  have hb : Subgroup.derivedSeries B 1 ≤ i.range := le_trans (abelian_kernel f) hs
  have h₂ : Subgroup.derivedSeries B 2 ≤ (Subgroup.center A).map i := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨a,rfl⟩ := hb hx
    obtain ⟨b,rfl⟩ := hb hy
    exact ⟨⁅a,b⁆,hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (Subgroup.mem_top _)), map_commutatorElement _ _ _⟩
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  obtain ⟨a,ha,rfl⟩ := h₂ hx
  obtain ⟨b,_,rfl⟩ := h₂ hy
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp ha]

theorem product_derived (ha : commutator A ≤ Subgroup.center A)
    (hb : commutator B ≤ Subgroup.center B) :
    commutator (A × B) ≤ Subgroup.center (A × B) := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have h (a b : A) : ⁅a,b⁆ ∈ Subgroup.center A :=
    ha (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have k (a b : B) : ⁅a,b⁆ ∈ Subgroup.center B :=
    hb (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  exact Subgroup.mem_center_iff.mpr fun z =>
    Prod.ext (Subgroup.mem_center_iff.mp (h x.1 y.1) z.1)
      (Subgroup.mem_center_iff.mp (k x.2 y.2) z.2)

variable {C : Type} [Group C] (e : A × C ≃* B × D)

def strip : A →* B :=
  (MonoidHom.fst B D).comp (e.toMonoidHom.comp (MonoidHom.inl A C))

theorem strip_injective (hA : Subgroup.center A ≤ commutator A) :
    Function.Injective (strip e) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro a ha
  have h₁ : (e (a,1)).1 = 1 := ha
  have hc : a ∈ Subgroup.center A := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have h : (x, (1:C)) * (a,1) = (a,1)*(x,1) := by
      apply e.injective
      rw [map_mul,map_mul]
      refine Prod.ext ?_ (mul_comm _ _)
      rw [Prod.fst_mul, Prod.fst_mul, h₁,one_mul,mul_one]
    exact congrArg Prod.fst h
  let g := (MonoidHom.snd B D).comp (e.toMonoidHom.comp (MonoidHom.inl A C))
  have h₂ : (e (a,1)).2 = 1 := abelian_kernel g (hA hc)
  have he : e (a,1) = 1 := Prod.ext h₁ h₂
  exact congrArg Prod.fst (e.injective (he.trans (map_one e).symm))

def cancel_abelian [Finite A] (d : A ≃ B) (hA : Subgroup.center A ≤ commutator A) : A ≃* B :=
  MulEquiv.ofBijective (strip e) ⟨strip_injective e hA, by
    intro b
    have hs := Finite.surjective_of_injective (d.symm.injective.comp (strip_injective e hA))
    obtain ⟨a,ha⟩ := hs (d.symm b)
    exact ⟨a,d.symm.injective ha⟩⟩
end General

namespace Layer
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : Layer K V W)

theorem derived_central [NeZero (2 : K)] :
    commutator L.Base ≤ Subgroup.center L.Base :=
  product_derived Form.derived_central Form.derived_central

theorem rigid_of_factors [Finite V] [Finite W] (h : L.Reduced)
    (hd : Subgroup.center L.lo.Point ≤ commutator L.lo.Point)
    (hne : IsEmpty (L.lo.Point ≃* L.hi.Point)) : L.Rigid := by
  refine ⟨h,⟨fun e => ?_⟩⟩
  exact hne.false (cancel_abelian e (L.lo.pointEquiv.trans L.hi.pointEquiv.symm) hd)
end Layer

variable {V₇ W₇ V₁₃ W₁₃ : Type}
    [AddCommGroup V₇] [Module (ZMod 7) V₇] [AddCommGroup W₇] [Module (ZMod 7) W₇]
    [AddCommGroup V₁₃] [Module (ZMod 13) V₁₃] [AddCommGroup W₁₃] [Module (ZMod 13) W₁₃]
    (L : Layer (ZMod 7) V₇ W₇) (R : Layer (ZMod 13) V₁₃ W₁₃)

theorem derived_bound (χ : C₃ →* (ZMod 13)ˣ) :
    Subgroup.derivedSeries (Stage L χ₇ (R.act χ)) 3 = ⊥ := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  exact derived_three inl rightHom range_inl_eq_ker_rightHom.ge
    (product_derived L.derived_central R.derived_central)

end PersistentTrace.Encoding.Synch
