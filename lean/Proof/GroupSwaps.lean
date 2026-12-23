module
public import Proof.GroupCyclic
public import Proof.LocalMarking

@[expose] public section

/-!
# Layer exchange on a subgroup

A linear bijection may fail to preserve multiplication globally. We
assume pairing agreement on a subspace H and use H on the first factor
and its image on the second. The scalar actions preserve both spaces.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

namespace Layer
variable (L : Layer K V W) (T : V ≃ₗ[K] V) (H : Submodule K V)

def agrees : Prop := ∀ x ∈ H, ∀ y ∈ H, L.hi.pair (T x) (T y) = L.lo.pair x y

def exchange : L.Base ≃ L.Base where
  toFun x := ((pointMap L.lo L.hi T).symm x.2, pointMap L.lo L.hi T x.1)
  invFun x := ((pointMap L.lo L.hi T).symm x.2, pointMap L.lo L.hi T x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem exchange_iff (x y : L.Base) : L.exchange T x = y ↔
    pointMap L.lo L.hi T x.1 = y.2 ∧ pointMap L.lo L.hi T y.1 = x.2 := by
  rw [Prod.ext_iff]
  change (pointMap L.lo L.hi T).symm x.2 = y.1 ∧ _ ↔ _
  rw [Equiv.symm_apply_eq, eq_comm (a := x.2), and_comm]
  rfl

def domain : Subgroup L.Base where
  carrier := {x | x.1.x ∈ H ∧ T.symm x.2.x ∈ H}
  one_mem' := ⟨H.zero_mem, by change T.symm 0 ∈ H; rw [map_zero]; exact H.zero_mem⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨H.add_mem hx.1 hy.1, by
      change T.symm (x.2.x + y.2.x) ∈ H
      rw [map_add]
      exact H.add_mem hx.2 hy.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨H.neg_mem hx.1, by
      change T.symm (-x.2.x) ∈ H
      rw [map_neg]
      exact H.neg_mem hx.2⟩

theorem exchange_mul (h : L.agrees T H) (x : L.Base) (hx : x ∈ L.domain T H)
    (y : L.Base) (hy : y ∈ L.domain T H) :
    L.exchange T (x*y) = L.exchange T x * L.exchange T y := by
  let f := pointMap L.lo L.hi T
  apply Prod.ext
  · change f.symm (x.2 * y.2) = f.symm x.2 * f.symm y.2
    apply f.injective
    have hm : f (f.symm x.2 * f.symm y.2) = f (f.symm x.2) * f (f.symm y.2) :=
      pointMap_mul (h _ hx.2 _ hy.2)
    rw [hm, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]
  · exact pointMap_mul (h _ hx.1 _ hy.1)

theorem stable (χ : C₃ →* Kˣ) (j : C₃) (x : L.Base) (hx : x ∈ L.domain T H) :
    L.act χ j x ∈ L.domain T H := by
  refine ⟨H.smul_mem (χ j : K) hx.1, ?_⟩
  change T.symm ((↑((χ j)⁻¹) : K) • x.2.x) ∈ H
  rw [map_smul]
  exact H.smul_mem _ hx.2

theorem intertwines {χ χ' : C₃ →* Kˣ} {j k : C₃} (he : χ' k = (χ j)⁻¹)
    (x : L.Base) : L.exchange T (L.act χ j x) = L.act χ' k (L.exchange T x) := by
  rw [L.act_apply χ, L.act_apply χ', he, inv_inv]
  apply Prod.ext
  · apply Form.Point.ext
    · exact map_smul T.symm (↑((χ j)⁻¹) : K) _
    · rfl
  · apply Form.Point.ext
    · exact map_smul T (χ j : K) _
    · rfl

variable {Z : Type} [Group Z] (χ : C₃ →* Kˣ) (ψ : C₃ →* MulAut Z)
def lifted : Subgroup (Stage L χ ψ) where
  carrier := {x | x.left.1 ∈ L.domain T H}
  one_mem' := (L.domain T H).one_mem
  mul_mem' := by
    intro x y hx hy
    exact (L.domain T H).mul_mem hx (L.stable T H χ x.right _ hy)
  inv_mem' := by
    intro x hx
    exact L.stable T H χ x.right⁻¹ _ ((L.domain T H).inv_mem hx)

end Layer

section General
variable {Z : Type} [Group Z]
    (L : Layer K V W) (T : V ≃ₗ[K] V)
    (χ χ' : C₃ →* Kˣ) (ψ ψ' : C₃ →* MulAut Z) (ν : MulAut C₃)

def stageSwap : Stage L χ ψ ≃ Stage L χ' ψ' where
  toFun x := ⟨(L.exchange T x.left.1, x.left.2), ν x.right⟩
  invFun x := ⟨((L.exchange T).symm x.left.1, x.left.2), ν.symm x.right⟩
  left_inv _ := SemidirectProduct.ext
    (Prod.ext ((L.exchange T).symm_apply_apply _) rfl) (ν.symm_apply_apply _)
  right_inv _ := SemidirectProduct.ext
    (Prod.ext ((L.exchange T).apply_symm_apply _) rfl) (ν.apply_symm_apply _)

theorem stageSwap_iff (x : Stage L χ ψ) (y : Stage L χ' ψ') :
    stageSwap L T χ χ' ψ ψ' ν x = y ↔
    (ν x.right = y.right ∧ x.left.2 = y.left.2) ∧
     pointMap L.lo L.hi T x.left.1.1 = y.left.1.2 ∧
     pointMap L.lo L.hi T y.left.1.1 = x.left.1.2 := by
  rw [← L.exchange_iff]
  constructor
  · intro e
    exact ⟨⟨congrArg SemidirectProduct.right e, congrArg (fun w => w.left.2) e⟩,
      congrArg (fun w => w.left.1) e⟩
  · rintro ⟨⟨hr,hs⟩,he⟩
    exact SemidirectProduct.ext (Prod.ext he hs) hr

theorem stageSwap_mul (hχ : ∀ j, χ' (ν j) = (χ j)⁻¹) (hψ : ∀ j, ψ' (ν j) = ψ j)
    (H : Submodule K V) (h : L.agrees T H)
    (x : Stage L χ ψ) (hx : x ∈ L.lifted T H χ ψ)
    (y : Stage L χ ψ) (hy : y ∈ L.lifted T H χ ψ) :
    stageSwap L T χ χ' ψ ψ' ν (x*y) =
      stageSwap L T χ χ' ψ ψ' ν x * stageSwap L T χ χ' ψ ψ' ν y := by
  apply SemidirectProduct.ext
  · apply Prod.ext
    · change L.exchange T (x.left.1 * L.act χ x.right y.left.1) =
        L.exchange T x.left.1 * L.act χ' (ν x.right) (L.exchange T y.left.1)
      rw [L.exchange_mul T H h _ hx _ (L.stable T H χ x.right _ hy),
        L.intertwines T (hχ x.right)]
    · change x.left.2 * ψ x.right y.left.2 = x.left.2 * ψ' (ν x.right) y.left.2
      rw [hψ]
  · exact map_mul ν _ _
end General

section TwoPrimes
variable {V₇ W₇ V₁₃ W₁₃ : Type}
    [AddCommGroup V₇] [Module (ZMod 7) V₇] [AddCommGroup W₇] [Module (ZMod 7) W₇]
    [AddCommGroup V₁₃] [Module (ZMod 13) V₁₃] [AddCommGroup W₁₃] [Module (ZMod 13) W₁₃]
    (L : Layer (ZMod 7) V₇ W₇) (R : Layer (ZMod 13) V₁₃ W₁₃)

section First
variable (T : V₇ ≃ₗ[ZMod 7] V₇)
def swapFirst : Source L R ≃ Target L R :=
  stageSwap L T χ₇ χ₇ (R.act χ₁₃) (R.act χ₁₃⁻¹) (MulEquiv.inv C₃)

theorem swapFirst_iff (x : Source L R) (y : Target L R) :
    swapFirst L R T x = y ↔
    (x.right⁻¹ = y.right ∧ x.left.2 = y.left.2) ∧
     pointMap L.lo L.hi T x.left.1.1 = y.left.1.2 ∧
     pointMap L.lo L.hi T y.left.1.1 = x.left.1.2 :=
  stageSwap_iff L T _ _ _ _ _ x y

def firstDomain (H : Submodule (ZMod 7) V₇) : Subgroup (Source L R) :=
  L.lifted T H χ₇ (R.act χ₁₃)

theorem first_mem (H : Submodule (ZMod 7) V₇) (x : Source L R) :
    x ∈ firstDomain L R T H ↔ x.left.1.1.x ∈ H ∧ T.symm x.left.1.2.x ∈ H := Iff.rfl

theorem swapFirst_mul (H : Submodule (ZMod 7) V₇) (h : L.agrees T H)
    (x : Source L R) (hx : x ∈ firstDomain L R T H)
    (y : Source L R) (hy : y ∈ firstDomain L R T H) :
    swapFirst L R T (x*y) = swapFirst L R T x * swapFirst L R T y := by
  apply stageSwap_mul L T _ _ _ _ (MulEquiv.inv C₃) _ _ H h x hx y hy
  · intro j
    exact map_inv χ₇ j
  · intro j
    apply MulEquiv.ext
    intro z
    change R.act χ₁₃⁻¹ j⁻¹ z = _
    rw [R.act_apply, R.act_apply, MonoidHom.inv_apply, map_inv χ₁₃, inv_inv]
end First

section Second
variable (T : V₁₃ ≃ₗ[ZMod 13] V₁₃)
def swapSecond : Source L R ≃ Target L R :=
  (flip (L.act χ₇) (R.act χ₁₃)).toEquiv.trans
    ((stageSwap R T χ₁₃ χ₁₃⁻¹ (L.act χ₇) (L.act χ₇) (MulEquiv.refl C₃)).trans
      (flip (L.act χ₇) (R.act χ₁₃⁻¹)).symm.toEquiv)

theorem swapSecond_iff (x : Source L R) (y : Target L R) :
    swapSecond L R T x = y ↔
    (x.right = y.right ∧ x.left.1 = y.left.1) ∧
     pointMap R.lo R.hi T x.left.2.1 = y.left.2.2 ∧
     pointMap R.lo R.hi T y.left.2.1 = x.left.2.2 := by
  unfold swapSecond
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change (flip _ _).symm _ = y ↔ _
  rw [MulEquiv.symm_apply_eq]
  exact stageSwap_iff R T _ _ _ _ (MulEquiv.refl C₃) _ _

def secondDomain (H : Submodule (ZMod 13) V₁₃) : Subgroup (Source L R) :=
  (R.lifted T H χ₁₃ (L.act χ₇)).comap (flip _ _).toMonoidHom

theorem second_mem (H : Submodule (ZMod 13) V₁₃) (x : Source L R) :
    x ∈ secondDomain L R T H ↔ x.left.2.1.x ∈ H ∧ T.symm x.left.2.2.x ∈ H := Iff.rfl

theorem swapSecond_mul (H : Submodule (ZMod 13) V₁₃) (h : R.agrees T H)
    (x : Source L R) (hx : x ∈ secondDomain L R T H)
    (y : Source L R) (hy : y ∈ secondDomain L R T H) :
    swapSecond L R T (x*y) = swapSecond L R T x * swapSecond L R T y := by
  let f := flip (L.act χ₇) (R.act χ₁₃)
  let g := flip (L.act χ₇) (R.act χ₁₃⁻¹)
  let p := stageSwap R T χ₁₃ χ₁₃⁻¹ (L.act χ₇) (L.act χ₇) (MulEquiv.refl C₃)
  change g.symm (p (f (x*y))) = g.symm (p (f x)) * g.symm (p (f y))
  rw [map_mul f, ← map_mul g.symm]
  exact congrArg g.symm (stageSwap_mul R T _ _ _ _ (MulEquiv.refl C₃)
    (fun _ => rfl) (fun _ => rfl) H h (f x) hx (f y) hy)
end Second
end TwoPrimes
end PersistentTrace.Encoding.Synch
