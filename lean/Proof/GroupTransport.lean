module
public import Proof.GroupIntrinsic

@[expose] public section

/-! # The dual linear map induced by an uncoloured isomorphism -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Module
variable {K I D X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]

def Frame.Fixes (F : Frame K I X) (g : X →ₗ[K] X) : Prop :=
  ∀ i, ∀ x ∈ F.U i, g x ∈ F.U i

def Label.Carries (l l' : Label K X D) (g : X →ₗ[K] X) : Prop :=
  ∀ x ∈ l.dir, g x ∈ l'.dir

section Dual
variable [FiniteDimensional K X]

def transpose (e : Dual K X ≃ₗ[K] Dual K X) : X ≃ₗ[K] X :=
  (evalEquiv K X).trans (e.dualMap.trans (evalEquiv K X).symm)

theorem transpose_apply (e : Dual K X ≃ₗ[K] Dual K X) (φ : Dual K X) (x : X) :
    φ (transpose e x) = e φ x := by
  change evalEquiv K X (transpose e x) φ = _
  rw [transpose, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply]
  rfl

theorem transpose_maps (e : Dual K X ≃ₗ[K] Dual K X) (U W : Submodule K X)
    (h : ∀ φ ∈ W.dualAnnihilator, e φ ∈ U.dualAnnihilator) (x : X) (hx : x ∈ U) :
    transpose e x ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  rw [transpose_apply]
  exact (Submodule.mem_dualAnnihilator _).mp (h φ hφ) x hx
end Dual

namespace Frame
variable {F : Frame K I X} {l l' : Label K X D} [NeZero (2 : K)]
    (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')

def induced : Dual K X →ₗ[K] Dual K X :=
  (LinearMap.fst K (Dual K X) (F.Private × F.Tags)) ∘ₗ
  (LinearMap.fst K F.Input (Output K I D Y)) ∘ₗ
  (Form.coordinates hK f.toMonoidHom) ∘ₗ
  (LinearMap.inl K F.Input (Output K I D Y)) ∘ₗ
  (LinearMap.inl K (Dual K X) (F.Private × F.Tags))

@[simp] theorem induced_apply (φ : Dual K X) :
    induced hK f φ = (f ⟨F.atX φ,0⟩).x.1 := rfl

variable [Finite K] [DecidableEq I]

theorem induced_descends (a : F.G Y l) : induced hK f a.x.1 = (f a).x.1 := by
  let b : F.G Y l := ⟨F.atX a.x.1, 0⟩
  have h : (b * a⁻¹).x.1 = 0 := by simp [b, atX]
  have h' := map_no_X hK f h
  rw [map_mul, map_inv, Form.x_mul, Form.x_inv, Prod.fst_add, Prod.fst_neg] at h'
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h')

theorem induced_left (φ : Dual K X) :
    induced hK f.symm (induced hK f φ) = φ := by
  rw [induced_apply hK f, induced_descends, f.symm_apply_apply]
  rfl

def quotientEquiv : Dual K X ≃ₗ[K] Dual K X :=
  LinearEquiv.ofLinearMap (induced hK f) (induced hK f.symm)
    (LinearMap.ext (induced_left hK f.symm)) (LinearMap.ext (induced_left hK f))

variable [FiniteDimensional K X]
def dualIso : X ≃ₗ[K] X := transpose (quotientEquiv hK f)

theorem dualIso_preserves : F.Fixes (dualIso hK f).toLinearMap := by
  intro i x hx
  refine transpose_maps (quotientEquiv hK f) (F.U i) (F.U i) ?_ x hx
  intro φ hφ
  exact map_direction hK f i ⟨F.atX φ,0⟩ hφ

theorem dualIso_carries [Fintype I] [Nontrivial D] :
    l'.Carries l (dualIso hK f).toLinearMap := by
  intro x hx
  refine transpose_maps (quotientEquiv hK f) l'.dir l.dir ?_ x hx
  intro φ hφ
  exact map_label hK f ⟨F.atX φ,0⟩ hφ

end Frame
end PersistentTrace.Encoding
