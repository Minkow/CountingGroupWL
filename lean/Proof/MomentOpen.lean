module
public import Proof.MomentPerturb
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
The Gram map is open onto the quotient. We express the latter in arbitrary
finite-dimensional coordinates. Pulling an open neighborhood back to the
truncated polynomial space gives the interior statement used in separation.
-/
noncomputable section
namespace PersistentTrace.Moments.Gram
open MvPolynomial Fourier
open scoped Classical MatrixOrder
set_option autoImplicit false
variable {σ V : Type} [Fintype σ] {Ax : MvPolynomial σ ℝ → Prop} {D : ℕ}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def projected (e : V ≃ₗ[ℝ] Space Ax D) : Set V :=
  {x | ∃ A : Mat σ D, A.PosSemidef ∧ e x = image Ax D A}

theorem open_image (e : V ≃ₗ[ℝ] Space Ax D) :
    IsOpenMap (e.symm.toLinearMap.comp (symImage Ax D)) :=
  LinearMap.isOpenMap_of_finiteDimensional _ (e.symm.surjective.comp sym_surjective)

theorem interior_quotient (e : V ≃ₗ[ℝ] Space Ax D) (hb : ∀ i, Ax (X i * X i - X i)) :
    e.symm ((ideal Ax D).mkQ (unit σ D)) ∈ interior (projected e) := by
  let U := {B : Sym σ D | size (offset B) < 1}
  have hopen : IsOpen U := by
    apply isOpen_lt _ continuous_const
    have hc : Continuous (offset (σ := σ) (D := D)) := by unfold offset; fun_prop
    exact continuous_size.comp hc
  let f := e.symm.toLinearMap.comp (symImage Ax D)
  refine interior_maximal (t := f '' U) ?_ (open_image e _ hopen) ?_
  · rintro _ ⟨B,hB,rfl⟩
    refine ⟨B.val,nearby hB,?_⟩
    exact e.apply_symm_apply (image Ax D B.val)
  · obtain ⟨hp,he⟩ := identity_gram (D := D) hb
    let A : Sym σ D := ⟨_,hp.isHermitian⟩
    refine ⟨A,?_,congrArg e.symm he⟩
    change size ((scaleFactor σ D)⁻¹ • (scaleFactor σ D • (1 + addend σ D)) -
      (1 + addend σ D)) < 1
    rw [inv_smul_smul₀ scale_pos.ne',sub_self]
    simp [size]

theorem pullback (e : V ≃ₗ[ℝ] Trunc σ D) (hb : ∀ i, Ax (X i * X i - X i)) :
    e.symm (unit σ D) ∈ interior {x | InCone Ax D (e x).val} := by
  let b := (Module.finBasis ℝ (Space Ax D)).equivFun
  let t := b.toLinearMap.comp ((ideal Ax D).mkQ.comp e.toLinearMap)
  have ht := t.continuous_of_finiteDimensional
  have h : t (e.symm (unit σ D)) ∈ interior (projected b.symm) := by
    change b ((ideal Ax D).mkQ (e (e.symm (unit σ D)))) ∈ _
    rw [e.apply_symm_apply]
    exact interior_quotient b.symm hb
  refine interior_maximal (t := t ⁻¹' interior (projected b.symm)) ?_
    (isOpen_interior.preimage ht) h
  intro x hx
  have hm : t x ∈ projected b.symm := interior_subset hx
  obtain ⟨A,ha,he⟩ := hm
  change b.symm (b ((ideal Ax D).mkQ (e x))) = _ at he
  rw [b.symm_apply_apply] at he
  exact of_gram ha he

end PersistentTrace.Moments.Gram
