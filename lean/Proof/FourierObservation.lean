module
public import Proof.FourierTrace
public import Proof.CountSpec
public import Proof.CountCorner

@[expose] public section

/-!
Observation cost and the Fourier support of a restricted monomial. We
use the orthogonal complement of the row space to bound the rank of each
frequency, then factor through the quotient by the full observation kernel
before compressing to the corner.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Matrix Module Submodule Counting
open scoped Classical

variable {K ι : Type} [Field K] {d e : ℕ}

/-- Orthogonality to every unobserved matrix direction bounds rank.
A coefficient A must send the annihilator of R into S. -/
lemma rank_of_trace_tests (R S : Submodule K (Vec K d)) (A : Mat K d)
    (h : ∀ X : Mat K d, (∀ r ∈ R, Xᵀ *ᵥ r = 0) → (∀ s ∈ S, X *ᵥ s = 0) →
      trace (A * X) = 0) :
    A.rank ≤ finrank K R + finrank K S := by
  let E := dotProductEquiv K (Fin d)
  let j : R.dualAnnihilator →ₗ[K] Vec K d :=
    E.symm.toLinearMap.comp R.dualAnnihilator.subtype
  have hj : Function.Injective j := E.symm.injective.comp R.dualAnnihilator.injective_subtype
  let B := A.mulVecLin.comp j
  have hB : LinearMap.range B ≤ S := by
    rintro _ ⟨x, rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
    intro f hf
    obtain ⟨y, rfl⟩ := E.surjective f
    have hx (r : Vec K d) (hr : r ∈ R) : j x ⬝ᵥ r = 0 := by
      change E (E.symm x.val) r = _
      rw [E.apply_symm_apply]
      exact (mem_dualAnnihilator _).mp x.property r hr
    have hy (s : Vec K d) (hs : s ∈ S) : y ⬝ᵥ s = 0 :=
      (mem_dualAnnihilator _).mp hf s hs
    have he := h (vecMulVec (j x) y)
      (fun r hr => by rw [transpose_vecMulVec, vecMulVec_mulVec, hx r hr]; simp)
      (fun s hs => by rw [vecMulVec_mulVec, hy s hs]; simp)
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at he
    exact he
  let J : LinearMap.ker B →ₗ[K] LinearMap.ker A.mulVecLin :=
    LinearMap.codRestrict _ (j.comp (LinearMap.ker B).subtype) (fun x => x.property)
  have hJ : Function.Injective J := by
    intro x y hxy
    exact Subtype.ext (hj (congrArg Subtype.val hxy))
  have hi := LinearMap.finrank_le_finrank_of_injective hJ
  have hs := finrank_mono hB
  have hR := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB' := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := R.dualAnnihilator) (V₂ := Vec K d) B
  change finrank K (LinearMap.range A.mulVecLin) ≤ _
  apply Nat.le_of_add_le_add_right (b := finrank K (LinearMap.ker A.mulVecLin))
  calc
    _ = finrank K R + (finrank K (LinearMap.range B) + finrank K (LinearMap.ker B)) := by
      exact hA.trans (hR.symm.trans (congrArg (finrank K R + ·) hB'.symm))
    _ ≤ finrank K R + (finrank K S + finrank K (LinearMap.ker A.mulVecLin)) :=
      Nat.add_le_add_left (Nat.add_le_add hs hi) _
    _ = _ := (Nat.add_assoc _ _ _).symm

/-- A perturbation in this kernel leaves every test, including a repeated
or inconsistent test, unchanged. -/
def readKernel (M : Spec K ι d) : Submodule K (ι → Mat K d) where
  carrier := {X | (∀ i, ∀ r ∈ M.rowSpan i, (X i)ᵀ *ᵥ r = 0) ∧
    (∀ i, ∀ s ∈ M.colSpan i, X i *ᵥ s = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    exact ⟨fun i r hr => by simp [add_mulVec, hX i r hr, hY i r hr],
      fun i s hs => by simp [add_mulVec, hX' i s hs, hY' i s hs]⟩
  smul_mem' := by
    rintro z X ⟨hX, hX'⟩
    exact ⟨fun i r hr => by simp [smul_mulVec, hX i r hr],
      fun i s hs => by simp [smul_mulVec, hX' i s hs]⟩

lemma holds_add_iff (M : Spec K ι d) (U X : ι → Mat K d) (hX : X ∈ readKernel M) :
    M.Holds (U+X) ↔ M.Holds U := by
  have hr (i : ι) (q : Vec K d × Vec K d) (hq : q ∈ M.rows i) :
      ((U+X) i)ᵀ *ᵥ q.1 = (U i)ᵀ *ᵥ q.1 := by
    have hv : q.1 ∈ M.rowSpan i := subset_span ⟨q, hq, rfl⟩
    rw [Pi.add_apply, transpose_add, add_mulVec, hX.1 i q.1 hv, add_zero]
  have hs (i : ι) (q : Vec K d × Vec K d) (hq : q ∈ M.cols i) :
      (U+X) i *ᵥ q.1 = U i *ᵥ q.1 := by
    have hv : q.1 ∈ M.colSpan i := subset_span ⟨q, hq, rfl⟩
    rw [Pi.add_apply, add_mulVec, hX.2 i q.1 hv, add_zero]
  constructor
  · rintro ⟨ho, hR, hS⟩
    exact ⟨ho, fun i q h => (hr i q h).symm.trans (hR i q h),
      fun i q h => (hs i q h).symm.trans (hS i q h)⟩
  · rintro ⟨ho, hR, hS⟩
    exact ⟨ho, fun i q h => (hr i q h).trans (hR i q h),
      fun i q h => (hs i q h).trans (hS i q h)⟩

lemma cost_of_kernel [Fintype ι] (M : Spec K ι d) (ξ : ι → Mat K d)
    (h : ∀ X ∈ readKernel M, pair ξ X = 0) : cost ξ ≤ M.rho := by
  apply cost_le.mpr
  intro i
  refine le_trans (rank_of_trace_tests _ _ _ ?_) (M.dim_le_rho i)
  intro X hr hs
  have hX : Pi.single i X ∈ readKernel M := by
    constructor
    · intro j r hj
      by_cases he : j = i
      · subst j; simpa using hr r hj
      · simp [he]
    · intro j s hj
      by_cases he : j = i
      · subst j; simpa using hs s hj
      · simp [he]
  have he := h _ hX
  rw [pair, Finset.sum_eq_single i] at he
  · simpa using he
  · intro j _ hj
    simp [hj]
  · simp

/-- Frequencies of the restricted function extend first to the full
annihilator. This avoids assuming independence among the eighteen slots. -/
lemma cost_of_restricted_kernel (he : e ≤ d) (M : Spec K Slots d) (ξ : Sample K e)
    (h : ∀ Z ∈ (readKernel M).comap (iota he), pair ξ Z = 0) :
    cost ξ ≤ M.rho := by
  let q := (readKernel M).mkQ
  obtain ⟨f, hf⟩ := (factor_iff (q.comp (iota he)) (pairing ξ)).mpr (by
    intro Z hZ
    have hz : iota he Z ∈ readKernel M := (Submodule.Quotient.mk_eq_zero _).mp hZ
    exact h Z hz)
  obtain ⟨η, hη⟩ := pairing_bijective.surjective (f.comp q)
  have bound : cost η ≤ M.rho := by
    apply cost_of_kernel M
    intro X hX
    change pairing η X = _
    rw [hη, LinearMap.comp_apply, show q X = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hX,
      map_zero]
  have ec : ξ = fun i => compress he (η (.inl i)) := by
    apply pairing_bijective.injective
    apply LinearMap.ext
    intro Z
    rw [pairing_apply, pairing_apply, ← pair_iota]
    change pairing ξ Z = pairing η (iota he Z)
    rw [hη]
    exact (LinearMap.congr_fun hf Z).symm
  rw [ec]
  exact cost_le.mpr fun i => (compress_rank he _).trans ((rank_le_cost η (.inl i)).trans bound)

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]

/-- Fourier support of every monomial represented by its full list of row
and column tests after a common affine restriction. -/
theorem restricted_band (w : Phase p F) (he : e ≤ d) (M : Spec (ZMod p) Slots d)
    (U : Full (ZMod p) d) {f : Sample (ZMod p) e → F}
    (hf : ∀ Z, f Z = if M.Holds (U + iota he Z) then 1 else 0) :
    f ∈ band (matrixGeometry p (Fin e) (Fin 8)) w M.rho := by
  refine matrix_band w ((readKernel M).comap (iota he)) (cost_of_restricted_kernel he M) ?_
  intro Z Y hY
  rw [hf, hf, map_add, ← add_assoc, holds_add_iff M _ _ hY]

end PersistentTrace.Fourier
