module
public import Proof.Presentation
public import Proof.Commutator

@[expose] public section

/-! The map κ on the presentation and the matrix-unit section. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix Submodule
variable {K W n : Type} [Field K] [Fintype n] [DecidableEq n] [AddCommGroup W] [Module K W]
variable {D : Matrix n n K →ₗ[K] W} {c : W → ℕ} {s v : ℕ}
local notation "M" => Matrix n n K

theorem kappa_same (h : Data D c) (hv : 48 * v < Fintype.card n) {X Y : M}
    (hx : c (D X) ≤ v) (he : D X = D Y) : κ h X = κ h Y := by
  have a := lift_spec h X
  have b := lift_spec h Y
  rw [← he] at b
  exact unique h (a.1.trans b.1.symm) (by omega)

theorem kappa_add (h : Data D c) (hv : 48 * v < Fintype.card n) {X Y : M}
    (hx : c (D X) ≤ v) (hy : c (D Y) ≤ v) (hz : c (D (X + Y)) ≤ v) :
    κ h (X + Y) = κ h X + κ h Y := by
  have a := lift_spec h X
  have b := lift_spec h Y
  have d := lift_spec h (X + Y)
  have r := radd (κ h X) (κ h Y)
  exact unique h (by rw [d.1, map_add, map_add, a.1, b.1]) (by omega)

theorem kappa_smul (h : Data D c) (hv : 48 * v < Fintype.card n) (a : K) {X : M}
    (hx : c (D X) ≤ v) (hy : c (D (a • X)) ≤ v) :
    κ h (a • X) = a • κ h X := by
  have b := lift_spec h X
  have d := lift_spec h (a • X)
  have r := rscale a (κ h X)
  exact unique h (by rw [d.1, map_smul, map_smul, b.1]) (by omega)

theorem kappa_low (h : Data D c) {X : M} (hl : 33 * X.rank < Fintype.card n) :
    κ h X = X := by
  have a := lift_spec h X
  have b := h.upper X
  exact unique h a.1 (by omega)

namespace Presentation

def liftMatrix (h : Data D c) (hv : 48 * v < Fintype.card n) :
    Q D c v →ₗ[K] M :=
  lift (fun x : Small D c v => κ h x.val) (by
    constructor
    · exact fun x _ e => kappa_same h hv x.property e
    · intro x y z e
      have hz := z.property
      rw [e] at hz ⊢
      exact kappa_add h hv x.property y.property hz
    · intro a x y e
      have hy := y.property
      rw [e] at hy ⊢
      exact kappa_smul h hv a x.property hy)

@[simp] theorem liftMatrix_symbol (h : Data D c) (hv : 48 * v < Fintype.card n)
    (x : Small D c v) : liftMatrix h hv (symbol D c v x) = κ h x.val :=
  lift_symbol _ _ _

theorem recover (h : Data D c) (hv : 48 * v < Fintype.card n) :
    D.comp (liftMatrix h hv) = forget D c v := by
  apply on_symbols
  intro x
  simp only [LinearMap.comp_apply, liftMatrix_symbol, forget_symbol]
  exact (lift_spec h x.val).1

def cell (h : Data D c) (hv : 2 ≤ v) (i j : n) : Small D c v :=
  ⟨single i j 1, (h.upper _).trans (by have := unitRank (K := K) i j; omega)⟩

def embedMatrix (h : Data D c) (hv : 2 ≤ v) : M →ₗ[K] Q D c v where
  toFun T := ∑ i, ∑ j, T i j • symbol D c v (cell h hv i j)
  map_add' T U := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a T := by simp [mul_smul, Finset.smul_sum]

theorem eval_embed (h : Data D c) (hv : 2 ≤ v) (T : M) :
    evaluate D c v (embedMatrix h hv T) = J D c v T := by
  ext t
  simp [embedMatrix, J, cell, Finset.sum_apply]

theorem retract (h : Data D c) (hv : 2 ≤ v) (hv' : 48 * v < Fintype.card n) (T : M) :
    liftMatrix h hv' (embedMatrix h hv T) = T := by
  have g (i j : n) : κ h (cell h hv i j).val = single i j 1 := by
    apply kappa_low h
    have := unitRank (K := K) i j
    change 33 * (single i j (1 : K)).rank < _
    omega
  simp only [embedMatrix, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    liftMatrix_symbol, g, smul_single, smul_eq_mul, mul_one]
  exact (matrix_eq_sum_single T).symm

theorem embed_forget (h : Data D c) (hv : 2 ≤ v) (hv' : 48 * v < Fintype.card n)
    (T : M) : forget D c v (embedMatrix h hv T) = D T := by
  rw [← recover h hv', LinearMap.comp_apply, retract]

theorem change_eq (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v)
    (hv : 48 * v < Fintype.card n) :
    changeRadius D c (show s ≤ v by omega) =
      (embedMatrix h (show 2 ≤ v by omega)).comp
        (liftMatrix h (show 48 * s < Fintype.card n by omega)) := by
  apply on_symbols
  intro x
  rw [change_symbol, LinearMap.comp_apply, liftMatrix_symbol]
  apply evaluate_injective
  rw [eval_symbol, eval_embed]
  ext f
  have a := lift_spec h x.val
  have b := x.property
  exact ((expand h (by omega) f (κ h x.val) (by omega)).trans (f.same _ _ a.1)).symm

theorem change_embed (h : Data D c) (hs : 2 ≤ s) (hsv : s ≤ v) (T : M) :
    changeRadius D c hsv (embedMatrix h hs T) = embedMatrix h (hs.trans hsv) T := by
  simp [embedMatrix]
  rfl

theorem range_eq (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v)
    (hv : 48 * v < Fintype.card n) :
    LinearMap.range (changeRadius D c (show s ≤ v by omega)) =
      LinearMap.range (embedMatrix h (show 2 ≤ v by omega)) := by
  apply le_antisymm
  · rw [change_eq h hs hsv hv]; exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨T, rfl⟩
    exact ⟨_, change_embed h hs (by omega) T⟩

/-- First assertion of one-dimensional persistence. -/
def presentationEquiv (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v)
    (hv : 48 * v < Fintype.card n) :
    LinearMap.range (changeRadius D c (show s ≤ v by omega)) ≃ₗ[K] M :=
  (LinearEquiv.ofEq _ _ (range_eq h hs hsv hv)).trans
    (LinearEquiv.ofInjective _ (Function.LeftInverse.injective (retract h (by omega) hv))).symm


def traceClass (h : Data D c) (hv : 2 ≤ v) : Q D c v :=
  ∑ i, symbol D c v (cell h hv i i)

theorem embed_one (h : Data D c) (hv : 2 ≤ v) :
    embedMatrix h hv 1 = traceClass h hv := by
  simp [traceClass, embedMatrix, Matrix.one_apply, ite_smul]

/-- The persistent line is generated by the *sum* of the d diagonal symbols.
In particular no assumption on the characteristic relative to d is needed. -/
theorem kernelImage_eq (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v)
    (hv : 48 * v < Fintype.card n) :
    kernelImage D c (show s ≤ v by omega) = K ∙ traceClass h (show 2 ≤ v by omega) := by
  have hv2 : 2 ≤ v := by omega
  have hle : s ≤ v := by omega
  rw [← embed_one]
  apply le_antisymm
  · intro y hy
    have hz := LinearMap.mem_ker.mp (kernelImage_le hle hy)
    obtain ⟨T, rfl⟩ : y ∈ LinearMap.range (embedMatrix h hv2) := by
      rw [← range_eq h hs hsv hv]
      obtain ⟨x, _, rfl⟩ := hy
      exact ⟨x, rfl⟩
    rw [embed_forget h hv2 hv] at hz
    obtain ⟨a, rfl⟩ := ker_scalar h T hz
    exact mem_span_singleton.mpr ⟨a, (map_smul _ _ _).symm⟩
  · apply span_le.mpr
    rintro _ (rfl : _ = _)
    refine ⟨embedMatrix h hs 1, LinearMap.mem_ker.mpr ?_, change_embed h hs hle 1⟩
    rw [embed_forget h hs (by omega), h.scalar]

def detector (h : Data D c) (hv : 48 * v < Fintype.card n) (i : n) :
    Module.Dual K (Q D c v) :=
  (traceDual (single i i 1)).comp (liftMatrix h hv)

theorem detect (h : Data D c) (hv2 : 2 ≤ v) (hv : 48 * v < Fintype.card n) (i : n) :
    detector h hv i (traceClass h hv2) = 1 := by
  rw [← embed_one, detector, LinearMap.comp_apply, retract h hv2 hv]
  simp [traceDual]

theorem traceClass_nonzero (h : Data D c) (hv2 : 2 ≤ v)
    (hv : 48 * v < Fintype.card n) : traceClass h hv2 ≠ 0 := by
  obtain ⟨i⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  intro hz
  have hi := detect h hv2 hv i
  rw [hz, map_zero] at hi
  exact zero_ne_one hi

end Presentation
end PersistentTrace
