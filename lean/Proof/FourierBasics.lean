module
public import PersistentTrace
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
Finite Fourier analysis for a prime-field parameter space.  We keep the
coefficient field separate from the field of the pairing.  The hypotheses
on a character are instantiated over an algebraic closure and over ℂ
in the companion file on roots of unity.
-/

set_option autoImplicit false

noncomputable section
namespace PersistentTrace.Fourier
universe u
open Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable {F : Type u} [Field F]

/-- An additive character of the prime field, with a faithful phase. -/
structure Phase (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] where
  χ : ZMod p → F
  zero : χ 0 = 1
  add : ∀ x y, χ (x + y) = χ x * χ y
  one : ∀ x, χ x = 1 → x = 0
  char : (p : F) ≠ 0

/-- A self-duality and a translation-invariant notion of frequency cost. -/
structure Geometry (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] where
  pair : V →ₗ[ZMod p] Module.Dual (ZMod p) V
  symm : ∀ x y, pair x y = pair y x
  rep : Function.Surjective pair
  cost : V → ℕ
  zero : cost 0 = 0
  add : ∀ x y, cost (x + y) ≤ cost x + cost y
  neg : ∀ x, cost (-x) = cost x

/-- Partial data on L through radius 2r. Only legal sums enter the proofs. -/
structure Local (g : Geometry p V) (r : ℕ) where
  L : Submodule (ZMod p) V
  θ : V → ZMod p
  zero : θ 0 = 0
  add : ∀ {x y}, x ∈ L → y ∈ L → g.cost x ≤ 2*r → g.cost y ≤ 2*r →
    g.cost (x+y) ≤ 2*r → θ (x+y) = θ x + θ y

variable (g : Geometry p V) (w : Phase p F) {r a b : ℕ} (t : Local g r)

lemma Phase.ne_zero (z : ZMod p) : w.χ z ≠ 0 := by
  have h := w.add z (-z)
  rw [add_neg_cancel, w.zero] at h
  intro hz
  simp [hz] at h

lemma Geometry.sub (x y : V) : g.cost (x-y) ≤ g.cost x + g.cost y := by
  simpa [sub_eq_add_neg, g.neg] using g.add x (-y)

def Geometry.perp (K : Submodule (ZMod p) V) : Submodule (ZMod p) V :=
  K.dualAnnihilator.comap g.pair

lemma Geometry.mem_perp (K : Submodule (ZMod p) V) (u : V) :
    u ∈ g.perp K ↔ ∀ x ∈ K, g.pair x u = 0 := by
  simp only [Geometry.perp, mem_comap, mem_dualAnnihilator, g.symm u]

lemma Geometry.exists_separator (K : Submodule (ZMod p) V) {x : V} (hx : x ∉ K) :
    ∃ u : g.perp K, g.pair x u.val ≠ 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hx
  push Not at hx
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨u, rfl⟩ := g.rep f
  exact ⟨⟨u, hf⟩, by simpa only [g.symm x] using hfx⟩

/-- Character indexed by x, evaluated at the parameter u. -/
def wave (x : V) : V → F := fun u => w.χ (g.pair x u)

lemma wave_zero : wave g w 0 = 1 := by
  ext u
  simp [wave, w.zero]

lemma wave_add (x y : V) : wave g w (x + y) = wave g w x * wave g w y := by
  ext u
  simp [wave, w.add]

lemma wave_eval_add (x u v : V) :
    wave g w x (u+v) = wave g w x u * wave g w x v := by
  simp [wave, w.add]

lemma wave_symm (x u : V) : wave g w x u = wave g w u x := congrArg w.χ (g.symm x u)

lemma wave_ne_one {x u : V} (h : g.pair x u ≠ 0) : wave g w x u ≠ 1 :=
  fun e => h (w.one _ e)

lemma card_nezero (w : Phase p F) {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W] :
    (Fintype.card W : F) ≠ 0 := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow]
  exact pow_ne_zero _ w.char

/-- Translating the summation variable multiplies the sum by a nontrivial
phase, forcing cancellation. The factor f may be any invariant function. -/
lemma sum_translate {W : Type} [AddCommGroup W] [Fintype W] (f : W → F) (u : W) (z : F)
    (hz : z ≠ 1) (hf : ∀ v, f (v+u) = f v * z) : ∑ v, f v = 0 := by
  have he : (∑ v, f v) * z = ∑ v, f v := by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight u) _ _ fun v => (hf v).symm
  by_contra h
  exact hz (mul_left_cancel₀ h (he.trans (mul_one _).symm))

variable [Fintype V]

lemma sum_wave (x : V) :
    ∑ u, wave g w x u = if x = 0 then (Fintype.card V : F) else 0 := by
  split
  · next hx => simp [hx, wave_zero]
  · next hx =>
      obtain ⟨u, hu⟩ := g.exists_separator ⊥ (by simpa using hx)
      exact sum_translate _ u.val _ (wave_ne_one g w hu) (fun v => wave_eval_add g w x v _)

lemma sum_wave_perp (K : Submodule (ZMod p) V) (x : V) :
    ∑ u : g.perp K, wave g w x u.val =
      if x ∈ K then (Fintype.card (g.perp K) : F) else 0 := by
  split
  · next hx =>
      have h (u : g.perp K) : wave g w x u.val = 1 := by
        rw [wave, (g.mem_perp K _).mp u.property x hx, w.zero]
      simp [h]
  · next hx =>
      obtain ⟨u, hu⟩ := g.exists_separator K hx
      exact sum_translate (fun v : g.perp K => wave g w x v.val) u _ (wave_ne_one g w hu)
        (fun v => wave_eval_add g w x v.val _)

/-- Normalized Fourier coefficients. -/
def coeff (x : V) : (V → F) →ₗ[F] F where
  toFun f := (Fintype.card V : F)⁻¹ * ∑ u, f u * wave g w (-x) u
  map_add' f h := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

lemma coeff_wave (x y : V) :
    coeff g w x (wave g w y) = if y = x then 1 else 0 := by
  change _ * ∑ u, (wave g w y * wave g w (-x)) u = _
  rw [← wave_add, sum_wave, ← sub_eq_add_neg, sub_eq_zero]
  split
  · exact inv_mul_cancel₀ (card_nezero (W := V) w)
  · exact mul_zero _

/-- Fourier inversion in the coefficient field. This needs only that the
field characteristic does not divide p. -/
lemma expansion (f : V → F) : ∑ x, coeff g w x f • wave g w x = f := by
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, LinearMap.coe_mk,
    AddHom.coe_mk, mul_assoc, ← Finset.mul_sum]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have h (v x : V) : wave g w (-x) v * wave g w x u = wave g w (u - v) x := by
    rw [wave_symm g w (u-v), sub_eq_add_neg, wave_eval_add, mul_comm]
    simp [wave]
  simp_rw [h, ← Finset.mul_sum, sum_wave, sub_eq_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ (card_nezero (W := V) w), mul_one]

/-- Invariance under translations by the annihilator removes every
frequency outside the observed space. -/
lemma coeff_zero_of_invariant (K : Submodule (ZMod p) V) (f : V → F)
    (hf : ∀ u v, v ∈ g.perp K → f (u+v) = f u) {x : V} (hx : x ∉ K) : coeff g w x f = 0 := by
  obtain ⟨v, hv⟩ := g.exists_separator K (x := -x) (by simpa using hx)
  change _ * ∑ u, f u * wave g w (-x) u = _
  suffices (∑ u, f u * wave g w (-x) u) = 0 by rw [this, mul_zero]
  apply sum_translate _ v.val _ (wave_ne_one g w hv)
  intro u
  rw [hf u _ v.property, wave_eval_add, mul_assoc]

end PersistentTrace.Fourier
