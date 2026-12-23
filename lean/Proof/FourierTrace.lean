module
public import Proof.FourierCoset
public import Proof.LocalTrace

@[expose] public section

/-!
The geometry from the commutator and the local trace. These lemmas turn
kernel and affine-solution statements on matrix tuples into the Fourier
conclusions used by the proof systems.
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
variable {a r : ℕ}

/-- A common kernel formulation of the support bound. -/
lemma band_of_kernel [Fintype V] {g : Geometry p V} (w : Phase p F)
    (M : Submodule (ZMod p) V)
    (hM : ∀ x : V, (∀ v ∈ M, g.pair x v = 0) → g.cost x ≤ a)
    {f : V → F} (hf : ∀ u v, v ∈ M → f (u+v) = f u) : f ∈ band g w a := by
  apply band_iff.mpr
  intro x hx
  have h : ¬ ∀ v ∈ M, g.pair (-x) v = 0 := by
    intro h
    have hh := hM (-x) h
    rw [g.neg] at hh
    exact (not_le.mpr hx) hh
  push Not at h
  obtain ⟨v, hv, he⟩ := h
  change _ * ∑ u, f u * wave g w (-x) u = _
  suffices (∑ u, f u * wave g w (-x) u) = 0 by rw [this, mul_zero]
  apply sum_translate _ v _ (wave_ne_one g w he)
  intro u
  rw [hf u _ hv, wave_eval_add, mul_assoc]

variable {n ι : Type} [Fintype n] [Fintype ι]
local notation "D" => ι → Matrix n n (ZMod p)

def matrixGeometry (p : ℕ) [Fact p.Prime] (n ι : Type) [Fintype n] [Fintype ι] :
    Geometry p (ι → Matrix n n (ZMod p)) where
  pair := pairing
  symm := pair_comm
  rep := pairing_bijective.surjective
  cost := cost
  zero := cost_zero
  add := cost_add
  neg := cost_neg

variable [DecidableEq n] {A : ι → Matrix n n (ZMod p)}

def traceLocal (h : Data (delta A) cost) (i : n) (hr : 48*(2*r) < Fintype.card n) :
    Local (matrixGeometry p n ι) r where
  L := LinearMap.range (delta A)
  θ := theta h i
  zero := theta_zero h i
  add := theta_add h i hr

omit [DecidableEq n] in
lemma mem_perp_matrix (K : Submodule (ZMod p) D) (u : D) :
    u ∈ (matrixGeometry p n ι).perp K ↔ ∀ x ∈ K, pair x u = 0 :=
  (matrixGeometry p n ι).mem_perp K u

lemma matrix_band (w : Phase p F) (M : Submodule (ZMod p) D)
    (hM : ∀ x : D, (∀ v ∈ M, pair x v = 0) → cost x ≤ a)
    {f : D → F} (hf : ∀ u v, v ∈ M → f (u+v) = f u) :
    f ∈ band (matrixGeometry p n ι) w a :=
  band_of_kernel w M hM hf

lemma matrix_vanishing (h : Data (delta A) cost) (i : n)
    (hr : 48*(2*r) < Fintype.card n) (ha : a ≤ r)
    {w : Phase p F} {f : D → F} (hf : f ∈ band (matrixGeometry p n ι) w a)
    (K : Submodule (ZMod p) D) (hK : K ≤ LinearMap.range (delta A))
    (u : D) (hu : ∀ x ∈ K, cost x ≤ 2*r → pair x u = theta h i x)
    (hz : ∀ v : D, (∀ x ∈ K, pair x v = 0) → f (u+v) = 0) :
    f ∈ relations (matrixGeometry p n ι) w (traceLocal h i hr) a :=
  vanishing ha hK hu hf (fun v hv => hz v ((mem_perp_matrix K v).mp hv))

end PersistentTrace.Fourier
