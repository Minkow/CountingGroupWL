module
public import Proof.FourierIdeal

@[expose] public section

/-!
A zero on an affine solution space is detected by the local relations.
The subspace of tested equations may vary with the monomial.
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
variable {g : Geometry p V} {w : Phase p F} {r a : ℕ} {t : Local g r}
variable {K : Submodule (ZMod p) V} {u : V} {f : V → F}

/-- The offset realizes the partial right-hand sides on the tested
subspace. It suffices to check differences up to twice the usable radius. -/
def Realizes (t : Local g r) (K : Submodule (ZMod p) V) (u : V) : Prop :=
  ∀ x ∈ K, g.cost x ≤ 2*r → g.pair x u = t.θ x

variable [Fintype V]

/-- Orthogonality after restriction to an affine subspace. -/
lemma sum_on_coset (hu : Realizes t K u) (ha : a ≤ r) {y : V} (hy : g.cost y ≤ a)
    (hf : f ∈ band g w a) :
    (∑ v : g.perp K, f (u + v.val) * wave g w (-y) (u + v.val)) =
      (Fintype.card (g.perp K) : F) * moment g w t K y f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x, hx, rfl⟩ := h
    have step (v : g.perp K) :
        wave g w x (u + v.val) * wave g w (-y) (u + v.val) =
          wave g w (x-y) u * wave g w (x-y) v.val := by
      rw [← Pi.mul_apply, ← wave_add, ← sub_eq_add_neg, wave_eval_add]
    simp_rw [step, ← Finset.mul_sum]
    rw [sum_wave_perp, moment_wave, mul_comm]
    have hxy := g.sub x y
    split
    · next hK => rw [show wave g w (x-y) u = w.χ (t.θ (x-y)) by
        rw [wave, hu _ hK (by omega)]]
    · simp
  | zero => simp
  | add _ _ _ _ i j => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, i, j, map_add, mul_add]
  | smul z _ _ i =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, i, map_smul]
    exact mul_left_comm _ _ _

theorem vanishing (ha : a ≤ r) (hK : K ≤ t.L) (hu : Realizes t K u)
    (hf : f ∈ band g w a) (hz : ∀ v ∈ g.perp K, f (u+v) = 0) :
    f ∈ relations g w t a := by
  apply relations_of_moment hK hf
  intro y hy
  have e := sum_on_coset hu ha hy hf
  simp only [hz _ (Subtype.property _), zero_mul, Finset.sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (card_nezero w)

/-- A convenient all-in-one interface for a forbidden assignment.
The observation space H controls its Fourier support. The equations K force
a local isomorphism and need only lie in L. -/
theorem forbidden (ha : a ≤ r) {H : Submodule (ZMod p) V}
    (hH : ∀ x ∈ H, g.cost x ≤ a) (hinv : ∀ x v, v ∈ g.perp H → f (x+v) = f x)
    (hK : K ≤ t.L) (hu : Realizes t K u) (hz : ∀ v ∈ g.perp K, f (u+v) = 0) :
    f ∈ relations g w t a :=
  vanishing ha hK hu (band_of_invariant w H hH hinv) hz

end PersistentTrace.Fourier
