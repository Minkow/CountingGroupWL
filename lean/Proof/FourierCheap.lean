module
public import Proof.FourierObservation
public import Proof.CornerCoset

@[expose] public section

/-!
The cheap-monomial lemma. A forbidden assignment is ruled out on the
whole affine solution space, even when the specification has arbitrarily
many linearly dependent tests.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Matrix Counting
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
variable {e d s : ℕ}

/-- Local obstruction needed from the group or graph encoding. -/
def Excluded (B : Full (ZMod p) d) (i : Fin d) (M : Spec (ZMod p) Slots d) : Prop :=
  ∀ X : Full (ZMod p) d, M.Holds X →
    (∀ x ∈ M.colSpan (Sum.inl 0), (boundary B X - single i i 1) *ᵥ x = 0) → False

/-- Each observation bit may be any function whose indicator is exactly
represented by the prescribed tests. -/
theorem cheap {A : Sample (ZMod p) e} (h : Data (delta A) cost)
    (i : Fin e) (he : e ≤ d) (hs : 48 * (2 * (2*s)) < Fintype.card (Fin e))
    (M : Spec (ZMod p) Slots d) (hM : M.rho ≤ s)
    (B U : Full (ZMod p) d)
    (hb : ∀ Z, boundary B (U + iota he Z) = corner he (boundary A Z))
    (w : Phase p F) {f : Sample (ZMod p) e → F}
    (hf : ∀ Z, f Z = if M.Holds (U + iota he Z) then 1 else 0)
    (hx : Excluded B (Fin.castLE he i) M) :
    f ∈ relations (matrixGeometry p (Fin e) (Fin 8)) w (traceLocal h i hs) s := by
  have hd : 48 * (2 * s) < e := by rw [Fintype.card_fin] at hs; omega
  obtain ⟨K, Y, hK, _, hY, hZ⟩ := cheap_coset h i he hd M hM B U hb
  have hband := band_mono hM (restricted_band w he M U hf)
  apply matrix_vanishing h i hs (by omega) hband K hK Y (fun x hx _ => hY x hx)
  intro Z hv
  rw [hf]
  exact ite_eq_right fun hp => hx _ hp (hZ Z hv)

end PersistentTrace.Fourier
