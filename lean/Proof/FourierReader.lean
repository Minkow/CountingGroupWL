module
public import Proof.FourierCheap
public import Proof.FourierBad
public import Proof.FourierEvaluation

@[expose] public section

/-!
A common interface for the original groups, the synchronized pair, and
the port graphs. The data mention only the actual bit tests and failure
of local assignments. The Fourier and counting assertions are derived
from them in separate theorems.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial Matrix Counting
open scoped Classical
universe u v
variable {p : ℕ} [Fact p.Prime] {d e b : ℕ} {A B : Type}

/-- A family of bijections and its row and column tests. -/
structure Reader (T : Full (ZMod p) d) (i : Fin d) (b : ℕ) (bad : Finset (A × B) → Prop) where
  π : Full (ZMod p) d → A ≃ B
  read : A × B → Spec (ZMod p) Slots d
  holds : ∀ x U, π U x.1 = x.2 ↔ (read x).Holds U
  cost : ∀ x, (read x).rho ≤ b
  exclude : ∀ S, bad S → Excluded T i (Spec.conj read S)

variable {bad : Finset (A × B) → Prop} {T : Full (ZMod p) d} {i : Fin d}

/-- A group reader may establish the marked condition by working on any
subgroup containing the assigned source elements. -/
def groupReader [Group A] [Group B] (hbad : BadOnSubgroup bad)
    (π : Full (ZMod p) d → A ≃ B) (read : A × B → Spec (ZMod p) Slots d)
    (holds : ∀ x U, π U x.1 = x.2 ↔ (read x).Holds U)
    (bound : ∀ x, (read x).rho ≤ b)
    (localIso : ∀ S U, (Spec.conj read S).Holds U →
      (∀ x ∈ (Spec.conj read S).colSpan (Sum.inl 0), (boundary T U - single i i 1) *ᵥ x = 0) →
      ∃ H : Subgroup A, (∀ x ∈ S, x.1 ∈ H) ∧
        ∀ x ∈ H, ∀ y ∈ H, π U (x*y) = π U x * π U y) :
    Reader T i b bad where
  π := π
  read := read
  holds := holds
  cost := bound
  exclude S hS U hU hZ := by
    obtain ⟨H, hH, hmul⟩ := localIso S U hU hZ
    exact hbad S hS (π U)
      (fun x hx => (holds x U).mpr ((Spec.holds_conj read S U).mp hU x hx)) H hH hmul

namespace Reader
variable (R : Reader T i b bad)

/-- The specification of a monomial depends on its set of variables. -/
def tests (m : (A × B) →₀ ℕ) := Spec.conj R.read m.support

lemma holds_tests (m : (A × B) →₀ ℕ) (U : Full (ZMod p) d) :
    (R.tests m).Holds U ↔ ∀ x ∈ m.support, R.π U x.1 = x.2 := by
  simp only [tests, Spec.holds_conj, R.holds]

def restricted (he : e ≤ d) (U : Full (ZMod p) d) (Z : Sample (ZMod p) e) : A ≃ B :=
  R.π (U + iota he Z)

variable {F : Type u} [Field F] {E : Type v} [Field E]

lemma eval_mono (φ : F →+* E) (he : e ≤ d) (U : Full (ZMod p) d)
    (m : (A × B) →₀ ℕ) (Z : Sample (ZMod p) e) :
    evaluate φ (R.restricted he U) (monomial m 1) Z =
      if (R.tests m).Holds (U + iota he Z) then 1 else 0 := by
  rw [evaluate_mono, R.holds_tests]
  unfold restricted
  congr 1

lemma eval_X (φ : F →+* E) (he : e ≤ d) (U : Full (ZMod p) d)
    (x : A × B) (Z : Sample (ZMod p) e) :
    evaluate φ (R.restricted he U) (X x) Z =
      if (R.read x).Holds (U + iota he Z) then 1 else 0 := by
  rw [evaluate_X, ← R.holds x]
  rfl

lemma bit_band (φ : F →+* E) (w : Phase p E) (he : e ≤ d) (U : Full (ZMod p) d)
    (x : A × B) :
    evaluate φ (R.restricted he U) (X x) ∈ band (matrixGeometry p (Fin e) (Fin 8)) w b :=
  band_mono (R.cost x) (restricted_band w he (R.read x) U (R.eval_X φ he U x))

end Reader

end PersistentTrace.Fourier
