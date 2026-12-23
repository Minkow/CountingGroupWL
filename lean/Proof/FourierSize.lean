module
public import Proof.FourierReader
public import Proof.FourierInvariant
public import Proof.CountBlocks

@[expose] public section

/-!
One restriction is selected for all charged monomials of the alleged
proof. The output lower bound covers ordinary PC, Boolean PC, dynamic
sparse lines with explicit multipliers, and explicit real equality SOS.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial Counting
open scoped Classical
universe u v
variable {A B : Type}

/-- All four conclusions on the same permutation axioms. S lists
distinct exponent vectors, including every used axiom. -/
structure Hard (F : Type u) [Field F] [Fintype A] [Fintype B] (bad : Finset (A × B) → Prop)
    (L : ℕ) : Prop where
  pc : ∀ S, PC (F := F) (PermAxiom bad) (Charged S) 1 → L ≤ S.card
  boolean : ∀ S, BooleanPC (F := F) (PermAxiom bad) (Charged S) 1 → L ≤ S.card
  sparse : ∀ S, Sparse (F := F) (PermAxiom bad) S 1 → L ≤ S.card
  sos : ∀ c : SOS (F := ℝ) (PermAxiom bad), ∀ S, c.Charges S → L ≤ S.card

variable {F : Type u} [Field F] {E : Type v} [Field E]
variable {bad : Finset (A × B) → Prop}

theorem Hard.weaken [Fintype A] [Fintype B] {L L' : ℕ} (h : Hard F bad L) (hl : L' ≤ L) :
    Hard F bad L' :=
  ⟨fun S hp => hl.trans (h.pc S hp), fun S hp => hl.trans (h.boolean S hp),
    fun S hp => hl.trans (h.sparse S hp), fun c S hc => hl.trans (h.sos c S hc)⟩

variable {p : ℕ} [Fact p.Prime] {e d b s : ℕ}
variable {T : Full (ZMod p) d} {i : Fin d} {S : Finset ((A × B) →₀ ℕ)}
variable {U : Full (ZMod p) d} {he : e ≤ d}
local notation "G" => matrixGeometry p (Fin e) (Fin 8)

namespace Reader

def Kills (R : Reader T i b bad) (he : e ≤ d) (s : ℕ)
    (S : Finset ((A × B) →₀ ℕ)) (U : Full (ZMod p) d) : Prop :=
  ∀ m ∈ S, s < (R.tests m).rho → ∀ Z, ¬ (R.tests m).Holds (U + iota he Z)

lemma offset (R : Reader T i b bad) (he : e ≤ d) (hd : d = 8192*e)
    (hm : Marginal (LinearMap.ker (boundary T))) (hS : S.card < p^(8*(e*e))) :
    ∃ U : Full (ZMod p) d, boundary T U = 0 ∧ R.Kills he (e/256) S U := by
  obtain ⟨U, hU⟩ := kill hd _ hm (iota he) R.tests S (by simpa only [ZMod.card] using hS)
  exact ⟨U.val, U.property, hU⟩

lemma killed (R : Reader T i b bad) (hk : R.Kills he s S U) (φ : F →+* E)
    {m : (A × B) →₀ ℕ} (hm : m ∈ S) (hr : s < (R.tests m).rho) :
    evaluate φ (R.restricted he U) (monomial m 1) = 0 := by
  ext Z
  rw [R.eval_mono, ite_eq_right (hk m hm hr Z)]
  rfl

lemma charged_band (R : Reader T i b bad) (hk : R.Kills he s S U)
    (φ : F →+* E) (w : Phase p E)
    (P : MvPolynomial (A × B) F) (hp : Charged S P) :
    evaluate φ (R.restricted he U) P ∈ band G w s := by
  refine evaluate_of_support _ _ _ _ ?_
  intro m hm
  by_cases hr : (R.tests m).rho ≤ s
  · exact band_mono hr (restricted_band w he _ _ (R.eval_mono φ he U m))
  · rw [R.killed hk φ (hp hm) (lt_of_not_ge hr)]
    exact Submodule.zero_mem _

variable [Fintype A] [Fintype B]
variable {A₀ : Sample (ZMod p) e} {i₀ : Fin e}

lemma charged_axiom (R : Reader T (Fin.castLE he i₀) b bad)
    (hk : R.Kills he s S U) (h : Data (delta A₀) PersistentTrace.cost)
    (hs : 48*(2*(2*s)) < Fintype.card (Fin e))
    (ht : ∀ Z, boundary T (U + iota he Z) = corner he (boundary A₀ Z))
    (φ : F →+* E) (w : Phase p E)
    (P : MvPolynomial (A × B) F) (ha : PermAxiom bad P) (ho : Charged S P) :
    evaluate φ (R.restricted he U) P ∈ relations G w (traceLocal h i₀ hs) s := by
  refine evaluate_axiom φ _ bad (Charged S) _ ?_ ha ho
  intro m hm hmo
  by_cases hr : (R.tests m).rho ≤ s
  · exact cheap h i₀ he hs _ hr T U ht w (R.eval_mono φ he U m) (R.exclude _ hm)
  · have hmS : m ∈ S := hmo (by simp [support_monomial])
    rw [R.killed hk φ hmS (lt_of_not_ge hr)]
    exact Submodule.zero_mem _

/-- At this offset, both kinds of multiplier are admissible. Dynamic
sparse multipliers must be listed, whereas ordinary PC variables need
only satisfy the per-bit bound. -/
theorem exclude_pc (R : Reader T (Fin.castLE he i₀) b bad)
    (hk : R.Kills he s S U) (h : Data (delta A₀) PersistentTrace.cost)
    (hs : 48*(2*(2*s)) < Fintype.card (Fin e)) (hb : b ≤ s)
    (ht : ∀ Z, boundary T (U + iota he Z) = corner he (boundary A₀ Z))
    (hc : ringChar F ≠ p) :
    (¬ BooleanPC (F := F) (PermAxiom bad) (Charged S) 1) ∧
    ¬ Sparse (F := F) (PermAxiom bad) S 1 := by
  let φ := algebraMap F (AlgebraicClosure F)
  let w := extensionPhase hc
  have ax := R.charged_axiom hk h hs ht φ w
  have lines := R.charged_band hk φ w
  have hss : s+s ≤ 2*s := by omega
  constructor
  · apply no_calculus hss ax lines
    rintro _ ⟨x, rfl⟩
    exact band_mono hb (R.bit_band φ w he U x)
  · exact no_calculus hss ax lines lines

/-- The very same offset works for squares, multipliers and used axioms. -/
theorem exclude_sos (R : Reader T (Fin.castLE he i₀) b bad)
    (hk : R.Kills he s S U) (h : Data (delta A₀) PersistentTrace.cost)
    (hs : 48*(2*(2*s)) < Fintype.card (Fin e))
    (ht : ∀ Z, boundary T (U + iota he Z) = corner he (boundary A₀ Z))
    (c : SOS (F := ℝ) (PermAxiom bad)) : ¬ c.Charges S := by
  rintro ⟨hb, hm, hu⟩
  have lines := R.charged_band hk Complex.ofRealHom (complexPhase p)
  have ax := R.charged_axiom hk h hs ht Complex.ofRealHom (complexPhase p)
  apply no_sos (π := R.restricted he U) (t := traceLocal h i₀ hs) c le_rfl
    (fun j => lines _ (hb j))
  intro j
  rw [map_mul]
  exact relations_mono (by omega) (mul_relations (lines _ (hm j)) (ax _ (c.ax j) (hu j)))

/-- The common restriction transfers all inequalities to the original
permutation equations, at the explicit numerical threshold. -/
theorem size_lower_bound (R : Reader T (Fin.castLE he i₀) b bad)
    (h : Data (delta A₀) PersistentTrace.cost) (hd : d = 8192*e)
    (hb : b ≤ e/256) (hm : Marginal (LinearMap.ker (boundary T)))
    (ht : ∀ Z, boundary T (iota he Z) = corner he (boundary A₀ Z))
    (hc : ringChar F ≠ p) : Hard F bad (p^(8*(e*e))) := by
  have hs : 48*(2*(2*(e/256))) < Fintype.card (Fin e) := by
    have := i₀.isLt
    rw [Fintype.card_fin]
    omega
  have restriction (U) (hU : boundary T U = 0) (Z : Sample (ZMod p) e) :
      boundary T (U + iota he Z) = corner he (boundary A₀ Z) := by
    rw [map_add, hU, zero_add, ht]
  have hp (S : Finset ((A × B) →₀ ℕ)) (hS : S.card < p^(8*(e*e))) :
      (¬ BooleanPC (F := F) (PermAxiom bad) (Charged S) 1) ∧
      ¬ Sparse (F := F) (PermAxiom bad) S 1 := by
    obtain ⟨U, hU, hk⟩ := R.offset he hd hm hS
    exact R.exclude_pc hk h hs hb (restriction U hU) hc
  refine ⟨fun S hP => le_of_not_gt (fun hs => (hp S hs).1 (PC.toBoolean hP)),
    fun S hP => le_of_not_gt (fun hs => (hp S hs).1 hP),
    fun S hP => le_of_not_gt (fun hs => (hp S hs).2 hP), ?_⟩
  intro c S hC
  by_contra! hS
  obtain ⟨U, hU, hk⟩ := R.offset he hd hm hS
  exact R.exclude_sos hk h hs (restriction U hU) c hC

/-- Specialization to the 8+8+2 block tuple. Neither the block matrices
nor the input pair depend on the putative proof. -/
theorem blocks_lower_bound {B₀ : Sample (ZMod p) d}
    (R : Reader (blocks he A₀ B₀) (Fin.castLE he i₀) b bad)
    (hA : Data (delta A₀) PersistentTrace.cost) (hB : Data (delta B₀) PersistentTrace.cost)
    (hd : d = 8192*e) (hb : b ≤ e/256) (hc : ringChar F ≠ p) :
    Hard F bad (p^(8*(e*e))) :=
  R.size_lower_bound hA hd hb
    (blocks_marginal he A₀ B₀ hB (by have := i₀.isLt; omega))
    (boundary_iota he A₀ B₀) hc

end Reader
end PersistentTrace.Fourier
