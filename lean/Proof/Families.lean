module
public import Proof.Persistence
public import Proof.CountCorner
public import Proof.Orbit
public import Proof.GroupCost

@[expose] public section

/-! The concrete odd-prime family, with no matrix or strategy oracle. -/
noncomputable section
namespace PersistentTrace.Family
set_option autoImplicit false
open Counting Encoding Game
open scoped Classical

abbrev Table {K n t : Type} [Field K] [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : t → Matrix n n K) (b : t) (i : n) (η : K) :=
  (Pattern.form A b (Fin 0 → K) (Matrix.single i i 1) η).Point

def Through (G H : Type) [Group G] [Group H] (m : ℕ) : Prop :=
  Indistinguishable (Marked (G := G) (H := H) (m := m)) ∧
    Indistinguishable (Atomic (G := G) (H := H) (m := m))

theorem strategy {K n t : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype t]
    [DecidableEq t] {A : t → Matrix n n K} (h : Data (delta A) cost)
    (b : t) (i : n) (hd : 33 < Fintype.card n) :
    Nonempty (GroupStrategy (Table A b i 0) (Table A b i 1)
      (Fintype.card n / (64 * Pattern.B₀ t))) := by
  let B := Pattern.B₀ t
  have hb : 0 < B := by unfold B Pattern.B₀; omega
  have hk : 48 * ((Fintype.card n / (64 * B)) * B) < Fintype.card n := by
    by_cases he : Fintype.card n / (64 * B) = 0
    · rw [he, zero_mul, mul_zero]; omega
    exact (LocalData.cutoff hb (Nat.pos_of_ne_zero he) le_rfl).2
  exact ⟨(Pattern.localData A b (Fin 0 → K) i).strategy h hd hk⟩

theorem bound8 : Pattern.B₀ (Fin 8) = 554 := by simp [Pattern.B₀]
theorem bound18 : Pattern.B₀ Slots = 1214 := by simp [Pattern.B₀]

variable (p : ℕ) [Fact p.Prime]

theorem two_ne_zero (hp : 2 < p) : NeZero (2 : ZMod p) := by
  constructor
  intro h
  have e := congrArg ZMod.val h
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, ZMod.val_natCast,
    Nat.mod_eq_of_lt hp, ZMod.val_zero] at e
  exact (by decide : (2 : ℕ) ≠ 0) e

/-- For every odd prime and every d > 33 there is a single tuple of eight
matrices giving nonisomorphic groups with agreement in both versions of
counting WL up to the stated dimension. -/
theorem eight_wl (hp : 2 < p) (d : ℕ) (hd : 33 < d) :
    ∃ (A : Sample (ZMod p) d) (i : Fin d),
      IsEmpty (Table A 0 i 0 ≃* Table A 0 i 1) ∧
      ∀ m : ℕ, m + 1 ≤ d / (64 * 554) → Through (Table A 0 i 0) (Table A 0 i 1) m := by
  let _ := two_ne_zero p hp
  obtain ⟨A, h⟩ := eight_data (ZMod p) d (by omega)
  let i : Fin d := ⟨0, by omega⟩
  refine ⟨A, i, Pattern.noIso A 0 (Fin 0 → ZMod p)
    (Form.naturalScalars_zmod p) h i, ?_⟩
  intro m hm
  obtain ⟨R⟩ := strategy h 0 i (by simpa using hd)
  exact R.groupWL (by simpa only [Fintype.card_fin, bound8] using hm)

end PersistentTrace.Family
