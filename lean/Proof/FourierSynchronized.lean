module
public import Proof.FourierLayers

@[expose] public section

/-!
All-characteristic lower bounds. After fixing both groups and both
blocks, select one of the two already constructed readers according to
the characteristic. The same choice also proves the graph bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open Counting Family Encoding Synch
universe u

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

/-- Hardness on tables with any sound marked exclusions, and on their
ordinary uncolored port graphs. -/
structure BothHard (F : Type u) [Field F] (G H : Type) [Group G] [Group H]
    [Fintype G] [Fintype H] (L : ℕ) : Prop where
  table : ∀ bad : Finset (G × H) → Prop, BadOnSubgroup bad → Hard F bad L
  graph : Hard F (GraphBad (Port.graph G) (Port.graph H)) L

variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] {d e : ℕ}

lemma from_reader {A : Sample (ZMod p) e} {B : Sample (ZMod p) d}
    {he : e ≤ d} {i : Fin e}
    (R : ∀ {bad : Finset (G × H) → Prop}, BadOnSubgroup bad →
      Reader (blocks he A B) (Fin.castLE he i) (2*Pattern.Bobs Slots) bad)
    (ha : Data (delta A) cost) (hb : Data (delta B) cost)
    (hd : d = 8192*e) (hs : 413696 ≤ e) (hp : 7 ≤ p) (hc : ringChar F ≠ p) :
    BothHard F G H (7^(8*(e*e))) := by
  have h1 : 2*Pattern.Bobs Slots ≤ e/256 := by rw [observation_bound]; omega
  have h2 : 2*(2*Pattern.Bobs Slots) ≤ e/256 := by rw [observation_bound]; omega
  have hw : 7^(8*(e*e)) ≤ p^(8*(e*e)) := Nat.pow_le_pow_left hp _
  exact ⟨fun _ h => ((R h).blocks_lower_bound ha hb hd h1 hc).weaken hw,
    ((R table_sound).port_lower_bound ha hb hd h2 hc).weaken hw⟩

variable {A₇ : Sample (ZMod 7) e} {B₇ : Sample (ZMod 7) d}
    {A₁₃ : Sample (ZMod 13) e} {B₁₃ : Sample (ZMod 13) d}
    (he : e ≤ d) (i : Fin e)
local notation "T₇" => blocks he A₇ B₇
local notation "T₁₃" => blocks he A₁₃ B₁₃
local notation "j" => Fin.castLE he i

theorem synchronized [Fintype (sourceTable T₇ T₁₃ j)] [Fintype (targetTable T₇ T₁₃ j)]
    (ha : Data (delta A₇) cost) (hb : Data (delta B₇) cost)
    (ha' : Data (delta A₁₃) cost) (hb' : Data (delta B₁₃) cost)
    (hd : d = 8192*e) (hs : 413696 ≤ e) :
    ∀ (F : Type u) [Field F],
      BothHard F (sourceTable T₇ T₁₃ j) (targetTable T₇ T₁₃ j) (7^(8*(e*e))) := by
  intro F inst
  by_cases hc : ringChar F = 7
  · have hn : ringChar F ≠ 13 := by omega
    exact from_reader (he := he) (i := i) (secondReader T₇ T₁₃ j) ha' hb' hd hs (by decide) hn
  · exact from_reader (he := he) (i := i) (firstReader T₇ T₁₃ j) ha hb hd hs le_rfl hc

end PersistentTrace.Fourier
