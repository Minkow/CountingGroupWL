module
public import Proof.FourierDegree
public import Proof.FourierGraph
public import Proof.GroupSpec
public import Proof.Order

@[expose] public section

/-!
The input groups in the lower bounds. All matrices, point bijections,
specifications, and local subgroup witnesses are instantiated. No
statement assumes a strategy or a Fourier invariant as a hypothesis.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 256
noncomputable section
namespace PersistentTrace.Fourier
open Matrix Counting Encoding Family
open scoped Classical
universe u
variable {p : ℕ} [Fact p.Prime] {e d : ℕ}
variable {F : Type u} [Field F]

/-- The distinguished slot is the first of the eight corner matrices.
Indices within a matrix are zero-based. -/
abbrev firstSlot : Slots := Sum.inl 0

theorem observation_bound : Pattern.Bobs Slots = 404 := by
  simp [Pattern.Bobs]

variable (T : Full (ZMod p) d) (j : Fin d)
variable {bad : Finset (Table T firstSlot j 0 × Table T firstSlot j 1) → Prop}

def classTwoReader (hb : BadOnSubgroup bad) : Reader T j (Pattern.Bobs Slots) bad :=
  groupReader hb (Pattern.sizePerm (Fin 0 → ZMod p) T firstSlot (single j j 1))
    (Pattern.spec (Fin 0 → ZMod p) T firstSlot (single j j 1))
    (Pattern.size_holds (Fin 0 → ZMod p) T firstSlot (single j j 1))
    (Pattern.size_cost (Fin 0 → ZMod p) T firstSlot (single j j 1))
    (Pattern.size_local (Fin 0 → ZMod p) T firstSlot (single j j 1))

/-- The degree lower bound on the very same concrete table pair. -/
theorem classTwo_degree {t : Type} [Fintype t] [DecidableEq t]
    (A : t → Mat (ZMod p) d) (b : t) (i : Fin d)
    [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]
    {bad : Finset (Table A b i 0 × Table A b i 1) → Prop}
    (ha : Data (delta A) cost) (hd : 128 * Pattern.B₀ t ≤ d)
    (hb : BadOnSubgroup bad) (hc : ringChar F ≠ p) :
    let D := d / (128 * Pattern.B₀ t) - 1
    (¬ BooleanPC (F := F) (PermAxiom bad) (Degree D) 1) ∧
    (∀ c : SOS (F := ℝ) (PermAxiom bad), ¬ c.DegreeLE D) := by
  have hd' : 128 * Pattern.B₀ t ≤ Fintype.card (Fin d) := by simpa using hd
  have h := degree_lower_bound (Pattern.localData A b (Fin 0 → ZMod p) i) ha hb
    (by unfold Pattern.B₀; omega) hd' hc
  simpa only [Fintype.card_fin] using h

variable {A₀ : Sample (ZMod p) e} {B₀ : Sample (ZMod p) d} {he : e ≤ d} {i : Fin e}
local notation "T₀" => blocks he A₀ B₀
local notation "j₀" => Fin.castLE he i

theorem classTwo_size [Fintype (Table T₀ firstSlot j₀ 0)] [Fintype (Table T₀ firstSlot j₀ 1)]
    {bad : Finset (Table T₀ firstSlot j₀ 0 × Table T₀ firstSlot j₀ 1) → Prop}
    (ha : Data (delta A₀) cost) (hb : Data (delta B₀) cost)
    (hd : d = 8192*e) (hsize : 413696 ≤ e) (hbad : BadOnSubgroup bad) (hc : ringChar F ≠ p) :
    Hard F bad (p^(8*(e*e))) :=
  (classTwoReader T₀ j₀ hbad).blocks_lower_bound ha hb hd (by rw [observation_bound]; omega) hc


/-- The size and degree clauses use the same two uncolored groups and
quantify over every off-characteristic field after the matrices are fixed. -/
def ConcreteLower (e : ℕ) : Prop :=
  let _ := tableFintype T firstSlot j 0
  let _ := tableFintype T firstSlot j 1
  let D := d / (128 * 1214) - 1
  ∀ (F : Type u) [Field F], ringChar F ≠ p →
    ∀ bad : Finset (Table T firstSlot j 0 × Table T firstSlot j 1) → Prop,
      BadOnSubgroup bad →
      Hard F bad (p^(8*(e*e))) ∧
      (¬ BooleanPC (F := F) (PermAxiom bad) (Degree D) 1) ∧
      (∀ c : SOS (F := ℝ) (PermAxiom bad), ¬ c.DegreeLE D)

/-- Explicit all-parameter version of the class-two monomial lower bound.
Taking bad to be TableBad or MarkedBad gives both systems of table axioms. -/
theorem classTwo_family (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (e d : ℕ) (hd : d = 8192*e) (hsize : 413696 ≤ e) :
    ∃ (A : Sample (ZMod p) e) (B : Sample (ZMod p) d) (i : Fin e) (he : e ≤ d),
      let T := blocks he A B
      let j := Fin.castLE he i
      Data (delta A) cost ∧ Data (delta B) cost ∧ Data (delta T) cost ∧
      IsEmpty (Table T firstSlot j 0 ≃* Table T firstSlot j 1) ∧
      ConcreteLower.{u} T j e := by
  let _ := two_ne_zero p hp
  obtain ⟨A, ha⟩ := comparison_data (ZMod p) e (by omega)
  obtain ⟨B, hb⟩ := comparison_data (ZMod p) d (by omega)
  let i : Fin e := ⟨0, by omega⟩
  have he : e ≤ d := by omega
  let T := blocks he A B
  let j := Fin.castLE he i
  have ht := blocks_data he A B hb
  refine ⟨A, B, i, he, ha, hb, ht, Pattern.noIso T firstSlot (Fin 0 → ZMod p)
    (Form.naturalScalars_zmod p) ht j, ?_⟩
  let _ := tableFintype T firstSlot j 0
  let _ := tableFintype T firstSlot j 1
  intro F inst hc bad hbad
  refine ⟨classTwo_size (he := he) (i := i) ha hb hd hsize hbad hc, ?_⟩
  have hd' : 128 * Pattern.B₀ Slots ≤ d := by rw [bound18]; omega
  simpa only [bound18] using classTwo_degree T firstSlot j ht hd' hbad hc

end PersistentTrace.Fourier
