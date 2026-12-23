module
public import Proof.FourierLogarithmic
public import Proof.Threshold

@[expose] public section

/-!
One unbounded class-two family. Besides the WL witnesses we quantify
over every off-characteristic proof field after fixing the actual pair.
The integer lower cutoff is written in terms of the order p^E.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open Counting Encoding Family
universe u

variable {F : Type u} [Field F] {σ : Type}
variable {Ax OK Mult : MvPolynomial σ F → Prop}
variable {Repl : MvPolynomial σ F → MvPolynomial σ F → Prop}
variable {D D' : ℕ}

lemma Calculus.raise_degree {P : MvPolynomial σ F}
    (h : Calculus Ax (Degree D) Mult Repl P) (hd : D ≤ D') :
    Calculus Ax (Degree D') Mult Repl P := by
  have ho (Q) (he : Degree (F := F) (σ := σ) D Q) : Degree D' Q := Nat.le_trans he hd
  induction h with
  | ax ha ok => exact .ax ha (ho _ ok)
  | lin a b _ _ he ok i j => exact .lin a b i j he (ho _ ok)
  | replace _ he ok i => exact .replace i he (ho _ ok)
  | mul _ hq he ok i => exact .mul i hq he (ho _ ok)

lemma SOS.raise_degree {c : SOS Ax} (h : c.DegreeLE D) (hd : D ≤ D') : c.DegreeLE D' :=
  ⟨fun i => (h.1 i).trans hd, fun j => (h.2 j).trans hd⟩

def degreeCutoff (E : ℕ) := E / (cap Slots * (128*1214)) - 1

theorem degreeCutoff_le {E d : ℕ} (h : E ≤ cap Slots*d) :
    degreeCutoff E ≤ d / (128*1214) - 1 := by
  have hs : E / cap Slots ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < cap Slots from Nat.succ_pos _)
    exact (Nat.mul_div_le _ _).trans h
  unfold degreeCutoff
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.sub_le_sub_right (Nat.div_le_div_right hs) _

def DegreeLower (F : Type u) [Field F] (G H : Type) [Group G] [Group H]
    [Fintype G] [Fintype H] (E : ℕ) : Prop :=
  ∀ bad : Finset (G × H) → Prop, BadOnSubgroup bad →
    (¬ BooleanPC (F := F) (PermAxiom bad) (Degree (degreeCutoff E)) 1) ∧
    ∀ c : SOS (F := ℝ) (PermAxiom bad), ¬ c.DegreeLE (degreeCutoff E)

variable {p : ℕ} [Fact p.Prime] {e d : ℕ}

theorem class_bounds (T : Full (ZMod p) d) (j : Fin d)
    (hd : d = 8192*e) (he : 0 < e)
    (hn : IsEmpty (Table T firstSlot j 0 ≃* Table T firstSlot j 1))
    (h : ConcreteLower.{u} T j e) (hc : ringChar F ≠ p) :
    let _ := tableFintype T firstSlot j 0
    let _ := tableFintype T firstSlot j 1
    TableBounds F (Table T firstSlot j 0) (Table T firstSlot j 1) (layerScale p) ∧
    DegreeLower F (Table T firstSlot j 0) (Table T firstSlot j 1) (exponent T firstSlot) := by
  let _ := tableFintype T firstSlot j 0
  let _ := tableFintype T firstSlot j 1
  have ho (η) [Fintype (Table T firstSlot j η)] : Fintype.card (Table T firstSlot j η) = p^(exponent T firstSlot) := by
    rw [← Nat.card_eq_fintype_card, order, ZMod.card]
  have hb := layer_growth T hd he
  have hh := h F hc
  constructor
  · apply table_bounds ((ho 0).trans (ho 1).symm) _ hn layerScale_pos
      ((ho 0).le.trans hb.2) (Fact.out : p.Prime).two_le
    · exact fun bad hbad => (hh bad hbad).1
    · rw [ho]
      exact (Nat.le_self_pow (Nat.ne_of_gt he) _).trans hb.1
  · have hcap := (exponent_bounds T firstSlot (by rw [Fintype.card_fin]; omega)).2
    rw [Fintype.card_fin] at hcap
    have hdeg := degreeCutoff_le hcap
    intro bad hbad
    obtain ⟨_, hp, hs⟩ := hh bad hbad
    exact ⟨fun hP => hp (hP.raise_degree hdeg), fun c hC => hs c (SOS.raise_degree hC hdeg)⟩

/-- Arbitrarily large equal-order class-two groups realizing all the
one-prime lower bounds and the matching ordinary upper estimates. -/
theorem class_unbounded (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r ≤ E ∧ Fintype.card G = p^E ∧ ClassTwo p G ∧ ClassTwo p H ∧
      Witness p G H (cutoffFactor Slots) ∧
      ∀ (F : Type u) [Field F], ringChar F ≠ p →
        TableBounds F G H (layerScale p) ∧ DegreeLower F G H E := by
  let e := r + 413696
  let d := 8192*e
  have hs : 413696 ≤ e := by unfold e; omega
  obtain ⟨A, B, i, he, _, _, ht, hn, lower⟩ := classTwo_family.{u} p hp e d rfl hs
  let T := blocks he A B
  let j := Fin.castLE he i
  let _ := tableFintype T firstSlot j 0
  let _ := tableFintype T firstSlot j 1
  have hd : 33 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; unfold d; omega
  refine ⟨Table T firstSlot j 0, Table T firstSlot j 1,
    inferInstance, inferInstance, inferInstance, inferInstance, exponent T firstSlot, ?_, ?_,
    class_two T firstSlot j hp 0, class_two T firstSlot j hp 1,
    logarithmic T firstSlot j hp ht hd, ?_⟩
  · exact le_trans (by rw [Fintype.card_fin]; unfold d e; omega)
      (exponent_bounds T firstSlot (by omega)).1
  · rw [← Nat.card_eq_fintype_card, order, ZMod.card]
  · intro F inst hc
    exact class_bounds T j rfl (by omega) hn lower hc

end PersistentTrace.Fourier
