module
public import Proof.LatinWL
public import Proof.FourierGenerators

@[expose] public section

/-! Explicit logarithmic bounds for the two counting games. All logarithms
in the lower bounds below are natural-number logarithms to base p. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open scoped Classical
open Counting Encoding Game
namespace Game
variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

theorem distinguished_by_generators (hc : Fintype.card G = Fintype.card H)
    (hne : IsEmpty (G ≃* H)) :
    ∃ m ≤ Nat.clog 2 (Fintype.card G),
      ¬ Indistinguishable (Marked (G := G) (H := H) (m := m)) := by
  obtain ⟨S, hs, hg⟩ := Fourier.small_generators G
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let x := fun i => (e i).val
  have hx : Set.range x = (S : Set G) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have top : generated x = ⊤ := by rwa [generated, hx]
  let l : generated x ≃* G := (MulEquiv.subgroupCongr top).trans Subgroup.topEquiv
  refine ⟨S.card, hs, fun h => ?_⟩
  obtain ⟨f, hf⟩ := h 0
  obtain ⟨g, _⟩ := (show Marked x (f x) from hf x)
  have hy : generated (f x) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [← Nat.card_congr g.toEquiv, Nat.card_congr l.toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hc]
  exact hne.false (l.symm.trans (g.trans
    ((MulEquiv.subgroupCongr hy).trans Subgroup.topEquiv)))

end Game

namespace Family
variable {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [Fintype t]
    [DecidableEq n] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)

theorem log_order (η : ZMod p) :
    Nat.log p (Nat.card (Table A b i η)) = exponent A b := by
  rw [order, ZMod.card, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem log_cell (η : ZMod p) :
    Nat.log p (Nat.card (Latin.Cell (Table A b i η))) = 2 * exponent A b := by
  rw [Latin.Cell, Nat.card_prod, order, ZMod.card, ← pow_add,
    Nat.log_pow (Fact.out : p.Prime).one_lt, two_mul]

def cutoffFactor (t : Type) [Fintype t] := 64 * Pattern.B₀ t * cap t

omit [DecidableEq n] in
include i in
theorem log_bound {m : ℕ} (hm : m * cutoffFactor t ≤ exponent A b) :
    m ≤ Fintype.card n / (64 * Pattern.B₀ t) := by
  have hd := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨i⟩)
  have hh := hm.trans (exponent_bounds A b hd).2
  have hc : 0 < cap t := Nat.succ_pos _
  apply (Nat.le_div_iff_mul_le (by unfold Pattern.B₀; omega)).mpr
  rw [cutoffFactor, ← Nat.mul_assoc, Nat.mul_comm (cap t)] at hh
  exact Nat.le_of_mul_le_mul_right hh hc

/-- A uniform lower bound in the order of the actual input group. -/
theorem group_log (h : Data (delta A) cost) {m : ℕ}
    (hm : (m + 1) * cutoffFactor t ≤ Nat.log p (Nat.card (Table A b i 0))) :
    Through (Table A b i 0) (Table A b i 1) m := by
  rw [log_order] at hm
  exact (Pattern.localData A b (Fin 0 → ZMod p) i).group_wl h
    (by unfold Pattern.B₀; omega) (log_bound A b i hm)

/-- The two applications of the group game and the squaring of the
number of vertices each cost a factor of two. -/
theorem cell_log (h : Data (delta A) cost) {m : ℕ}
    (hm : 4 * (m + 1) * cutoffFactor t ≤
      Nat.log p (Nat.card (Latin.Cell (Table A b i 0)))) :
    Indistinguishable (GraphAtomic (m := m) (Latin.graph (Table A b i 0))
      (Latin.graph (Table A b i 1))) := by
  rw [log_cell] at hm
  have e : 2 * (m+1) * cutoffFactor t ≤ exponent A b := by
    rw [Nat.mul_assoc] at hm ⊢
    omega
  have hk := log_bound A b i e
  have hd := (LocalData.cutoff (by unfold Pattern.B₀; omega)
    (show 0 < 2 * (m+1) by omega) hk).1
  obtain ⟨R⟩ := strategy h b i hd
  exact Latin.transfer R hk

/-- The same pair witnesses all dimensions, including the upper
bound at the generating tuple, and both graphs are strongly regular. -/
def Witness (p : ℕ) (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (C : ℕ) : Prop :=
  let N := Fintype.card G
  Fintype.card H = N ∧ IsEmpty (G ≃* H) ∧
  (∀ m : ℕ, (m+1)*C ≤ Nat.log p N → Through G H m) ∧
  (∃ m ≤ Nat.clog 2 N, ¬ Indistinguishable (Marked (G := G) (H := H) (m := m))) ∧
  IsEmpty (Latin.graph G ≃g Latin.graph H) ∧
  (Latin.graph G).IsSRGWith (N^2) (3 * (N-1)) N 6 ∧
  (Latin.graph H).IsSRGWith (N^2) (3 * (N-1)) N 6 ∧
  (∀ m : ℕ, 4 * (m+1)*C ≤ Nat.log p (N^2) →
    Indistinguishable (GraphAtomic (m := m) (Latin.graph G) (Latin.graph H)))

theorem logarithmic (hp : 2 < p) (h : Data (delta A) cost) (hd : 33 < Fintype.card n) :
    let _ := tableFintype A b i 0
    let _ := tableFintype A b i 1
    Witness p (Table A b i 0) (Table A b i 1) (cutoffFactor t) := by
  let _ := tableFintype A b i 0
  let _ := tableFintype A b i 1
  let _ := two_ne_zero p hp
  have he : Fintype.card (Table A b i 0) = Fintype.card (Table A b i 1) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, order, order]
  have hN : 4 < Fintype.card (Table A b i 0) := by
    rw [← Nat.card_eq_fintype_card, order, ZMod.card]
    have hh := (exponent_bounds A b (by omega)).1
    have h' : exponent A b < 2 ^ exponent A b := Nat.lt_two_pow_self
    exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_left hp.le (exponent A b))
  have ne := Pattern.noIso A b (Fin 0 → ZMod p) (Form.naturalScalars_zmod p) h i
  refine ⟨he.symm, ne, ?_, distinguished_by_generators he ne, Latin.noniso ne he hN,
    Latin.strongly_regular, ?_, ?_⟩
  · intro m hm
    exact group_log A b i h (by rwa [Nat.card_eq_fintype_card])
  · rw [he]; exact Latin.strongly_regular
  · intro m hm
    apply cell_log A b i h
    simpa only [Latin.Cell, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod, sq] using hm


open scoped commutatorElement

/-- Both derived = center and noncommutativity are included, so the
nilpotence class is exactly two. The order is specified separately. -/
def ClassTwo (p : ℕ) (G : Type) [Group G] : Prop :=
  (∀ a : G, a^p = 1) ∧
  ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = Subgroup.center G ∧
  ∃ a b : G, ⁅a,b⁆ ≠ 1

theorem class_two (hp : 2 < p) (η : ZMod p) : ClassTwo p (Table A b i η) := by
  let _ := two_ne_zero p hp
  let _ : Nonempty n := ⟨i⟩
  let E : Matrix n n (ZMod p) := Matrix.single i i 1
  let l := Pattern.label A b E η
  let Y := Fin 0 → ZMod p
  let F := Pattern.frame A b
  refine ⟨fun a => Form.pow_char a, F.derived_eq Y l, ?_⟩
  let j : Pattern.Name b := .inl 0
  obtain ⟨x,y,e⟩ := F.axis_comm Y l j 1
  refine ⟨x,y, ?_⟩
  rw [e]
  intro he
  have h1 : (Frame.axis (K := ZMod p) (D := Pattern.Vec (ZMod p) n) Y j 1) = 0 :=
    congrArg Form.Point.c he
  exact one_ne_zero ((Frame.axis_eq_zero Y j 1).mp h1)

/-- Arbitrarily large witnesses. They are finite, have order p^E for the
same E ≥ r, use the same fixed cutoff factor, and the Latin graphs have
exactly the four claimed parameters. -/
theorem unbounded (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r ≤ E ∧ Fintype.card G = p^E ∧ ClassTwo p G ∧ ClassTwo p H ∧
        Witness p G H (cutoffFactor (Fin 8)) := by
  let d := r + 34
  obtain ⟨A, h⟩ := eight_data (ZMod p) d (by unfold d; omega)
  let i : Fin d := ⟨0, by unfold d; omega⟩
  let _ := tableFintype A 0 i 0
  let _ := tableFintype A 0 i 1
  have hd : 33 < Fintype.card (Fin d) := by simp [d]
  refine ⟨Table A 0 i 0, Table A 0 i 1, inferInstance, inferInstance, inferInstance,
    inferInstance, exponent A 0, ?_, ?_, class_two A 0 i hp 0, class_two A 0 i hp 1,
    logarithmic A 0 i hp h hd⟩
  · apply le_trans _ (exponent_bounds A 0 (by omega)).1
    simp [d]
  · rw [← Nat.card_eq_fintype_card, order, ZMod.card]

end Family
end PersistentTrace
