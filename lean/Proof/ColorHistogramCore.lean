module
public import Proof.CountingGame
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Multiset.Filter

@[expose] public section

/-!
Counting WL on finite domains. Each new point contributes one ordered
vector to the multiset. An entry can occur many times, both here and
in the histogram over all tuples.
-/
noncomputable section
namespace PersistentTrace.Game.WL
set_option autoImplicit false
open scoped Classical

variable {X Y C : Type} {m : ℕ}

/-- A bag of values indexed by a finite type. -/
def bag [Fintype X] (f : X → C) : Multiset C :=
  Finset.univ.val.map f

theorem bag_card [Fintype X] (f : X → C) :
    (bag f).card = Fintype.card X := by
  rw [bag, Multiset.card_map, ← Finset.card_def, Finset.card_univ]

/-- The multiplicity of a color is the cardinality of its fiber. -/
theorem bag_count [Fintype X] [DecidableEq C] (f : X → C) (c : C) :
    (bag f).count c = Fintype.card {x // f x = c} := by
  rw [bag, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Fintype.card_subtype]
  congr 1
  ext x
  simp [eq_comm]

/-- Match each fiber separately and assemble one bijection on the domains.
The color type itself need not be finite. -/
theorem bag_eq_iff [Fintype X] [Fintype Y] (f : X → C) (g : Y → C) :
    bag f = bag g ↔ ∃ e : X ≃ Y, ∀ x, f x = g (e x) := by
  constructor
  · intro h
    have hcard (c : C) : Fintype.card {x // f x = c} = Fintype.card {y // g y = c} := by
      rw [← bag_count f c, ← bag_count g c, h]
    let e := fun c => Fintype.equivOfCardEq (hcard c)
    exact ⟨Equiv.ofFiberEquiv e, fun x => (Equiv.ofFiberEquiv_map e x).symm⟩
  · rintro ⟨e, he⟩
    unfold bag
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => he x

/-- At round zero the color comes from a common alphabet C. Later colors
retain the previous color and a multiset of ordered replacement vectors. -/
def Color (C : Type) (m : ℕ) : ℕ → Type
  | 0 => C
  | r+1 => Color C m r × Multiset (Fin m → Color C m r)

variable [Fintype X] [Fintype Y]

def color (seed : (Fin m → X) → C) : (r : ℕ) → (Fin m → X) → Color C m r
  | 0, x => seed x
  | r+1, x =>
    (color seed r x, bag fun a : X => fun i : Fin m => color seed r (Function.update x i a))

/-- The full color distribution, with one entry per ordered tuple. -/
def histogram (seed : (Fin m → X) → C) (r : ℕ) : Multiset (Color C m r) :=
  bag (color seed r)

theorem histogram_card (seed : (Fin m → X) → C) (r : ℕ) :
    (histogram seed r).card = Fintype.card X ^ m := by
  rw [histogram, bag_card, Fintype.card_fun, Fintype.card_fin]

theorem replacement_card (seed : (Fin m → X) → C) (r : ℕ) (x : Fin m → X) :
    (color seed (r+1) x).2.card = Fintype.card X := by
  rw [color]
  exact bag_card _

variable {init : (Fin m → X) → (Fin m → Y) → Prop}
  {left : (Fin m → X) → C} {right : (Fin m → Y) → C}

/-- A single point bijection simultaneously matches every position in
the vector. The proof works even if either domain or the tuple is empty. -/
theorem round_iff (base : ∀ x y, init x y ↔ left x = right y)
    (r : ℕ) (x : Fin m → X) (y : Fin m → Y) :
    Round init r x y ↔ color left r x = color right r y := by
  induction r generalizing x y with
  | zero => exact base x y
  | succ r ih =>
    rw [Round, color, color]
    erw [Prod.mk.injEq]
    rw [bag_eq_iff, ih]
    apply and_congr_right
    intro _
    apply exists_congr
    intro e
    apply forall_congr'
    intro a
    rw [funext_iff]
    exact forall_congr' fun i => ih _ _

/-- At a fixed round, tuple pairing and equality of histograms coincide. -/
theorem histogram_iff (base : ∀ x y, init x y ↔ left x = right y) (r : ℕ) :
    histogram left r = histogram right r ↔
      ∃ e : (Fin m → X) ≃ (Fin m → Y), ∀ x, Round init r x (e x) := by
  rw [histogram, histogram, bag_eq_iff]
  exact exists_congr fun e => forall_congr' fun x => (round_iff base r x (e x)).symm

theorem indistinguishable_iff (base : ∀ x y, init x y ↔ left x = right y) :
    Indistinguishable init ↔ ∀ r, histogram left r = histogram right r :=
  forall_congr' fun r => (histogram_iff base r).symm

end PersistentTrace.Game.WL
