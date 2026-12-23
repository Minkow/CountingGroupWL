module
public import PersistentTrace

@[expose] public section

/-! Counting refinement by simultaneous replacement.

Equality of multisets is expressed by a bijection of their finite index
sets. In `Round`, the bijection is chosen *before* the position. -/
noncomputable section
namespace PersistentTrace.Game
set_option autoImplicit false
open scoped Classical
variable {X Y : Type} {k m : ℕ}

abbrev Position (X Y : Type) := Finset (X × Y)

/-- A hereditary family of partial matchings with an extension by a single
bijection. The position need not be supplied in a particular order. -/
structure Strategy (X Y : Type) (k : ℕ) where
  good : Position X Y → Prop
  start : good ∅
  shrink : ∀ {R S}, R ⊆ S → good S → good R
  extend : ∀ S, S.card < k → good S → ∃ e : X ≃ Y, ∀ a, good (insert (a, e a) S)

def marks (x : Fin m → X) (y : Fin m → Y) : Position X Y :=
  Finset.univ.image (fun j => (x j, y j))

@[simp] theorem marked (x : Fin m → X) (y : Fin m → Y) (j : Fin m) :
    (x j, y j) ∈ marks x y := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem marks_card (x : Fin m → X) (y : Fin m → Y) : (marks x y).card ≤ m := by
  simpa [marks] using (Finset.card_image_le (f := fun j => (x j, y j)) (s := Finset.univ))

theorem marks_cons (a : X) (b : Y) (x : Fin m → X) (y : Fin m → Y) :
    marks (Fin.cons (α := fun _ => X) a x) (Fin.cons (α := fun _ => Y) b y) ⊆
    insert (a,b) (marks x y) := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  cases j using Fin.cases with
  | zero => simp
  | succ i => simp

theorem marks_update (x : Fin m → X) (y : Fin m → Y) (i : Fin m) (a : X) (b : Y)
    (I : Finset (Fin m)) (hi : ∀ j, j ≠ i → j ∈ I) :
    marks (Function.update x i a) (Function.update y i b) ⊆
      insert (a,b) (I.image fun j => (x j, y j)) := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  by_cases h : j = i
  · simp [h]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hi j h, rfl⟩)

namespace Strategy
variable (R : Strategy X Y k)

/-- Pair all tuples, keeping a given position. The tail bijections may
depend on the first coordinate. -/
theorem tuple_extension (m : ℕ) (S : Position X Y) (hs : S.card + m ≤ k) (hg : R.good S) :
    ∃ e : (Fin m → X) ≃ (Fin m → Y), ∀ x, R.good (S ∪ marks x (e x)) := by
  induction m generalizing S with
  | zero =>
    let e : (Fin 0 → X) ≃ (Fin 0 → Y) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext (fun i => i.elim0)
        right_inv := fun f => funext (fun i => i.elim0) }
    refine ⟨e, fun x => ?_⟩
    have h0 : marks x (e x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (marks_card x _))
    simpa only [h0, Finset.union_empty] using hg
  | succ m ih =>
    obtain ⟨f, hf⟩ := R.extend S (by omega) hg
    have tail (a : X) := ih (insert (a, f a) S) (by
      have := Finset.card_insert_le (a,f a) S; omega) (hf a)
    choose g hg' using tail
    let l := Fin.consEquiv (n := m) (fun _ => X)
    let r := Fin.consEquiv (n := m) (fun _ => Y)
    refine ⟨l.symm.trans ((f.prodShear g).trans r), ?_⟩
    intro x
    obtain ⟨⟨a, z⟩, rfl⟩ := l.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    apply R.shrink _ (hg' a z)
    apply Finset.union_subset
    · exact (Finset.subset_insert _ _).trans Finset.subset_union_left
    · apply (marks_cons a (f a) z (g a z)).trans
      exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        Finset.subset_union_right

theorem tuples (hm : m ≤ k) :
    ∃ e : (Fin m → X) ≃ (Fin m → Y), ∀ x, R.good (marks x (e x)) := by
  simpa using R.tuple_extension m ∅ (by simpa using hm) R.start

/-- For a counting quantifier one may discard its old variable first. -/
theorem rebind (hm : m ≤ k) {x : Fin m → X} {y : Fin m → Y} (h : R.good (marks x y))
    (i : Fin m) : ∃ f : X ≃ Y, ∀ a, R.good
      (marks (Function.update x i a) (Function.update y i (f a))) := by
  let I := Finset.univ.erase i
  let S := I.image fun j => (x j, y j)
  have hs : S.card < k := by
    have hi : I.card = m - 1 := by simp [I]
    have hm' := i.isLt
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  have ht : S ⊆ marks x y := Finset.image_mono _ (Finset.erase_subset _ _)
  obtain ⟨f, hf⟩ := R.extend S hs (R.shrink ht h)
  exact ⟨f, fun a => R.shrink (marks_update x y i a _ I (by simp [I])) (hf a)⟩

end Strategy

/-- Tailored to both group and graph WL. Only the initial equivalence varies. -/
def Round (init : (Fin m → X) → (Fin m → Y) → Prop) :
    ℕ → (Fin m → X) → (Fin m → Y) → Prop
  | 0, x, y => init x y
  | r+1, x, y => Round init r x y ∧ ∃ f : X ≃ Y, ∀ a i,
      Round init r (Function.update x i a) (Function.update y i (f a))

def Indistinguishable (init : (Fin m → X) → (Fin m → Y) → Prop) : Prop :=
  ∀ r, ∃ e : (Fin m → X) ≃ (Fin m → Y), ∀ x, Round init r x (e x)

theorem Strategy.refinement (R : Strategy X Y k) (hm : m + 1 ≤ k)
    (init : (Fin m → X) → (Fin m → Y) → Prop)
    (base : ∀ x y, R.good (marks x y) → init x y) :
    ∃ e : (Fin m → X) ≃ (Fin m → Y), ∀ r x, Round init r x (e x) := by
  have step (r : ℕ) (x : Fin m → X) (y : Fin m → Y) (h : R.good (marks x y)) :
      Round init r x y := by
    induction r generalizing x y with
    | zero => exact base _ _ h
    | succ r ih =>
      obtain ⟨f, hf⟩ := R.extend (marks x y) (lt_of_le_of_lt (marks_card x y) hm) h
      refine ⟨ih _ _ h, f, fun a i => ih _ _ ?_⟩
      exact R.shrink (marks_update x y i a _ Finset.univ (by simp)) (hf a)
  obtain ⟨e, he⟩ := R.tuples (show m ≤ k by omega)
  exact ⟨e, fun r x => step r x (e x) (he x)⟩

theorem Strategy.wl (R : Strategy X Y k) (hm : m + 1 ≤ k)
    (init : (Fin m → X) → (Fin m → Y) → Prop)
    (base : ∀ x y, R.good (marks x y) → init x y) :
    Indistinguishable init := by
  obtain ⟨e, he⟩ := R.refinement hm init base
  exact fun r => ⟨e, he r⟩

end PersistentTrace.Game
