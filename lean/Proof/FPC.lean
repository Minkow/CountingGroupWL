module
public import Proof.Marked
public import Mathlib.Data.Set.Card

@[expose] public section

/-! Fixed-point logic with counting on a ternary multiplication relation.

We give direct fixed-point semantics, without assuming a finite-variable
translation theorem. Object and number variables have separate registers.
A numerical predicate can inspect all numerical registers and the exact
cardinality of a mixed tuple query. The numerical interface permits even
noncomputable predicates independent of the group. Thus the invariance
result also applies when they are restricted to ordinary arithmetic.
Relation parameters are explicit, and an inflationary binder freezes all
outer registers other than the designated argument registers. -/
noncomputable section
namespace PersistentTrace.Logic
set_option autoImplicit false
open scoped Classical
open Game

section Iteration
variable {X : Type} (f : Set X → Set X)

/-- A possibly nonmonotone body is iterated inflationarily. -/
def stage : ℕ → Set X
  | 0 => ∅
  | r+1 => stage r ∪ f (stage r)

theorem stage_step (r : ℕ) : stage f r ⊆ stage f (r+1) :=
  Set.subset_union_left

theorem stage_stays {r : ℕ} (h : stage f (r+1) = stage f r) (n : ℕ) :
    stage f (r+n) = stage f r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, stage, ih]; exact h

theorem stage_increases [Finite X] (r : ℕ) (h : stage f (r+1) ≠ stage f r) :
    r+1 ≤ (stage f (r+1)).ncard := by
  have ht : stage f r ⊂ stage f (r+1) :=
    Set.ssubset_iff_subset_ne.mpr ⟨stage_step f r, Ne.symm h⟩
  have hl := Set.ncard_lt_ncard ht
  induction r with
  | zero => omega
  | succ r ih =>
    have hn : stage f (r+1) ≠ stage f r := by
      intro e
      exact h ((stage_stays f e 2).trans e.symm)
    have a := ih hn (Set.ssubset_iff_subset_ne.mpr ⟨stage_step f r, Ne.symm hn⟩)
    have b := a (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨stage_step f r, Ne.symm hn⟩))
    omega

theorem stable [Finite X] : stage f (Nat.card X + 1) = stage f (Nat.card X) := by
  by_contra h
  exact Nat.not_succ_le_self _ ((stage_increases f _ h).trans (Set.ncard_le_card _))

end Iteration

abbrev Numbers (n N : ℕ) := Fin n → Fin (N+1)
abbrev State (m n N : ℕ) (G : Type) := (Fin m → G) × Numbers n N
abbrev Relations (m n N : ℕ) (G : Type) := ℕ → Set (State m n N G)
abbrev Numeric (n : ℕ) := ∀ N : ℕ, Numbers n N → Prop
abbrev CountTest (n : ℕ) := ∀ N : ℕ, Numbers n N → ℕ → Prop
abbrev Arguments (n : ℕ) := ∀ N : ℕ, Numbers n N → Numbers n N

variable {m n N k : ℕ} {G H : Type}

def merge (I : Finset (Fin m)) (J : Finset (Fin n)) (x z : State m n N G) :
    State m n N G :=
  (fun i => if i ∈ I then z.1 i else x.1 i, fun j => if j ∈ J then z.2 j else x.2 j)

/-- A candidate agrees with the input outside the quantified registers.
It is counted once per tuple of selected values. -/
def matchesOutside (I : Finset (Fin m)) (J : Finset (Fin n)) (x z : State m n N G) : Prop :=
  (∀ i, i ∉ I → z.1 i = x.1 i) ∧ (∀ j, j ∉ J → z.2 j = x.2 j)

inductive Formula (m n : ℕ) where
  | eq (i j : Fin m)
  | mul (i j l : Fin m)
  | num (test : Numeric n)
  | lookup (r : ℕ) (obj : Fin m → Fin m) (args : Arguments n)
  | neg (φ : Formula m n)
  | conj (φ ψ : Formula m n)
  | count (I : Finset (Fin m)) (J : Finset (Fin n)) (test : CountTest n)
      (φ : Formula m n)
  | ifp (r : ℕ) (I : Finset (Fin m)) (J : Finset (Fin n))
      (body use : Formula m n)

namespace Formula

/-- A conservative object variable budget. When new tuples are counted or
fixed points are bound, we retain a copy of the entire parameter tuple. -/
def budget : Formula m n → ℕ
  | .neg φ => φ.budget
  | .conj φ ψ => max φ.budget ψ.budget
  | .count _ _ _ φ => m + φ.budget
  | .ifp _ _ _ φ ψ => m + max φ.budget ψ.budget
  | _ => m

theorem enough (φ : Formula m n) : m ≤ φ.budget := by
  induction φ <;> simp only [budget] <;> omega

variable [Group G]

def holds (N : ℕ) (G : Type) [Group G] :
    Formula m n → Relations m n N G → State m n N G → Prop
  | .eq i j, _, x => x.1 i = x.1 j
  | .mul i j l, _, x => x.1 i * x.1 j = x.1 l
  | .num test, _, x => test N x.2
  | .lookup r obj args, ρ, x => (x.1 ∘ obj, args N x.2) ∈ ρ r
  | .neg φ, ρ, x => ¬ holds N G φ ρ x
  | .conj φ ψ, ρ, x => holds N G φ ρ x ∧ holds N G ψ ρ x
  | .count I J test φ, ρ, x => test N x.2 (Nat.card
      {z : State m n N G // matchesOutside I J x z ∧ holds N G φ ρ z})
  | .ifp r I J body use, ρ, x =>
      let f : Set (State m n N G) → Set (State m n N G) :=
        fun R => {z | holds N G body (Function.update ρ r R) (merge I J x z)}
      holds N G use (Function.update ρ r (stage f (Nat.card (State m n N G)))) x

variable [Group H] (R : GroupStrategy G H k)

/-- Agreement relative to all parameters already stored in S. -/
def Related (S : Position G H) (x : State m n N G) (y : State m n N H) : Prop :=
  x.2 = y.2 ∧ R.good (S ∪ marks x.1 y.1)

def Agree (S : Position G H) (P : Set (State m n N G)) (Q : Set (State m n N H)) : Prop :=
  ∀ x y, Related R S x y → (x ∈ P ↔ y ∈ Q)

def Compatible (S : Position G H) (ρ : Relations m n N G) (σ : Relations m n N H) : Prop :=
  ∀ r, Agree R S (ρ r) (σ r)

variable {R} {S T : Position G H} {x : State m n N G} {y : State m n N H}
    {ρ : Relations m n N G} {σ : Relations m n N H}

theorem Compatible.keep (h : Compatible R S ρ σ) (hS : S ⊆ T) : Compatible R T ρ σ :=
  fun r a b hab => h r a b ⟨hab.1, R.shrink (Finset.union_subset_union hS (Finset.Subset.refl _)) hab.2⟩

theorem Compatible.update (h : Compatible R S ρ σ) (r : ℕ)
    {P : Set (State m n N G)} {Q : Set (State m n N H)} (a : Agree R S P Q) :
    Compatible R S (Function.update ρ r P) (Function.update σ r Q) := by
  intro s
  by_cases hs : s = r
  · subst s; simpa using a
  · rw [Function.update_of_ne hs, Function.update_of_ne hs]
    exact h s

theorem Related.frozen (h : Related R S x y) :
    Related R (S ∪ marks x.1 y.1) x y := ⟨h.1, by simpa using h.2⟩

theorem Related.atom (h : Related R S x y) (hm : m ≤ k) : Atomic x.1 y.1 :=
  (R.realize _ ((marks_card _ _).trans hm) (R.shrink Finset.subset_union_right h.2)).marked.atomic

theorem Related.merge (h : Related R S x y) {a : State m n N G} {b : State m n N H}
    (ha : Related R (S ∪ marks x.1 y.1) a b) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Related R (S ∪ marks x.1 y.1) (merge I J x a) (merge I J y b) := by
  refine ⟨by simp only [Logic.merge, h.1, ha.1], R.shrink ?_ ha.2⟩
  apply Finset.union_subset Finset.subset_union_left
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  by_cases hi : i ∈ I
  · simpa only [Logic.merge, hi, ↓reduceIte] using
      (Finset.mem_union_right (S ∪ marks x.1 y.1) (marked a.1 b.1 i))
  · simpa only [Logic.merge, hi, ↓reduceIte] using
      (Finset.mem_union_left (marks a.1 b.1) (Finset.mem_union_right S (marked x.1 y.1 i)))

theorem Related.lookup (h : Related R S x y) (obj : Fin m → Fin m) (u : Arguments n) :
    Related R S (x.1 ∘ obj, u N x.2) (y.1 ∘ obj, u N y.2) := by
  refine ⟨congrArg (u N) h.1, R.shrink ?_ h.2⟩
  apply Finset.union_subset Finset.subset_union_left
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_union_right _ (marked x.1 y.1 (obj i))

theorem Related.outside (h : Related R S x y) {a : State m n N G} {b : State m n N H}
    (ha : Related R (S ∪ marks x.1 y.1) a b) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hk : (S ∪ marks x.1 y.1).card + m ≤ k) :
    matchesOutside I J x a ↔ matchesOutside I J y b := by
  have hc := Finset.card_union_le (S ∪ marks x.1 y.1) (marks a.1 b.1)
  obtain ⟨f, _, hf, _⟩ := R.realize _
    (hc.trans ((Nat.add_le_add_left (marks_card _ _) _).trans hk)) ha.2
  unfold matchesOutside
  rw [h.1, ha.1]
  refine and_congr (forall_congr' (fun i => imp_congr_right (fun _ => ?_))) Iff.rfl
  have h₁ : f (x.1 i) = y.1 i :=
    (hf _ (Finset.mem_union_left _ (Finset.mem_union_right _ (marked x.1 y.1 i)))).2
  have h₂ : f (a.1 i) = b.1 i := (hf _ (Finset.mem_union_right _ (marked a.1 b.1 i))).2
  rw [← f.injective.eq_iff, h₁, h₂]

theorem iteration {f : Set (State m n N G) → Set (State m n N G)}
    {g : Set (State m n N H) → Set (State m n N H)}
    (h : ∀ P Q, Agree R S P Q → Agree R S (f P) (g Q)) (r : ℕ) :
    Agree R S (stage f r) (stage g r) := by
  induction r with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ r ih =>
    intro a b ha
    exact or_congr (ih a b ha) (h _ _ ih a b ha)

theorem preserve (φ : Formula m n) (card : Nat.card G = Nat.card H)
    (size : S.card + φ.budget ≤ k) (he : Compatible R S ρ σ) (h : Related R S x y) :
    holds N G φ ρ x ↔ holds N H φ σ y := by
  induction φ generalizing x y ρ σ S with
  | eq i j => exact (h.atom (by simp only [budget] at size; omega)).1 i j
  | mul i j l => exact (h.atom (by simp only [budget] at size; omega)).2 i j l
  | num test => exact iff_of_eq (congrArg (test N) h.1)
  | lookup r obj u => exact he r _ _ (h.lookup obj u)
  | neg _ ih => exact not_congr (ih size he h)
  | conj φ ψ i j =>
    simp only [budget] at size
    exact and_congr (i (by omega) he h) (j (by omega) he h)
  | count I J test φ ih =>
    simp only [budget] at size
    let T := S ∪ marks x.1 y.1
    have t : T.card ≤ S.card + m := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (marks_card _ _) _)
    have hq := φ.enough
    have tk : T.card + m ≤ k := by omega
    obtain ⟨e, a⟩ := R.tuple_extension m T tk h.2
    let d : State m n N G ≃ State m n N H := e.prodCongr (Equiv.refl _)
    have hd (z : State m n N G) : Related R T z (d z) := ⟨rfl, a z.1⟩
    have u : Compatible R T ρ σ := he.keep Finset.subset_union_left
    rw [holds, holds]
    refine congrArg₂ (test N) h.1 ?_ |> iff_of_eq
    apply Nat.card_congr
    refine d.subtypeEquiv (fun z => ?_)
    exact and_congr (h.outside (hd z) I J tk) (ih (by omega) u (hd z))
  | ifp r I J body use i j =>
    simp only [budget] at size
    let T := S ∪ marks x.1 y.1
    have t : T.card ≤ S.card + m := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (marks_card _ _) _)
    have u : Compatible R T ρ σ := he.keep Finset.subset_union_left
    have eq : Nat.card (State m n N G) = Nat.card (State m n N H) := by
      simp only [State, Nat.card_prod, Nat.card_fun, card]
    rw [holds, holds, eq]
    refine j (S := T) (by omega) (u.update r ?_) h.frozen
    apply iteration
    intro P Q hp a b hab
    exact i (by omega) (u.update r hp) (h.merge hab I J)

end Formula
end PersistentTrace.Logic
