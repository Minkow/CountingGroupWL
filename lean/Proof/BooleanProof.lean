module
public import Proof.BitPrograms

@[expose] public section

/-! Proof graphs in the dynamic Boolean model.

Functions are identified exactly when they agree on the whole Boolean cube.
Every node and every supplied multiplier comes with a bounded-width
program. A finite set charges common subproofs once. The scheduling theorem
converts the inductive derivation into an actual list with earlier premises. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
variable {X F : Type} [Field F]

structure System (X F : Type) [Field F] where
  order : Order X
  width : ℕ
  ax : Fn X F → Prop
  positive : 1 ≤ width
  boolean : ax 0

namespace System
variable (C : System X F)
abbrev Pool (X F : Type) := Finset (Fn X F)

def Fits (f : Fn X F) := Width C.order C.width f

inductive Rule (deps : Pool X F) : Fn X F → Prop
  | ax {f} (a : C.ax f) (w : C.Fits f) : Rule deps f
  | add {f g} (l : f ∈ deps) (r : g ∈ deps) (w : C.Fits (f+g)) : Rule deps (f+g)
  | sub {f g} (l : f ∈ deps) (r : g ∈ deps) (w : C.Fits (f-g)) : Rule deps (f-g)
  | mul {f g} (l : f ∈ deps) (m : C.Fits g) (w : C.Fits (f*g)) : Rule deps (f*g)

inductive Derived (S : Pool X F) : Fn X F → Prop
  | node {f deps} (hf : f ∈ S) (h : C.Rule deps f)
      (earlier : ∀ g ∈ deps, Derived S g) : Derived S f

/-- The head is the most recent line. -/
inductive Script : List (Fn X F) → Prop
  | nil : Script []
  | cons {l f} (prev : Script l) (new : f ∉ l) (step : C.Rule l.toFinset f) :
      Script (f::l)

variable {C} {S T D : Pool X F} {f g : Fn X F}

theorem Rule.mono (h : C.Rule S f) (hs : S ⊆ T) : C.Rule T f := by
  cases h with
  | ax a w => exact .ax a w
  | add l r w => exact .add (hs l) (hs r) w
  | sub l r w => exact .sub (hs l) (hs r) w
  | mul l m w => exact .mul (hs l) m w

theorem Rule.fits (h : C.Rule S f) : C.Fits f := by cases h <;> assumption

theorem Derived.mem (h : C.Derived S f) : f ∈ S := by cases h; assumption
theorem Derived.fits (h : C.Derived S f) : C.Fits f := by
  obtain ⟨_, r, _⟩ := h
  exact r.fits

theorem Derived.mono (h : C.Derived S f) (hs : S ⊆ T) : C.Derived T f := by
  induction h with
  | node hf r _ ih => exact .node (hs hf) r ih

theorem Script.nodup {l : List (Fn X F)} (h : C.Script l) : l.Nodup := by
  induction h with
  | nil => simp
  | cons _ h _ ih => exact List.nodup_cons.mpr ⟨h, ih⟩

theorem schedule (C : System X F) (S : Pool X F) :
    ∃ l : List (Fn X F), C.Script l ∧ l.length ≤ S.card ∧ ∀ f, C.Derived S f → f ∈ l := by
  suffices aux : ∀ r : ℕ, ∀ l : List (Fn X F), C.Script l → l.toFinset ⊆ S →
      S.card ≤ r + l.length →
      ∃ l' : List (Fn X F), C.Script l' ∧ l'.length ≤ S.card ∧ ∀ f, C.Derived S f → f ∈ l' from
    aux S.card [] .nil (by simp) (by simp)
  intro r
  induction r with
  | zero =>
    intro l h hs hr
    have he : l.toFinset = S := Finset.eq_of_subset_of_card_le hs (by
      rw [List.toFinset_card_of_nodup h.nodup]; omega)
    refine ⟨l,h,by rw [← he, List.toFinset_card_of_nodup h.nodup], fun f hf => ?_⟩
    exact List.mem_toFinset.mp (he.symm ▸ hf.mem)
  | succ r ih =>
    intro l h hs hr
    by_cases hw : ∃ f ∈ S, f ∉ l ∧ C.Rule l.toFinset f
    · obtain ⟨f, hf, hl, step⟩ := hw
      exact ih (f::l) (.cons h hl step) (by
        rw [List.toFinset_cons]; exact Finset.insert_subset hf hs) (by simp; omega)
    · refine ⟨l, h, ?_, ?_⟩
      · simpa [List.toFinset_card_of_nodup h.nodup] using Finset.card_le_card hs
      · intro f hf
        induction hf with
        | @node a deps ha step _ prev =>
          by_contra hn
          exact hw ⟨a, ha, hn, step.mono fun g hg => List.mem_toFinset.mpr (prev g hg)⟩

/-- Charge at most n additional lines beyond a fixed, shared pool. -/
def Cost (C : System X F) (S : Pool X F) (n : ℕ) (f : Fn X F) : Prop :=
  ∃ E : Pool X F, E.card ≤ n ∧ C.Derived (S ∪ E) f

variable {n m : ℕ}

theorem Derived.cost (h : C.Derived S f) : C.Cost S 0 f :=
  ⟨∅, le_rfl, by simpa using h⟩

theorem Cost.mono (h : C.Cost S n f) (e : n ≤ m) : C.Cost S m f := by
  obtain ⟨E,hE,p⟩ := h
  exact ⟨E,hE.trans e,p⟩

theorem Cost.fits (h : C.Cost S n f) : C.Fits f := by
  obtain ⟨_,_,p⟩ := h
  exact p.fits

theorem Cost.ax (S : Pool X F) (hf : C.ax f) (hw : C.Fits f) : C.Cost S 1 f := by
  refine ⟨{f}, by simp, .node (by simp) (.ax (deps := ∅) hf hw) ?_⟩
  simp

theorem Cost.zero (C : System X F) (S : Pool X F) : C.Cost S 1 0 := by
  apply Cost.ax _ C.boolean
  let P : Machine X F Unit :=
    { start := fun _ => 0, step := fun _ _ _ _ => 0, stop := fun _ => 0
      start_ok := fun _ => sign₀, step_ok := fun _ _ _ _ => sign₀, stop_ok := fun _ => sign₀ }
  exact ⟨Unit, inferInstance, P, by simpa using C.positive, by ext; simp [P, Machine.eval]⟩

private theorem Cost.combine {r : Fn X F} (h : C.Cost S n f) (k : C.Cost S m g)
    (step : C.Rule {f,g} r) : C.Cost S (n+m+1) r := by
  obtain ⟨E, hE, p⟩ := h
  obtain ⟨F', hF, q⟩ := k
  let A := insert r (E ∪ F')
  refine ⟨A, ?_, .node (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) step ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hE hF)) 1)
  · intro z hz
    obtain rfl | rfl := (by simpa using hz : z = f ∨ z = g)
    · exact p.mono (Finset.union_subset_union_right
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    · exact q.mono (Finset.union_subset_union_right
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)))

theorem Cost.add (h : C.Cost S n f) (k : C.Cost S m g) (hw : C.Fits (f+g)) :
    C.Cost S (n+m+1) (f+g) := h.combine k (.add (by simp) (by simp) hw)

theorem Cost.sub (h : C.Cost S n f) (k : C.Cost S m g) (hw : C.Fits (f-g)) :
    C.Cost S (n+m+1) (f-g) := h.combine k (.sub (by simp) (by simp) hw)

theorem Cost.mul (h : C.Cost S n f) (m : C.Fits g) (hw : C.Fits (f*g)) :
    C.Cost S (n+1) (f*g) := by
  obtain ⟨E,hE,p⟩ := h
  refine ⟨insert (f*g) E, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hE 1),
    .node (by simp) (.mul (deps := {f}) (by simp) m hw) ?_⟩
  intro z hz
  obtain rfl : z = f := Finset.mem_singleton.mp hz
  exact p.mono (Finset.union_subset_union_right (Finset.subset_insert _ _))

/-- Accumulate a sum, paying only for the summands and partial sums. -/
theorem Cost.sum {ι : Type} (s : Finset ι) (a : ι → Fn X F)
    (ha : ∀ i ∈ s, C.Cost S n (a i)) (hw : ∀ t ⊆ s, C.Fits (∑ i ∈ t, a i)) :
    C.Cost S (1 + s.card * (n+1)) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cost.zero C S
  | @insert i s hi ih =>
    have hs := Finset.subset_insert i s
    have hb := ih (fun j hj => ha j (hs hj)) (fun t ht => hw t (ht.trans hs))
    have hc := hw _ (Finset.Subset.refl _)
    rw [Finset.sum_insert hi] at hc ⊢
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact ((ha i (Finset.mem_insert_self _ _)).add hb hc).mono (by omega)

theorem Cost.toScript (h : C.Cost S n f) :
    ∃ l : List (Fn X F), C.Script l ∧ l.length ≤ S.card + n ∧ f ∈ l := by
  obtain ⟨E,hE,h⟩ := h
  obtain ⟨l,hl,hc,hp⟩ := C.schedule (S ∪ E)
  exact ⟨l, hl, hc.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hE _)), hp _ h⟩

end System
end PersistentTrace.RO
