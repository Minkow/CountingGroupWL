module
public import Proof.PortExclusion

@[expose] public section

/-! Simultaneous assignment queries and the consistency conditions left
at an unexcluded branch. Query positions are indexed independently of
the bits, so repeated queries are handled as well. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open scoped Classical
variable {A B I T : Type} {bad : Finset (A × B) → Prop} {D : ℕ} {s : Finset (A × B)}

theorem Exclude.query [Nonempty T] (q : I → T → A × B)
    (step : ∀ i (t : Finset (A × B)), t.card + 1 ≤ D →
      (∀ b, Exclude bad D (insert (q i b) t)) → Exclude bad D t)
    (t : Finset I) (hd : s.card + t.card ≤ D)
    (h : ∀ b : I → T, Exclude bad D (s ∪ t.image (fun i => q i (b i)))) : Exclude bad D s := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨b⟩ := (inferInstance : Nonempty T)
    simpa using h (fun _ => b)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd
    apply step i s (by omega)
    intro y
    have hb := Finset.card_insert_le (q i y) s
    apply ih (by omega)
    intro b
    have he : t.image (fun j => q j (Function.update b i y j)) = t.image (fun j => q j (b j)) := by
      apply Finset.image_congr
      intro j hj
      dsimp only
      rw [Function.update_of_ne (show j ≠ i from fun hji => hi (hji ▸ hj))]
    have ht := h (Function.update b i y)
    rw [Finset.image_insert, Function.update_self, he, Finset.union_insert] at ht
    rw [Finset.insert_union]
    exact ht

theorem Exclude.rows [Fintype I] [Nonempty B] (x : I → A) (hd : s.card + Fintype.card I ≤ D)
    (h : ∀ y : I → B, Exclude bad D (s ∪ Finset.univ.image (fun i => (x i,y i)))) :
    Exclude bad D s :=
  Exclude.query (fun i b => (x i,b)) (fun i _ => Exclude.row (x i))
    Finset.univ (by simpa only [Finset.card_univ]) h

theorem Exclude.columns [Fintype I] [Nonempty A] (y : I → B) (hd : s.card + Fintype.card I ≤ D)
    (h : ∀ x : I → A, Exclude bad D (s ∪ Finset.univ.image (fun i => (x i,y i)))) :
    Exclude bad D s :=
  Exclude.query (fun i a => (a,y i)) (fun i _ => Exclude.column (y i))
    Finset.univ (by simpa only [Finset.card_univ]) h

/-- A branch compatible with every exclusion of width D. -/
structure Live (bad : Finset (A × B) → Prop) (D : ℕ) (s : Finset (A × B)) : Prop where
  bound : s.card ≤ D
  openBranch : ¬ Exclude bad D s

theorem exclude_of_live (hd : s.card ≤ D) (h : Live bad D s → False) :
    Exclude bad D s := by
  by_contra hn
  exact h ⟨hd, hn⟩

namespace Live

theorem restrict (hs : Live bad D s) {t : Finset (A × B)} (ht : t ⊆ s) : Live bad D t :=
  ⟨(Finset.card_le_card ht).trans hs.bound, fun h => hs.openBranch (h.weaken ht hs.bound)⟩

theorem good (hs : Live bad D s) {t : Finset (A × B)} (ht : t ⊆ s) : ¬ bad t :=
  fun h => (hs.restrict ht).openBranch (.forbidden h (hs.restrict ht).bound)

theorem row (hs : Live bad D s) {a : A} {b c : B} (hb : (a,b) ∈ s) (hc : (a,c) ∈ s) :
    b = c := by
  by_contra hn
  have h := hs.restrict (show ({(a,b),(a,c)} : Finset _) ⊆ s from Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  exact h.openBranch (.rowConflict a b c hn (by simpa [hn] using h.bound))

theorem column (hs : Live bad D s) {b : B} {a c : A} (ha : (a,b) ∈ s) (hc : (c,b) ∈ s) :
    a = c := by
  by_contra hn
  have h := hs.restrict (show ({(a,b),(c,b)} : Finset _) ⊆ s from Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hc))
  exact h.openBranch (.columnConflict b a c hn (by simpa [hn] using h.bound))

/-- A live branch can always be extended while at least one slot remains. -/
theorem extend_row (hs : Live bad D s) (hd : s.card + 1 ≤ D) (a : A) :
    ∃ b : B, Live bad D (insert (a,b) s) := by
  by_contra! hn
  exact hs.openBranch (.row a hd (fun b =>
    exclude_of_live ((Finset.card_insert_le _ _).trans hd) (hn b)))

theorem extend_column (hs : Live bad D s) (hd : s.card + 1 ≤ D) (b : B) :
    ∃ a : A, Live bad D (insert (a,b) s) := by
  by_contra! hn
  exact hs.openBranch (.column b hd (fun a =>
    exclude_of_live ((Finset.card_insert_le _ _).trans hd) (hn a)))

theorem extend_rows [Fintype I] [Nonempty B] (hs : Live bad D s)
    (hd : s.card + Fintype.card I ≤ D) (x : I → A) :
    ∃ y : I → B, Live bad D (s ∪ Finset.univ.image (fun i => (x i, y i))) := by
  by_contra! hn
  apply hs.openBranch
  apply Exclude.rows x hd
  intro y
  apply exclude_of_live _ (hn y)
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add_left (Finset.card_image_le.trans_eq Finset.card_univ) _).trans hd

theorem extend_columns [Fintype I] [Nonempty A] (hs : Live bad D s)
    (hd : s.card + Fintype.card I ≤ D) (y : I → B) :
    ∃ x : I → A, Live bad D (s ∪ Finset.univ.image (fun i => (x i, y i))) := by
  by_contra! hn
  apply hs.openBranch
  apply Exclude.columns y hd
  intro x
  apply exclude_of_live _ (hn x)
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add_left (Finset.card_image_le.trans_eq Finset.card_univ) _).trans hd

end Live
end PersistentTrace.Tests
