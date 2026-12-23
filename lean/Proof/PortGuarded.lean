module
public import Proof.PortSymmetry

@[expose] public section

/-! Reuse a family of tests on two embedded subgroups under a common
guard. Queries outside the selected subgroups are eliminated by the
guarded membership tests, in both directions. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier
open scoped Classical
variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

structure Guarded (x : A →* G) (y : B →* H) (D : ℕ) (g : Finset (G × H)) : Prop where
  src : Function.Injective x
  tgt : Function.Injective y
  forward : ∀ a h, h ∉ Set.range y → Exclude TableBad D (insert (x a,h) g)
  backward : ∀ b t, t ∉ Set.range x → Exclude TableBad D (insert (t,y b) g)

def embedded (x : A →* G) (y : B →* H) (p : A × B) : G × H := (x p.1, y p.2)

namespace Guarded
variable {x : A →* G} {y : B →* H} {d D : ℕ} {g : Finset (G × H)} {s : Finset (A × B)}

theorem transfer (h : Guarded x y D g) (hd : g.card + d ≤ D) (hs : Exclude TableBad d s) :
    Exclude TableBad D (g ∪ s.image (embedded x y)) := by
  have bound (t : Finset (A × B)) :
      (g ∪ t.image (embedded x y)).card ≤ g.card + t.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have small (t : Finset (A × B)) (ht : t.card ≤ d) :
      (g ∪ t.image (embedded x y)).card ≤ D :=
    ((bound t).trans (Nat.add_le_add_left ht _)).trans hd
  have incl (t : Finset (A × B)) : t.image (embedded x y) ⊆ g ∪ t.image (embedded x y) :=
    Finset.subset_union_right
  induction hs with
  | rowConflict a b c hn he =>
    apply Exclude.weaken _ (incl _) (small _ (Finset.card_le_two.trans he))
    rw [Finset.image_insert, Finset.image_singleton]
    exact .rowConflict _ _ _ (h.tgt.ne hn) (by omega)
  | columnConflict b a c hn he =>
    apply Exclude.weaken _ (incl _) (small _ (Finset.card_le_two.trans he))
    rw [Finset.image_insert, Finset.image_singleton]
    exact .columnConflict _ _ _ (h.src.ne hn) (by omega)
  | @forbidden t hb he =>
    apply Exclude.weaken _ (incl _) (small _ he)
    apply Exclude.forbidden _ (Finset.card_image_le.trans (he.trans (by omega)))
    obtain ⟨u,v,w,rfl,hb'⟩ := hb
    refine ⟨embedded x y u, embedded x y v, embedded x y w, ?_, ?_⟩
    · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    · simpa only [embedded, ← map_mul, h.src.eq_iff, h.tgt.eq_iff] using hb'
  | weaken _ hst he ih =>
    exact ih.weaken (Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono _ hst))
      (small _ he)
  | @row t a he _ ih =>
    have ht := bound t
    have hl : (g ∪ t.image (embedded x y)).card + 1 ≤ D := by omega
    apply Exclude.row (x a) hl
    intro z
    by_cases hz : z ∈ Set.range y
    · obtain ⟨b,rfl⟩ := hz
      have hb := ih b
      rw [Finset.image_insert, Finset.union_insert] at hb
      exact hb
    · exact (h.forward _ _ hz).weaken (Finset.insert_subset_insert _ Finset.subset_union_left)
        ((Finset.card_insert_le _ _).trans hl)
  | @column t b he _ ih =>
    have ht := bound t
    have hl : (g ∪ t.image (embedded x y)).card + 1 ≤ D := by omega
    apply Exclude.column (y b) hl
    intro z
    by_cases hz : z ∈ Set.range x
    · obtain ⟨a,rfl⟩ := hz
      have ha := ih a
      rw [Finset.image_insert, Finset.union_insert] at ha
      exact ha
    · exact (h.backward _ _ hz).weaken (Finset.insert_subset_insert _ Finset.subset_union_left)
        ((Finset.card_insert_le _ _).trans hl)

theorem transfer_single (h : Guarded x y D g) (hd : g.card + d ≤ D) {a : A} {b : B}
    (hs : Exclude TableBad d {(a,b)}) : Exclude TableBad D (insert (x a,y b) g) := by
  have ht := h.transfer hd hs
  rw [Finset.image_singleton, Finset.union_singleton] at ht
  exact ht

end Guarded
end PersistentTrace.Tests
