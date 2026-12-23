module
public import Proof.LatinSRG
public import Proof.LatinIso
public import Proof.Order

@[expose] public section

/-! Pairing the cells by two successive group bijections. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open SimpleGraph Game
open scoped Classical

namespace Game
variable {X Y : Type} {k m : ℕ}
def flatten (S : Position (X × X) (Y × Y)) : Position X Y :=
  S.image (fun p => (p.1.1, p.2.1)) ∪ S.image (fun p => (p.1.2, p.2.2))

theorem flatten_le (S : Position (X × X) (Y × Y)) : (flatten S).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem flatten_insert (S : Position (X × X) (Y × Y)) (a b : X) (c d : Y) :
    flatten (insert ((a,b),(c,d)) S) = insert (b,d) (insert (a,c) (flatten S)) := by
  simp [flatten, Finset.insert_union, Finset.union_insert, Finset.insert_comm]

def Strategy.square (R : Strategy X Y k) : Strategy (X × X) (Y × Y) (k / 2) where
  good S := R.good (flatten S)
  start := by simpa [flatten] using R.start
  shrink h hg := R.shrink
    (Finset.union_subset_union (Finset.image_mono _ h) (Finset.image_mono _ h)) hg
  extend S hs hg := by
    have hc := flatten_le S
    obtain ⟨f,hf⟩ := R.extend (flatten S) (by omega) hg
    have e (a : X) := R.extend (insert (a,f a) (flatten S)) (by
      have := Finset.card_insert_le (a,f a) (flatten S)
      omega) (hf a)
    choose g hg' using e
    refine ⟨Equiv.prodShear f g, ?_⟩
    rintro ⟨a,b⟩
    let _ : DecidableEq (X × X) := fun a b => Classical.propDecidable (a = b)
    let _ : DecidableEq (Y × Y) := fun a b => Classical.propDecidable (a = b)
    refine R.shrink ?_ (hg' a b)
    intro p hp
    obtain hp | hp := Finset.mem_union.mp hp
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain rfl | hq := Finset.mem_insert.mp hq
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)))
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain rfl | hq := Finset.mem_insert.mp hq
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))

def GraphAtomic (G : SimpleGraph X) (H : SimpleGraph Y) (x : Fin m → X) (y : Fin m → Y) : Prop :=
  (∀ i j, x i = x j ↔ y i = y j) ∧ (∀ i j, G.Adj (x i) (x j) ↔ H.Adj (y i) (y j))

end Game

namespace Latin
variable {G H : Type} [Group G] [Group H] {k m : ℕ}

theorem transfer_atomic {x : Fin m → Cell G} {y : Fin m → Cell H}
    (h : Realized (flatten (marks x y))) : GraphAtomic (graph G) (graph H) x y := by
  obtain ⟨f,D,hp,hm⟩ := h
  have a (i) : (x i).1 ∈ D ∧ f (x i).1 = (y i).1 :=
    hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (marked x y i)))
  have b (i) : (x i).2 ∈ D ∧ f (x i).2 = (y i).2 :=
    hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (marked x y i)))
  have c (i) : f ((x i).1 * (x i).2) = (y i).1 * (y i).2 := by
    rw [hm _ (a i).1 _ (b i).1, (a i).2, (b i).2]
  have e₁ (i j) : (x i).1 = (x j).1 ↔ (y i).1 = (y j).1 := by
    rw [← (a i).2, ← (a j).2, f.injective.eq_iff]
  have e₂ (i j) : (x i).2 = (x j).2 ↔ (y i).2 = (y j).2 := by
    rw [← (b i).2, ← (b j).2, f.injective.eq_iff]
  have eq (i j) : x i = x j ↔ y i = y j := by
    rw [Prod.ext_iff, Prod.ext_iff, e₁, e₂]
  refine ⟨eq, fun i j => ?_⟩
  rw [adj_iff, adj_iff, ne_eq, ne_eq, eq, e₁, e₂, ← c i, ← c j, f.injective.eq_iff]

theorem transfer (R : GroupStrategy G H k) (hm : 2 * (m+1) ≤ k) :
    Indistinguishable (GraphAtomic (m := m) (graph G) (graph H)) := by
  apply R.square.wl (by omega)
  intro x y h
  have a := marks_card x y
  have b := flatten_le (marks x y)
  exact transfer_atomic (R.realize _ (by omega) h)

theorem consequence [Fintype G] [Fintype H] (he : Fintype.card G = Fintype.card H)
    (hn : 4 < Fintype.card G) (hne : IsEmpty (G ≃* H))
    (R : GroupStrategy G H k) (hm : 2 * (m+1) ≤ k) :
    IsEmpty (graph G ≃g graph H) ∧
    (graph G).IsSRGWith ((Fintype.card G)^2) (3 * (Fintype.card G - 1)) (Fintype.card G) 6 ∧
    (graph H).IsSRGWith ((Fintype.card G)^2) (3 * (Fintype.card G - 1)) (Fintype.card G) 6 ∧
    Indistinguishable (GraphAtomic (m := m) (graph G) (graph H)) :=
  ⟨noniso hne he hn, strongly_regular, by rw [he]; exact strongly_regular, transfer R hm⟩

end Latin
end PersistentTrace
