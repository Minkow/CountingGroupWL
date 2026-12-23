module
public import Proof.PortTests
public import Proof.PortSymmetry
public import Proof.FourierGraphBad

@[expose] public section

/-! Deriving element-table exclusions using only graph permutation
queries. At most eight bits are retained for a degree test, counting the
initial assignment. Cell tests retain three given bits and four new ones. -/

noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Fourier Tests Port Port.Vertex
open scoped Classical

variable {G H : Type} {D : ℕ}

theorem Tests.Live.adjacency {X : SimpleGraph G} {Y : SimpleGraph H} {s : Finset (G × H)}
    (h : Live (GraphBad X Y) D s) {x y : G × H} (hx : x ∈ s) (hy : y ∈ s) :
    X.Adj x.1 y.1 ↔ Y.Adj x.2 y.2 := by
  by_contra hn
  exact h.good (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) ⟨x,y,rfl,hn⟩

theorem Tests.Live.reverseGraph {X : SimpleGraph G} {Y : SimpleGraph H} {s : Finset (G × H)}
    (h : Live (GraphBad X Y) D s) : Live (GraphBad Y X) D (Tests.flip s) := by
  apply h.switch
  rintro _ ⟨x,y,rfl,hxy⟩
  exact ⟨x.swap,y.swap, by rw [flip_insert, flip_singleton], fun he => hxy he.symm⟩

namespace Port

local instance (priority := high) vertexDecEq : DecidableEq (Vertex G) :=
  Classical.typeDecidableEq _

instance vertex_nonempty [Nonempty G] : Nonempty (Vertex G) := Nonempty.map elem inferInstance

def elemPair (x : G × H) : Vertex G × Vertex H := (elem x.1, elem x.2)

variable [Group G] [Group H]

abbrev Forbidden (G H : Type) [Group G] [Group H] :=
  GraphBad (graph G) (graph H)

variable [Fintype G] [Fintype H] {s : Finset (Vertex G × Vertex H)}

private theorem live_degree_le (hc : Fintype.card G = Fintype.card H) (hd : 8 ≤ D)
    (hs : Live (Forbidden G H) D s) {x : Vertex G} {y : Vertex H} (hxy : (x,y) ∈ s) :
    (graph G).degree x ≤ (graph H).degree y := by
  by_contra! hlt
  obtain ⟨n, hn, v, hv, hadj, hbad⟩ := degree_test hc x y hlt
  have hs₀ := hs.restrict (Finset.singleton_subset_iff.mpr hxy)
  obtain ⟨w, hw⟩ := hs₀.extend_rows (I := Fin n)
    (by rw [Finset.card_singleton, Fintype.card_fin]; omega) v
  have h₀ : (x,y) ∈ ({(x,y)} : Finset _) ∪ Finset.univ.image (fun i => (v i,w i)) := by simp
  have h₁ (i : Fin n) : (v i,w i) ∈ ({(x,y)} : Finset _) ∪ Finset.univ.image (fun i => (v i,w i)) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  apply hbad w (fun i => (hw.adjacency h₀ (h₁ i)).mp (hadj i))
  intro i j he
  apply hv
  exact hw.column (h₁ i) (by rw [he]; exact h₁ j)

theorem live_degree (hc : Fintype.card G = Fintype.card H) (hd : 8 ≤ D)
    (hs : Live (Forbidden G H) D s) {x : Vertex G} {y : Vertex H} (hxy : (x,y) ∈ s) :
    (graph G).degree x = (graph H).degree y :=
  le_antisymm (live_degree_le hc hd hs hxy)
    (live_degree_le hc.symm hd hs.reverseGraph (mem_flip.mpr hxy))

theorem degree_exclusion (hc : Fintype.card G = Fintype.card H) (hd : 8 ≤ D)
    (x : Vertex G) (y : Vertex H) (h : (graph G).degree x ≠ (graph H).degree y) :
    Exclude (Forbidden G H) D {(x,y)} :=
  exclude_of_live (by rw [Finset.card_singleton]; omega)
    (fun hs => h (live_degree hc hd hs (Finset.mem_singleton_self _)))

theorem live_element (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D)
    (hs : Live (Forbidden G H) D s) {a : G} {y : Vertex H} (h : (elem a,y) ∈ s) :
    ∃ b, y = elem b := by
  apply (elem_iff (hg.trans_eq hc) _).mp
  rw [← live_degree hc hd hs h, degree_elem]
  omega

private theorem live_product_fwd (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D)
    (hs : Live (Forbidden G H) D s) {a b : G} {x y z : H}
    (ha : (elem a,elem x) ∈ s) (hb : (elem b,elem y) ∈ s) (hz : (elem (a*b),elem z) ∈ s) :
    x * y = z := by
  let t : Finset (Vertex G × Vertex H) := {(elem a,elem x), (elem b,elem y), (elem (a*b),elem z)}
  have ht : t ⊆ s := Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hz))
  have ht3 : t.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  obtain ⟨u, hu⟩ := (hs.restrict ht).extend_row (by omega) (cell a b)
  let t' := insert (cell a b, u) t
  have ht4 : t'.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht3)
  obtain ⟨p, hp⟩ := hu.extend_rows (I := Role) (by rw [card_role]; exact (show t'.card + 3 ≤ D by omega)) (port a b)
  let t'' := t' ∪ Finset.univ.image (fun r => (port a b r,p r))
  have hcell : (cell a b,u) ∈ t'' := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hport (r : Role) : (port a b r,p r) ∈ t'' :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  let v : Role → H := fun r => match r with
    | .first => x
    | .second => y
    | .product => z
  have hlabel (r : Role) : (elem (target a b r), elem (v r)) ∈ t'' := by
    apply Finset.mem_union_left
    apply Finset.mem_insert_of_mem
    cases r <;> simp [t,v,target]
  have h₁ := (live_degree hc hd hp hcell).symm.trans (degree_cell a b)
  have h₂ := fun r => (live_degree hc hd hp (hport r)).symm.trans (degree_port a b r)
  have h₃ := fun r => (hp.adjacency hcell (hport r)).mp (cell_port a b r)
  have h₄ := fun r => (hp.adjacency (hport r) (hlabel r)).mp (port_elem a b r)
  exact (cell_test (hg.trans_eq hc) u p v h₁ h₂ h₃ h₄).2

theorem live_product (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D)
    (hs : Live (Forbidden G H) D s) {a b c : G} {x y z : H}
    (ha : (elem a,elem x) ∈ s) (hb : (elem b,elem y) ∈ s) (hz : (elem c,elem z) ∈ s) :
    a * b = c ↔ x * y = z := by
  constructor
  · rintro rfl
    exact live_product_fwd hc hg hd hs ha hb hz
  · rintro rfl
    exact live_product_fwd hc.symm (hg.trans_eq hc) hd hs.reverseGraph
      (mem_flip.mpr ha) (mem_flip.mpr hb) (mem_flip.mpr hz)

/-- Lift every bounded table test through the graph, including tests
that alternate between rows and columns. -/
theorem transfer (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D)
    {t : Finset (G × H)} (h : Exclude TableBad D t) :
    Exclude (Forbidden G H) D (t.image elemPair) := by
  induction h with
  | rowConflict a b c hn he =>
    rw [Finset.image_insert, Finset.image_singleton]
    exact .rowConflict (elem a) (elem b) (elem c) (by simpa) he
  | columnConflict b a c hn he =>
    rw [Finset.image_insert, Finset.image_singleton]
    exact .columnConflict (elem b) (elem a) (elem c) (by simpa) he
  | @forbidden t hb he =>
    apply exclude_of_live (Finset.card_image_le.trans he)
    intro hl
    obtain ⟨x,y,z,ht,hn⟩ := hb
    have hh (q : G × H) (hq : q ∈ t) : (elem q.1,elem q.2) ∈ t.image elemPair :=
      Finset.mem_image.mpr ⟨q,hq,rfl⟩
    exact hn (live_product hc hg hd hl (hh x (by rw [ht]; simp))
      (hh y (by rw [ht]; simp)) (hh z (by rw [ht]; simp)))
  | weaken _ hst he ih =>
    exact ih.weaken (Finset.image_mono elemPair hst) (Finset.card_image_le.trans he)
  | @row t a he _ ih =>
    apply exclude_of_live (Finset.card_image_le.trans (by omega))
    intro hl
    obtain ⟨w, hw⟩ := hl.extend_row ((Nat.succ_le_succ Finset.card_image_le).trans he) (elem a)
    obtain ⟨b, rfl⟩ := live_element hc hg hd hw (Finset.mem_insert_self _ _)
    apply hw.openBranch
    have hchild := ih b
    rw [Finset.image_insert] at hchild
    exact hchild
  | @column t b he _ ih =>
    apply exclude_of_live (Finset.card_image_le.trans (by omega))
    intro hl
    obtain ⟨w, hw⟩ := hl.extend_column ((Nat.succ_le_succ Finset.card_image_le).trans he) (elem b)
    obtain ⟨a, rfl⟩ := live_element hc.symm (hg.trans_eq hc) hd hw.reverseGraph
      (mem_flip.mpr (Finset.mem_insert_self _ _))
    apply hw.openBranch
    have hchild := ih a
    rw [Finset.image_insert] at hchild
    exact hchild

theorem transfer_max (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) {t : Finset (G × H)} (h : Exclude TableBad D t) :
    Exclude (Forbidden G H) (max D 8) (t.image elemPair) :=
  transfer hc hg (le_max_right _ _) (h.mono (le_max_left _ _))

end Port
end PersistentTrace
