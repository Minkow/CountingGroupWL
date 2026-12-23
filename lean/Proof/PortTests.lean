module
public import Proof.PortDegree

/-! Bounded local tests on the graph. A wrong degree is witnessed by at
most seven simultaneous neighbour choices. Once degrees are correct,
four simultaneous choices (one cell and three ports) suffice to test a
multiplication triple. -/

@[expose] public noncomputable section
namespace PersistentTrace.Port
set_option autoImplicit false
open Vertex SimpleGraph
open scoped Classical

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

theorem small_or_elem (x : Vertex G) :
    (graph G).degree x ≤ 6 ∨ ∃ a, x = elem a := by
  cases x with
  | elem a => exact Or.inr ⟨_, rfl⟩
  | cell a b => left; simp
  | leaf a b r j => left; simp
  | port a b r => left; cases r <;> simp [Role.leaves]

theorem elem_iff (hg : 2 < Fintype.card G) (x : Vertex G) :
    6 < (graph G).degree x ↔ ∃ a, x = elem a := by
  refine ⟨fun h => (small_or_elem x).resolve_left (Nat.not_le_of_lt h), ?_⟩
  rintro ⟨a, rfl⟩
  rw [degree_elem]
  omega

theorem cell_iff (hg : 2 < Fintype.card G) (x : Vertex G) :
    (graph G).degree x = 3 ↔ ∃ a b, x = cell a b := by
  cases x with
  | elem a => simp; omega
  | port a b r => cases r <;> simp [Role.leaves]
  | _ => simp

theorem port_iff (hg : 2 < Fintype.card G) (x : Vertex G) (r : Role) :
    (graph G).degree x = r.leaves + 2 ↔ ∃ a b, x = port a b r := by
  cases x with
  | elem a => cases r <;> simp [Role.leaves] <;> omega
  | port a b s => cases r <;> cases s <;> simp [Role.leaves]
  | _ => cases r <;> simp [Role.leaves]

/-- Equal-size inputs guarantee a small witness even when an element
vertex occurs on the larger side of the comparison. -/
theorem smaller_degree (hc : Fintype.card G = Fintype.card H)
    (x : Vertex G) (y : Vertex H) (hlt : (graph H).degree y < (graph G).degree x) :
    (graph H).degree y ≤ 6 := by
  rcases small_or_elem x with h | ⟨a, rfl⟩
  · exact hlt.le.trans h
  rcases small_or_elem y with h | ⟨b, rfl⟩
  · exact h
  rw [degree_elem, degree_elem, hc] at hlt
  exact False.elim (Nat.lt_irrefl _ hlt)

/-- Every assignment of the selected neighbours gives a collision or an
adjacency error. Swapping G and H gives the column version. -/
theorem degree_test (hc : Fintype.card G = Fintype.card H)
    (x : Vertex G) (y : Vertex H) (hlt : (graph H).degree y < (graph G).degree x) :
    ∃ n : ℕ, n ≤ 7 ∧ ∃ v : Fin n → Vertex G,
      Function.Injective v ∧ (∀ i, (graph G).Adj x (v i)) ∧
      ∀ w : Fin n → Vertex H, (∀ i, (graph H).Adj y (w i)) → ¬ Function.Injective w := by
  let n := (graph H).degree y + 1
  have hn : n ≤ 7 := Nat.succ_le_succ (smaller_degree hc x y hlt)
  have emb : Fintype.card (Fin n) ≤ Fintype.card ((graph G).neighborSet x) := by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]
    exact hlt
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le emb
  refine ⟨n, hn, fun i => (f i).val, Subtype.val_injective.comp f.injective,
    fun i => (f i).property, ?_⟩
  intro w hw hinj
  let g : Fin n → (graph H).neighborSet y := fun i => ⟨w i, hw i⟩
  have hgi : Function.Injective g := fun _ _ he => hinj (congrArg Subtype.val he)
  have hb := Fintype.card_le_of_injective g hgi
  rw [Fintype.card_fin, card_neighborSet_eq_degree] at hb
  exact Nat.not_succ_le_self _ hb

/-- The four chosen vertices must have the indicated cell and port
degrees. Their six incidences force both inputs and the product. -/
theorem cell_test (hg : 2 < Fintype.card G) (u : Vertex G) (p : Role → Vertex G)
    (v : Role → G) (hu : (graph G).degree u = 3)
    (hp : ∀ r, (graph G).degree (p r) = r.leaves + 2)
    (huP : ∀ r, (graph G).Adj u (p r))
    (hPv : ∀ r, (graph G).Adj (p r) (elem (v r))) :
    u = cell (v .first) (v .second) ∧ v .first * v .second = v .product := by
  obtain ⟨a, b, rfl⟩ := (cell_iff hg _).mp hu
  have ht : ∀ r, target a b r = v r := by
    intro r
    obtain ⟨x, y, he⟩ := (port_iff hg _ r).mp (hp r)
    have hxy := huP r
    rw [he] at hxy
    change x = a ∧ y = b at hxy
    have h := hPv r
    rw [he, hxy.1, hxy.2] at h
    exact h
  rw [← ht .first, ← ht .second, ← ht .product]
  exact ⟨rfl, rfl⟩

end PersistentTrace.Port
