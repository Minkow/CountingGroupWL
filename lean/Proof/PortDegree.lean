module
public import Proof.PortGraph

/-! Finite neighbourhoods are enumerated by distinct incidences. In
particular a repeated entry in a table triple does not merge two ports. -/

@[expose] public noncomputable section
namespace PersistentTrace.Port
set_option autoImplicit false
open SimpleGraph Vertex
open scoped Classical

variable {G : Type} [Group G] [Fintype G]

private theorem degree_by {I : Type} [Fintype I] (x : Vertex G) (f : I → Vertex G)
    (hf : Function.Injective f) (he : ∀ y, Adj x y ↔ ∃ i, f i = y) :
    (graph G).degree x = Fintype.card I := by
  have h : (graph G).neighborFinset x = Finset.univ.image f := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, graph_adj, he]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_image_of_injective _ hf,
    Finset.card_univ]

@[simp] theorem degree_cell (a b : G) : (graph G).degree (cell a b) = 3 := by
  refine (degree_by _ (fun r => port a b r) ?_ ?_).trans card_role
  · intro r s h
    simpa using h
  · intro y
    cases y <;> simp [Adj, eq_comm]

@[simp] theorem degree_leaf (a b : G) (r : Role) (j : Fin r.leaves) :
    (graph G).degree (leaf a b r j) = 1 := by
  refine (degree_by _ (fun _ : Unit => port a b r) ?_ ?_).trans Fintype.card_unit
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro y
    cases y <;> simp [Adj, eq_comm]

private def incident (a b : G) (r : Role) : Unit ⊕ (Unit ⊕ Fin r.leaves) → Vertex G
  | .inl _ => cell a b
  | .inr (.inl _) => elem (target a b r)
  | .inr (.inr j) => leaf a b r j

@[simp] theorem degree_port (a b : G) (r : Role) :
    (graph G).degree (port a b r) = r.leaves + 2 := by
  refine (degree_by _ (incident a b r) ?_ ?_).trans ?_
  · rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) <;> simp [incident]
  · intro y
    cases y with
    | elem c => simp [Adj, Sum.exists, incident]
    | cell x y => simp [Adj, Sum.exists, incident]
    | port x y s => simp [Adj, Sum.exists, incident]
    | leaf x y s j =>
      by_cases hr : r = s
      · subst s
        simp [Adj, Sum.exists, incident]
      · simp [Adj, Sum.exists, incident, hr]
  · rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega

private def elementPort (c : G) : Role × G → Vertex G
  | (.first, b) => port c b .first
  | (.second, a) => port a c .second
  | (.product, a) => port a (a⁻¹ * c) .product

@[simp] theorem degree_elem (c : G) :
    (graph G).degree (elem c) = 3 * Fintype.card G := by
  refine (degree_by _ (elementPort c) ?_ ?_).trans ?_
  · rintro ⟨r, a⟩ ⟨s, b⟩
    cases r <;> cases s <;> simp [elementPort]
  · intro y
    constructor
    · intro hy
      cases y with
      | port a b r =>
        cases r with
        | first =>
          change a = c at hy
          exact ⟨(.first, b), by rw [← hy]; rfl⟩
        | second =>
          change b = c at hy
          exact ⟨(.second, a), by rw [← hy]; rfl⟩
        | product =>
          change a * b = c at hy
          exact ⟨(.product, a), by simp [elementPort, ← hy]⟩
      | _ => contradiction
    · rintro ⟨⟨r, a⟩, rfl⟩
      cases r <;> simp [elementPort, Adj, target]
  · rw [Fintype.card_prod, card_role]

end PersistentTrace.Port
