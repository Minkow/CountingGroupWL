module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The uncoloured incidence graph of an ordered multiplication table.
Each cell has a centre, three ports and nine private leaves. The vertex
constructors describe the encoding only. Graph isomorphisms are ordinary
isomorphisms of undirected simple graphs. -/

@[expose] public section
namespace PersistentTrace.Port
set_option autoImplicit false
open SimpleGraph

inductive Role
  | first | second | product
  deriving DecidableEq

instance : Fintype Role := ⟨{.first, .second, .product}, by intro r; cases r <;> simp⟩

@[simp] theorem card_role : Fintype.card Role = 3 := by decide

def Role.leaves : Role → ℕ
  | .first => 2
  | .second => 3
  | .product => 4

inductive Vertex (G : Type)
  | elem (a : G)
  | cell (a b : G)
  | port (a b : G) (r : Role)
  | leaf (a b : G) (r : Role) (j : Fin r.leaves)
  deriving DecidableEq

open Vertex

abbrev CellTag := Unit ⊕ (Role ⊕ (Σ r : Role, Fin r.leaves))

theorem card_tag : Fintype.card CellTag = 13 := by decide

def coordinates (G : Type) : Vertex G ≃ G ⊕ (G × G × CellTag) where
  toFun
    | elem a => .inl a
    | cell a b => .inr (a, b, .inl ())
    | port a b r => .inr (a, b, .inr (.inl r))
    | leaf a b r j => .inr (a, b, .inr (.inr ⟨r, j⟩))
  invFun
    | .inl a => elem a
    | .inr (a, b, .inl _) => cell a b
    | .inr (a, b, .inr (.inl r)) => port a b r
    | .inr (a, b, .inr (.inr ⟨r, j⟩)) => leaf a b r j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | ⟨a, b, _ | (r | ⟨r, j⟩)⟩ <;> rfl

instance (G : Type) [Fintype G] : Fintype (Vertex G) :=
  Fintype.ofEquiv _ (coordinates G).symm

theorem vertex_count (G : Type) [Fintype G] :
    Fintype.card (Vertex G) = Fintype.card G + 13 * Fintype.card G ^ 2 := by
  rw [Fintype.card_congr (coordinates G), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, card_tag, sq, ← Nat.mul_assoc, Nat.mul_comm _ 13]

variable {G : Type}

def target [Mul G] (a b : G) : Role → G
  | .first => a
  | .second => b
  | .product => a * b

/-- The roles are encoded by leaf counts alone. -/
def Adj [Mul G] : Vertex G → Vertex G → Prop
  | port a b r, elem c => target a b r = c
  | elem c, port a b r => target a b r = c
  | port a b _, cell x y => a = x ∧ b = y
  | cell x y, port a b _ => a = x ∧ b = y
  | port a b r, leaf x y s _ => a = x ∧ b = y ∧ r = s
  | leaf x y s _, port a b r => a = x ∧ b = y ∧ r = s
  | _, _ => False

def graph (G : Type) [Mul G] : SimpleGraph (Vertex G) where
  Adj := Adj
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem graph_adj [Mul G] (x y : Vertex G) : (graph G).Adj x y ↔ Adj x y := Iff.rfl

variable [Mul G]

theorem port_elem (a b : G) (r : Role) :
    (graph G).Adj (port a b r) (elem (target a b r)) := rfl

theorem cell_port (a b : G) (r : Role) :
    (graph G).Adj (cell a b) (port a b r) := ⟨rfl, rfl⟩

theorem port_leaf (a b : G) (r : Role) (j : Fin r.leaves) :
    (graph G).Adj (port a b r) (leaf a b r j) := ⟨rfl, rfl, rfl⟩

theorem elem_reachable (a b : G) : (graph G).Reachable (elem a) (elem b) :=
  (port_elem a b .first).reachable.symm.trans <|
    (cell_port a b .first).reachable.symm.trans <|
      (cell_port a b .second).reachable.trans (port_elem a b .second).reachable

theorem reaches_element (x : Vertex G) : ∃ a, (graph G).Reachable x (elem a) := by
  cases x with
  | elem a => exact ⟨a, .rfl⟩
  | cell a b => exact ⟨a, (cell_port a b .first).reachable.trans (port_elem a b .first).reachable⟩
  | port a b r => exact ⟨_, (port_elem a b r).reachable⟩
  | leaf a b r j =>
    exact ⟨_, (port_leaf a b r j).reachable.symm.trans (port_elem a b r).reachable⟩

theorem connected [Nonempty G] : (graph G).Connected := by
  let : Nonempty (Vertex G) := Nonempty.map elem (inferInstance : Nonempty G)
  refine ⟨?_⟩
  intro x y
  obtain ⟨a, ha⟩ := reaches_element x
  obtain ⟨b, hb⟩ := reaches_element y
  exact ha.trans ((elem_reachable a b).trans hb.symm)

end PersistentTrace.Port
