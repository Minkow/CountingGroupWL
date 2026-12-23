module
public import Proof.PortTests

/-! The graph lifts every set bijection on group elements. One product
condition at a third port suffices to preserve its incidence. In the other
direction every uncoloured graph isomorphism recovers a group isomorphism. -/

@[expose] public section
namespace PersistentTrace.Port
set_option autoImplicit false
open Vertex SimpleGraph
open scoped Classical

variable {G H : Type}

def change (f : G → H) : Vertex G → Vertex H
  | elem a => elem (f a)
  | cell a b => cell (f a) (f b)
  | port a b r => port (f a) (f b) r
  | leaf a b r j => leaf (f a) (f b) r j

def lift (f : G ≃ H) : Vertex G ≃ Vertex H where
  toFun := change f
  invFun := change f.symm
  left_inv x := by cases x <;> simp [change]
  right_inv x := by cases x <;> simp [change]

theorem lift_apply (f : G ≃ H) (x : Vertex G) : lift f x = change f x := rfl

variable [Group G] [Group H]

/-- At a product port only the two indices of the cell matter. -/
def Local (f : G ≃ H) : Vertex G → Prop
  | port a b .product => f (a * b) = f a * f b
  | _ => True

theorem local_target (f : G ≃ H) (a b : G) (r : Role)
    (h : Local f (port a b r)) : target (f a) (f b) r = f (target a b r) := by
  cases r with
  | first | second => rfl
  | product => exact Eq.symm h

/-- This is an equivalence for both edges and nonedges. -/
theorem local_adj (f : G ≃ H) {x y : Vertex G} (hx : Local f x) (hy : Local f y) :
    (graph H).Adj (lift f x) (lift f y) ↔ (graph G).Adj x y := by
  cases x <;> cases y <;>
    simp [graph_adj, lift_apply, change, Adj]
  · rw [local_target _ _ _ _ hy, Equiv.apply_eq_iff_eq]
  · rw [local_target _ _ _ _ hx, Equiv.apply_eq_iff_eq]

/-- The only possible discrepancy involves an incorrectly evaluated product. -/
theorem conflict (f : G ≃ H) {x y : Vertex G}
    (h : ¬ ((graph H).Adj (lift f x) (lift f y) ↔ (graph G).Adj x y)) :
    ∃ a b : G, (x = port a b .product ∨ y = port a b .product) ∧ f (a * b) ≠ f a * f b := by
  by_contra! hn
  apply h
  apply local_adj
  · cases x with
    | port a b r =>
      cases r with
      | product => exact hn a b (Or.inl rfl)
      | _ => trivial
    | _ => trivial
  · cases y with
    | port a b r =>
      cases r with
      | product => exact hn a b (Or.inr rfl)
      | _ => trivial
    | _ => trivial

theorem local_of_iso (f : G ≃* H) (x : Vertex G) : Local f.toEquiv x := by
  cases x with
  | port a b r =>
    cases r with
    | product => exact map_mul f a b
    | _ => trivial
  | _ => trivial

def liftIso (f : G ≃* H) : graph G ≃g graph H where
  toEquiv := lift f.toEquiv
  map_rel_iff' := local_adj _ (local_of_iso f _) (local_of_iso f _)

variable [Fintype G] [Fintype H]

theorem image_elem (hg : 2 < Fintype.card G) (hh : 2 < Fintype.card H)
    (e : graph G ≃g graph H) (a : G) : ∃ b, e (elem a) = elem b := by
  apply (elem_iff hh _).mp
  rw [e.degree_eq, degree_elem]
  omega

theorem recover (hg : 2 < Fintype.card G) (hh : 2 < Fintype.card H)
    (e : graph G ≃g graph H) : ∃ f : G ≃* H, ∀ a, e (elem a) = elem (f a) := by
  choose f hf using image_elem hg hh e
  have hinj : Function.Injective f := by
    intro a b he
    have h : e (elem a) = e (elem b) := by rw [hf, hf, he]
    exact Vertex.elem.inj (e.injective h)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨a, ha⟩ := image_elem hh hg e.symm c
    refine ⟨a, Vertex.elem.inj ?_⟩
    rw [← hf, ← ha]
    exact e.apply_symm_apply _
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    have ht := cell_test hh (e (cell a b)) (fun r => e (port a b r))
      (fun r => f (target a b r)) (by rw [e.degree_eq, degree_cell])
      (fun r => by rw [e.degree_eq, degree_port])
      (fun r => e.map_adj_iff.mpr (cell_port a b r))
      (fun r => by rw [← hf]; exact e.map_adj_iff.mpr (port_elem a b r))
    exact ht.2.symm
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hmul⟩, hf⟩

theorem iso_iff (hg : 2 < Fintype.card G) (hh : 2 < Fintype.card H) :
    Nonempty (graph G ≃g graph H) ↔ Nonempty (G ≃* H) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, _⟩ := recover hg hh e
    exact ⟨f⟩
  · rintro ⟨f⟩
    exact ⟨liftIso f⟩

end PersistentTrace.Port
