module
public import Proof.PortGram
public import Proof.GroupWitnessCostTree

@[expose] public section

/-!
# The basis witnesses in the private-axis rank test

Rows fix the lifted basis in the source, columns fix it in the target.
The unpruned leaves count partner assignments, including partners whose
coincidence would already allow a column or row conflict to close them.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
open Encoding Module
open scoped Classical

variable {K I X D : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] (F : Frame K I X)

abbrev Index (i : I) := Fin (finrank K (Plane K (F.tag i)))

theorem index_card (i : I) : Fintype.card (Index F i) = 2 * F.tag i := by
  simp only [Index,Plane,finrank_prod,finrank_pi,Fintype.card_fin,two_mul]

theorem partners (i : I) (B : Type) [Fintype B] :
    Fintype.card (Index F i → B) = Fintype.card B ^ (2 * F.tag i) := by
  rw [Fintype.card_fun,index_card]

variable [DecidableEq I] (Y : Type) [AddCommGroup Y] [Module K Y] (l : Label K X D) (i : I)

def witness (k : Index F i) : F.G Y l :=
  tagPoint F Y l i (finBasis K (Plane K (F.tag i)) k)

theorem witness_injective : Function.Injective (witness F Y l i) := by
  intro k t h
  apply (finBasis K (Plane K (F.tag i))).injective
  simpa [witness, tagPoint, Frame.atH] using congrArg (fun a : F.G Y l => a.x.2.2 i) h

theorem witness_ne_axis (k : Index F i) (r : K) :
    witness F Y l i k ≠ axisPoint F Y l i r := by
  intro h
  apply (finBasis K (Plane K (F.tag i))).ne_zero k
  simpa [witness,tagPoint,Frame.atH,axisPoint,Form.central]
    using congrArg (fun a : F.G Y l => a.x.2.2 i) h

theorem fixed_card :
    (Finset.univ.image (witness F Y l i)).card = 2 * F.tag i := by
  rw [Finset.card_image_of_injective _ (witness_injective F Y l i),
    Finset.card_univ,index_card]

variable (r : K) {B : Type} (z : B)

def up (u : Index F i → B) : Finset (F.G Y l × B) :=
  {(axisPoint F Y l i r,z)} ∪ Finset.univ.image (fun k => (witness F Y l i k,u k))

def down (u : Index F i → B) : Finset (B × F.G Y l) :=
  {(z,axisPoint F Y l i r)} ∪ Finset.univ.image (fun k => (u k,witness F Y l i k))

theorem flip_up (u : Index F i → B) :
    flip (up F Y l i r z u) = down F Y l i r z u := by
  simp [flip,up,down,Finset.image_image,Function.comp_def]

theorem up_mem (u : Index F i → B) (k : Index F i) :
    (witness F Y l i k,u k) ∈ up F Y l i r z u :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)

theorem up_card (u : Index F i → B) :
    (up F Y l i r z u).card = 1 + 2 * F.tag i := by
  have hi : Function.Injective (fun k => (witness F Y l i k, u k)) :=
    fun _ _ h => witness_injective F Y l i (congrArg Prod.fst h)
  unfold up
  rw [Finset.singleton_union,Finset.card_insert_of_notMem,Finset.card_image_of_injective _ hi,
    Finset.card_univ,index_card,Nat.add_comm]
  intro h
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
  exact witness_ne_axis F Y l i k r (congrArg Prod.fst hk)

theorem down_card (u : Index F i → B) :
    (down F Y l i r z u).card = 1 + 2 * F.tag i := by
  rw [← flip_up,flip,Finset.card_image_of_injective _ Prod.swap_injective,up_card]

theorem up_injective : Function.Injective (up F Y l i r z) := by
  intro u v e
  funext k
  have h := up_mem F Y l i r z u k
  rw [e] at h
  rcases Finset.mem_union.mp h with h | h
  · exact (witness_ne_axis F Y l i k r (congrArg Prod.fst (Finset.mem_singleton.mp h))).elim
  · obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
    have : t = k := witness_injective F Y l i (congrArg Prod.fst ht)
    subst t
    exact (congrArg Prod.snd ht).symm

theorem down_injective : Function.Injective (down F Y l i r z) := by
  intro u v e
  apply up_injective F Y l i r z
  rw [← flip_up,← flip_up] at e
  simpa using congrArg flip e

theorem distinct_leaves [Fintype B] :
    (Finset.univ.image (up F Y l i r z)).card = Fintype.card B ^ (2 * F.tag i) ∧
    (Finset.univ.image (down F Y l i r z)).card = Fintype.card B ^ (2 * F.tag i) := by
  rw [Finset.card_image_of_injective _ (up_injective F Y l i r z),
    Finset.card_image_of_injective _ (down_injective F Y l i r z),Finset.card_univ,partners]
  exact ⟨rfl,rfl⟩

abbrev Rows (w : ℕ) :=
  Tree (fun k (b : B) => (witness F Y l i k,b)) w (fun a => a ∈ Set.range (up F Y l i r z))
    Finset.univ {(axisPoint F Y l i r,z)}

abbrev Columns (w : ℕ) :=
  Tree (fun k (b : B) => (b,witness F Y l i k)) w (fun a => a ∈ Set.range (down F Y l i r z))
    Finset.univ {(z,axisPoint F Y l i r)}

theorem rows [Nonempty B] {w : ℕ} (hd : 1 + 2 * F.tag i ≤ w) :
    Nonempty (Rows F Y l i r z w) :=
  Tree.build (by rw [Finset.card_singleton,Finset.card_univ,index_card]; exact hd)
    (fun u => ⟨u,rfl⟩)

theorem columns [Nonempty B] {w : ℕ} (hd : 1 + 2 * F.tag i ≤ w) :
    Nonempty (Columns F Y l i r z w) :=
  Tree.build (by rw [Finset.card_singleton,Finset.card_univ,index_card]; exact hd)
    (fun u => ⟨u,rfl⟩)

end PersistentTrace.Tests.GramSearch
