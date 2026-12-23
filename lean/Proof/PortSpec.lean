module
public import Proof.PortIso
public import Proof.CountSpec

@[expose] public section

/-! Each graph bit is a conjunction of at most two group bits with
constant shape and leaf checks. The original sets of column directions
are retained, including both occurrences when the indices coincide. -/

noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Counting Module Submodule
open scoped Classical

namespace Counting.Spec
variable {K ι α : Type} [Field K] {d : ℕ}

theorem rowSpan_conj_insert (F : α → Spec K ι d) (a : α) (s : Finset α) (i : ι) :
    (conj F (insert a s)).rowSpan i = (F a).rowSpan i ⊔ (conj F s).rowSpan i := by
  simp [conj, rowSpan, Set.image_union, span_union]

theorem colSpan_conj_insert (F : α → Spec K ι d) (a : α) (s : Finset α) (i : ι) :
    (conj F (insert a s)).colSpan i = (F a).colSpan i ⊔ (conj F s).colSpan i := by
  simp [conj, colSpan, Set.image_union, span_union]

theorem colSpan_le_conj (F : α → Spec K ι d) {s : Finset α} {a : α} (ha : a ∈ s) (i : ι) :
    (F a).colSpan i ≤ (conj F s).colSpan i := by
  apply span_mono
  exact Set.image_mono (fun _ hp => Set.mem_iUnion₂.mpr ⟨a, ha, hp⟩)

theorem rho_conj_le [Fintype ι] (F : α → Spec K ι d) {b : ℕ}
    (hF : ∀ a, (F a).rho ≤ b) (s : Finset α) : (conj F s).rho ≤ s.card * b := by
  induction s using Finset.induction_on with
  | empty =>
    rw [rho_le]
    intro i
    have hr : (conj F ∅).rows i = ∅ := by ext; simp [conj]
    have hc : (conj F ∅).cols i = ∅ := by ext; simp [conj]
    rw [rowSpan, colSpan, hr, hc]
    simp
  | @insert a s ha ih =>
    rw [rho_le, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
    intro i
    rw [rowSpan_conj_insert, colSpan_conj_insert]
    have hr := finrank_sup_add_finrank_inf_eq ((F a).rowSpan i) ((conj F s).rowSpan i)
    have hc := finrank_sup_add_finrank_inf_eq ((F a).colSpan i) ((conj F s).colSpan i)
    have h1 := ((F a).dim_le_rho i).trans (hF a)
    have h2 := ((conj F s).dim_le_rho i).trans ih
    omega

end Counting.Spec

namespace Port
open Vertex
variable {G H K ι : Type} {d : ℕ}

/-- All checks which cost no observations. -/
def shape : Vertex G × Vertex H → Prop
  | (elem _, elem _) => True
  | (cell _ _, cell _ _) => True
  | (port _ _ r, port _ _ s) => r = s
  | (leaf _ _ r j, leaf _ _ s k) => r = s ∧ HEq j k
  | _ => False

def indices : Vertex G × Vertex H → Finset (G × H)
  | (elem a, elem c) => {(a,c)}
  | (cell a b, cell c d) => {(a,c), (b,d)}
  | (port a b _, port c d _) => {(a,c), (b,d)}
  | (leaf a b _ _, leaf c d _ _) => {(a,c), (b,d)}
  | _ => ∅

theorem indices_card (x : Vertex G × Vertex H) : (indices x).card ≤ 2 := by
  obtain ⟨x,y⟩ := x
  cases x <;> cases y <;> simp [indices]
  all_goals exact Finset.card_le_two

theorem lift_iff (f : G ≃ H) (x : Vertex G × Vertex H) :
    lift f x.1 = x.2 ↔ shape x ∧ ∀ y ∈ indices x, f y.1 = y.2 := by
  obtain ⟨x,y⟩ := x
  cases x <;> cases y <;> simp [lift_apply, change, shape, indices, and_assoc, and_left_comm, and_comm]

def assign (F : G × H → Spec K ι d) (x : Vertex G × Vertex H) : Spec K ι d :=
  { Spec.conj F (indices x) with ok := shape x ∧ (Spec.conj F (indices x)).ok }

variable [Field K]

theorem assign_iff (F : G × H → Spec K ι d) (x : Vertex G × Vertex H) (U : ι → Mat K d) :
    (assign F x).Holds U ↔ shape x ∧ ∀ y ∈ indices x, (F y).Holds U := by
  rw [← Spec.holds_conj]
  exact and_assoc

theorem assign_holds (F : G × H → Spec K ι d) (U : ι → Mat K d) (f : G ≃ H)
    (hf : ∀ x : G × H, f x.1 = x.2 ↔ (F x).Holds U) (x : Vertex G × Vertex H) :
    lift f x.1 = x.2 ↔ (assign F x).Holds U := by
  simp only [lift_iff, assign_iff, hf]

theorem assign_read (F : G × H → Spec K ι d) {x : Vertex G × Vertex H} {y : G × H}
    {U : ι → Mat K d} (hy : y ∈ indices x) (hx : (assign F x).Holds U) : (F y).Holds U :=
  ((assign_iff F x U).mp hx).2 y hy

theorem assign_colSpan (F : G × H → Spec K ι d) {x : Vertex G × Vertex H} {y : G × H}
    (hy : y ∈ indices x) (i : ι) : (F y).colSpan i ≤ (assign F x).colSpan i :=
  Spec.colSpan_le_conj F hy i

theorem assign_rho [Fintype ι] (F : G × H → Spec K ι d) {b : ℕ} (hF : ∀ x, (F x).rho ≤ b)
    (x : Vertex G × Vertex H) : (assign F x).rho ≤ 2 * b :=
  (Spec.rho_conj_le F hF (indices x)).trans (Nat.mul_le_mul_right _ (indices_card x))

section Adjacency
variable [Group G] [Group H]

private theorem edge_of_tests (f : G ≃ H) (a b c : G) (r : Role)
    (ht : a * b = c ↔ f a * f b = f c) :
    target a b r = c ↔ target (f a) (f b) r = f c := by
  cases r with
  | first | second => simp [target]
  | product => exact ht

/-- Only a triple of assignments already present in the two vertices
is needed. The premise allows equality cases and nonedge constraints. -/
theorem adj_of_tests (f : G ≃ H) (x y : Vertex G × Vertex H)
    (hx : lift f x.1 = x.2) (hy : lift f y.1 = y.2)
    (h : ∀ a ∈ indices x ∪ indices y, ∀ b ∈ indices x ∪ indices y,
      ∀ c ∈ indices x ∪ indices y, a.1 * b.1 = c.1 ↔ a.2 * b.2 = c.2) :
    (graph G).Adj x.1 y.1 ↔ (graph H).Adj x.2 y.2 := by
  obtain ⟨x, x'⟩ := x
  obtain ⟨y, y'⟩ := y
  change lift f x = x' at hx
  change lift f y = y' at hy
  subst x' y'
  cases x <;> cases y <;> simp [graph_adj, lift_apply, change, Adj]
  · rename_i c a b r
    exact edge_of_tests f a b c r (h (a, f a) (by simp [indices, lift_apply, change])
      (b, f b) (by simp [indices, lift_apply, change])
      (c, f c) (by simp [indices, lift_apply, change]))
  · rename_i a b r c
    exact edge_of_tests f a b c r (h (a, f a) (by simp [indices, lift_apply, change])
      (b, f b) (by simp [indices, lift_apply, change])
      (c, f c) (by simp [indices, lift_apply, change]))

end Adjacency
end Port
end PersistentTrace
