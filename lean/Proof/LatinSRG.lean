module
public import Proof.Latin

@[expose] public section

/-! Strong regularity by counting products of line incidences. -/
noncomputable section
namespace PersistentTrace.Latin
set_option autoImplicit false
open SimpleGraph Role
open scoped Classical
variable {G : Type} [Group G]

def entry (i : Role) (x z : Cell G) : ℕ := if label i z = label i x then 1 else 0
def hits (x z : Cell G) : ℕ := ∑ i, entry i x z
def edge (x z : Cell G) : ℕ := if (graph G).Adj x z then 1 else 0

theorem edge_comm (x y : Cell G) : edge x y = edge y x := by
  simp only [edge, (graph G).adj_comm (v := x)]

theorem hits_eq (x z : Cell G) : hits x z = edge x z + if z = x then 3 else 0 := by
  by_cases h : x = z
  · subst z; simp [hits, entry, edge]
  rw [ite_eq_right (Ne.symm h), add_zero]
  by_cases e : (graph G).Adj x z
  · rw [edge, ite_eq_left e]
    obtain ⟨i, hi⟩ := e.2
    unfold hits
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [entry, hi]
    · intro j _ hj
      exact ite_eq_right (fun hj' => hj (unique_role h (Eq.symm hj') hi))
  · rw [edge, ite_eq_right e]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => e ⟨h, i, Eq.symm hi⟩

variable [Fintype G]

theorem sum_entry (i : Role) (x : Cell G) :
    ∑ z, entry i x z = Fintype.card G := by
  have e := Fintype.card_congr (lineEquiv i (label i x))
  change Fintype.card {z : Cell G // label i z = label i x} = _ at e
  rw [Fintype.card_subtype] at e
  simpa [entry, Finset.sum_boole] using e

theorem entry_product (i j : Role) (x y : Cell G) :
    ∑ z, entry i x z * entry j y z =
      if i = j then entry i x y * Fintype.card G else 1 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← sum_entry i x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold entry
    split_ifs <;> grind
  · rw [ite_eq_right hij]
    obtain ⟨z, ⟨h₁, h₂⟩, hu⟩ := lines_meet hij (label i x) (label j y)
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [entry, h₁, h₂]
    · intro w _ hw
      unfold entry
      split_ifs with h₃ h₄ <;> try simp
      exact (hw (hu w ⟨h₃,h₄⟩)).elim

theorem hits_product (x y : Cell G) :
    ∑ z, hits x z * hits y z = hits x y * Fintype.card G + 6 := by
  unfold hits
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  simp only [entry_product]
  simp [role_sum]
  omega

theorem sum_edge (x : Cell G) : ∑ z, edge x z = 3 * (Fintype.card G - 1) := by
  have h : ∑ z, hits x z = 3 * Fintype.card G := by
    unfold hits
    rw [Finset.sum_comm]
    simp only [sum_entry, Finset.sum_const, Finset.card_univ, role_card, smul_eq_mul]
  simp_rw [hits_eq, Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  omega

theorem edge_product {x y : Cell G} (h : x ≠ y) :
    ∑ z, edge x z * edge y z = if (graph G).Adj x y then Fintype.card G else 6 := by
  have he := hits_product x y
  have term (z : Cell G) :
      hits x z * hits y z = edge x z * edge y z +
        (if z = x then 3 * edge y z else 0) + (if z = y then 3 * edge x z else 0) := by
    rw [hits_eq, hits_eq]
    by_cases h1 : z = x
    · subst z; simp [h, add_mul]
    · by_cases h2 : z = y
      · simp [h2, h.symm, mul_add, mul_comm]
      · simp [h1, h2]
  simp_rw [term, Finset.sum_add_distrib] at he
  rw [hits_eq, ite_eq_right (Ne.symm h), add_zero, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ x), ite_eq_left (Finset.mem_univ y), edge_comm y x] at he
  split <;> rename_i hxy
  · rw [show edge x y = 1 by simp [edge, hxy], one_mul] at he
    omega
  · rw [show edge x y = 0 by simp [edge, hxy], zero_mul] at he
    omega

theorem strongly_regular :
    (graph G).IsSRGWith ((Fintype.card G)^2) (3 * (Fintype.card G - 1)) (Fintype.card G) 6 := by
  have common (x y : Cell G) : Fintype.card ((graph G).commonNeighbors x y) =
      ∑ z, edge x z * edge y z := by
    change Fintype.card {z // z ∈ (graph G).commonNeighbors x y} = _
    rw [Fintype.card_subtype]
    simp only [edge, ite_mul, one_mul, zero_mul, ← ite_and, Finset.sum_boole, Nat.cast_id]
    congr 1
  constructor
  · simp [Cell, sq]
  · intro x
    rw [← sum_edge x, ← card_neighborFinset_eq_degree, neighborFinset, Set.toFinset_card]
    change Fintype.card {z // z ∈ (graph G).neighborSet x} = _
    rw [Fintype.card_subtype]
    simp [edge, Finset.sum_boole]
  · intro x y e
    rw [common, edge_product e.1, ite_eq_left e]
  · intro x y h e
    rw [common, edge_product h, ite_eq_right e]

end PersistentTrace.Latin
