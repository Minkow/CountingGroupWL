module
public import Proof.Marked
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

@[expose] public section

/-! Latin square graphs. A line is given by a role and its coordinate.
We record the inverse product, so the product of the three coordinates
is one and the three roles admit cyclic symmetry. -/
noncomputable section
namespace PersistentTrace.Latin
set_option autoImplicit false
open SimpleGraph
open scoped Classical

inductive Role | row | col | sym deriving DecidableEq
open Role
instance : Fintype Role := ⟨{row, col, sym}, by intro r; cases r <;> simp⟩
@[simp] theorem role_card : Fintype.card Role = 3 := by decide
@[simp] theorem role_sum (f : Role → ℕ) :
    ∑ r, f r = f row + f col + f sym := by
  change ∑ r ∈ ({row, col, sym} : Finset Role), f r = _
  simp [Nat.add_assoc]

abbrev Cell (G : Type) := G × G
variable {G H : Type} [Group G] [Group H]

def label : Role → Cell G → G
  | row, x => x.1
  | col, x => x.2
  | sym, x => (x.1 * x.2)⁻¹

def graph (G : Type) [Group G] : SimpleGraph (Cell G) where
  Adj x y := x ≠ y ∧ ∃ i, label i x = label i y
  symm := by constructor; rintro x y ⟨h, i, e⟩; exact ⟨h.symm, i, e.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_iff (x y : Cell G) : (graph G).Adj x y ↔
    x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ x.1*x.2 = y.1*y.2) := by
  constructor
  · rintro ⟨h, i, e⟩
    refine ⟨h, ?_⟩
    cases i with
    | row => exact .inl e
    | col => exact .inr (.inl e)
    | sym => exact .inr (.inr (inv_injective e))
  · rintro ⟨h, e|e|e⟩
    · exact ⟨h, row, e⟩
    · exact ⟨h, col, e⟩
    · exact ⟨h, sym, congrArg Inv.inv e⟩

/-- Reading any two different roles is a coordinate system. -/
theorem coordinates_bijective (i j : Role) (h : i ≠ j) :
    Function.Bijective (fun x : Cell G => (label i x, label j x)) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    cases i <;> cases j <;> simp_all [label, -mul_inv_rev] <;> obtain ⟨u, v⟩ := e <;> subst_vars <;> simp_all
  · rintro ⟨a,b⟩
    cases i <;> cases j
    · contradiction
    · exact ⟨(a,b), rfl⟩
    · exact ⟨(a,a⁻¹*b⁻¹), by simp [label]⟩
    · exact ⟨(b,a), rfl⟩
    · contradiction
    · exact ⟨(b⁻¹*a⁻¹,a), by simp [label]⟩
    · exact ⟨(b,b⁻¹*a⁻¹), by simp [label]⟩
    · exact ⟨(a⁻¹*b⁻¹,b), by simp [label]⟩
    · contradiction

def coordinates (G : Type) [Group G] (i j : Role) (h : i ≠ j) : Cell G ≃ G × G :=
  Equiv.ofBijective _ (coordinates_bijective i j h)

theorem unique_role {x y : Cell G} (h : x ≠ y) {i j : Role}
    (hi : label i x = label i y) (hj : label j x = label j y) : i = j := by
  by_contra ne
  exact h ((coordinates G i j ne).injective (Prod.ext hi hj))

theorem lines_meet {i j : Role} (h : i ≠ j) (a b : G) :
    ∃! x : Cell G, label i x = a ∧ label j x = b := by
  obtain ⟨x, hx⟩ := (coordinates G i j h).surjective (a,b)
  exact ⟨x, ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩,
    fun y hy => (coordinates G i j h).injective ((Prod.ext hy.1 hy.2).trans hx.symm)⟩

theorem other (i : Role) : ∃ j : Role, i ≠ j := by cases i <;> decide

def line (i : Role) (a : G) := {x : Cell G | label i x = a}

def lineEquiv (i : Role) (a : G) : line i a ≃ G := by
  let j := (other i).choose
  have h : i ≠ j := (other i).choose_spec
  apply Equiv.ofBijective (fun x => label j x.val)
  constructor
  · intro x y e
    exact Subtype.ext ((coordinates G i j h).injective
      (Prod.ext (x.property.trans y.property.symm) e))
  · intro b
    obtain ⟨x, hx, _⟩ := lines_meet h a b
    exact ⟨⟨x, hx.1⟩, hx.2⟩

end PersistentTrace.Latin
