module
public import Proof.LogicTranslateGame

@[expose] public section

/-! The finite-variable translation over finite groups with the ternary
multiplication relation. The construction is semantic and uses the same
fixed bound on every input cardinality, even for mixed tuple counting. -/
noncomputable section
namespace PersistentTrace.Logic
open scoped Classical
set_option autoImplicit false

variable {m n : ℕ} {G H : Type} [Group G] [Group H]
namespace Translation

/-- The original preservation theorem now applies whenever two pointed
finite groups have the same type at the enlarged variable bound. -/
theorem trueOn_iff [Finite G] [Finite H] (φ : Formula m n)
    {x : Fin (φ.budget + 3) → G} {y : Fin (φ.budget + 3) → H}
    (h : profile x = profile y) : φ.trueOn G ↔ φ.trueOn H := by
  obtain ⟨e,_⟩ := rebind h ⟨0,by omega⟩
  exact φ.equivalent (strategy h) le_rfl (Nat.card_congr e)

def Pointed.satisfies {k : ℕ} (s : Pointed k) (φ : Formula m n) : Prop :=
  let _ := s.algebra
  φ.trueOn (Fin s.size)

theorem pointed_iff [Finite G] (φ : Formula m n)
    (s : Pointed (φ.budget + 3)) (x : Fin (φ.budget + 3) → G)
    (h : profile x = s.typeOf) : φ.trueOn G ↔ s.satisfies φ := by
  let _ := s.algebra
  exact trueOn_iff φ (y := s.point) h

end Translation
open Translation

/-- Exclude the counting types of all pointed finite countermodels. The
index type is small and all formula choices are made before the input
group is supplied. -/
def Formula.toCounting (φ : Formula m n) : CountingFormula (φ.budget + 3) :=
  .conj {s : Pointed (φ.budget + 3) // ¬ s.satisfies φ}
    (fun s => .neg (characteristic s.val.typeOf))

/-- The translation has the same truth value at *each* initial assignment.
In particular the extra registers never supply parameters to the sentence. -/
theorem Formula.toCounting_holds [Finite G] (φ : Formula m n)
    (x : Fin (φ.budget + 3) → G) :
    CountingFormula.holds G φ.toCounting x ↔ φ.trueOn G := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨s,hs⟩ := represented x
    have a : ¬ s.satisfies φ := mt (pointed_iff φ s x hs.symm).mpr hn
    exact h ⟨s,a⟩ ((characteristic_iff s.typeOf x).mpr hs.symm)
  · intro h s a
    have ht := (characteristic_iff s.val.typeOf x).mp a
    exact s.property ((pointed_iff φ s.val x ht).mp h)

/-- A single infinitary counting sentence works at all finite orders. -/
theorem Formula.toCounting_correct (φ : Formula m n) (G : Type) [Group G] [Finite G] :
    φ.trueOn G ↔ φ.toCounting.trueOn G :=
  ⟨fun h x => (φ.toCounting_holds x).mpr h,
    fun h => (φ.toCounting_holds (fun _ => (1 : G))).mp (h _)⟩

/-- Explicitly displays the variable and sentence quantifiers before the
input structure. The statement uses the paper's multiplication signature. -/
theorem finite_variable_translation (φ : Formula m n) :
    ∃ (k : ℕ) (ψ : CountingFormula k), ∀ (G : Type) [Group G] [Finite G],
      φ.trueOn G ↔ ψ.trueOn G :=
  ⟨φ.budget + 3, φ.toCounting, φ.toCounting_correct⟩

open scoped commutatorElement

/-- The route via infinitary counting gives the paper's full class-two
statement. Neither equality of the center with the derived group nor the
balance inequalities are imposed on the input class. -/
theorem no_fpc_via_translation (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ¬ ∃ (m n : ℕ) (φ : Formula m n), ∀ (G : Type) [Group G] [Fintype G],
      (∀ x : G, x^p = 1) → commutator G ≤ Subgroup.center G →
      (∃ x y : G, ⁅x,y⁆ ≠ 1) → (φ.trueOn G ↔ property p G) := by
  rintro ⟨m,n,φ,h⟩
  obtain ⟨k,ψ,e⟩ := finite_variable_translation φ
  refine no_infinitary_counting p hp ⟨k,ψ,?_⟩
  intro G _ _ c _
  exact (e G).symm.trans (h G c.1 c.2.1.le c.2.2)

end PersistentTrace.Logic
