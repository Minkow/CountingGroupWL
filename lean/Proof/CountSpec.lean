module
public import Proof.CountMatrices

@[expose] public section

/-! A specification retains all row and column constraints, including
inconsistent demands on the same input. A row direction is represented by a
column vector, so the row test uses the transpose. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Matrix Module Submodule

abbrev Vec (K : Type) (d : ℕ) := Fin d → K

structure Spec (K ι : Type) (d : ℕ) where
  ok : Prop
  rows : ι → Set (Vec K d × Vec K d)
  cols : ι → Set (Vec K d × Vec K d)

namespace Spec
variable {K ι α : Type} {d : ℕ}

def conj (F : α → Spec K ι d) (s : Finset α) : Spec K ι d where
  ok := ∀ a ∈ s, (F a).ok
  rows i := ⋃ a ∈ s, (F a).rows i
  cols i := ⋃ a ∈ s, (F a).cols i

variable [Field K]

def Holds (M : Spec K ι d) (U : ι → Mat K d) : Prop :=
  M.ok ∧ (∀ i, ∀ p ∈ M.rows i, (U i)ᵀ *ᵥ p.1 = p.2) ∧
    (∀ i, ∀ p ∈ M.cols i, U i *ᵥ p.1 = p.2)

def rowSpan (M : Spec K ι d) (i : ι) : Submodule K (Vec K d) :=
  span K (Prod.fst '' M.rows i)

def colSpan (M : Spec K ι d) (i : ι) : Submodule K (Vec K d) :=
  span K (Prod.fst '' M.cols i)

def rho [Fintype ι] (M : Spec K ι d) : ℕ :=
  Finset.univ.sup fun i => finrank K (M.rowSpan i) + finrank K (M.colSpan i)

theorem dim_le_rho [Fintype ι] (M : Spec K ι d) (i : ι) :
    finrank K (M.rowSpan i) + finrank K (M.colSpan i) ≤ M.rho :=
  Finset.le_sup (f := fun j => finrank K (M.rowSpan j) + finrank K (M.colSpan j))
    (Finset.mem_univ i)

theorem rho_le [Fintype ι] (M : Spec K ι d) (b : ℕ) :
    M.rho ≤ b ↔ ∀ i, finrank K (M.rowSpan i) + finrank K (M.colSpan i) ≤ b := by
  simp [rho]

theorem holds_conj (F : α → Spec K ι d) (s : Finset α) (U : ι → Mat K d) :
    (conj F s).Holds U ↔ ∀ a ∈ s, (F a).Holds U := by
  constructor
  · rintro ⟨h, hr, hc⟩ a ha
    exact ⟨h a ha, fun i p hp => hr i p (Set.mem_iUnion₂.mpr ⟨a, ha, hp⟩),
      fun i p hp => hc i p (Set.mem_iUnion₂.mpr ⟨a, ha, hp⟩)⟩
  · intro h
    refine ⟨fun a ha => (h a ha).1, ?_, ?_⟩
    · intro i p hp
      obtain ⟨a, ha, hp'⟩ := Set.mem_iUnion₂.mp hp
      exact (h a ha).2.1 i p hp'
    · intro i p hp
      obtain ⟨a, ha, hp'⟩ := Set.mem_iUnion₂.mp hp
      exact (h a ha).2.2 i p hp'

end Spec
end PersistentTrace.Counting
