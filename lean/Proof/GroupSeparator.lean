module
public import Proof.GroupReconstruct

@[expose] public section

/-!
# A single property independent of the matrix tuple and the dimension

The only parameters of the test are the prime field, the fixed index
set of the subspace table and its distinguished block.  Neither the
matrix tuple nor the dimension of that block occurs in `tableTest`.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Recognition Matrix

variable {K t : Type} [Field K] [DecidableEq t] [Fintype t]

def fullName (b : t) : Name b := .inl 3
def tName (b : t) : Name b := .inr (.inl ((b,false),false))
def nameTag (b : t) (i : Name b) : ℕ := (numbering b i).val + 1

def tableTest (K : Type) [Field K] (b : t) (G : Type) [Group G] : Prop :=
  accepts K (nameTag b) (fullName b) (qName b) (tName b) G

variable {n : Type} [Fintype n] [DecidableEq n] (A : t → Matrix n n K)
    (b : t) (i : n) (η : K)

theorem gap_separates :
    gap (frame A b).U (label A b (single i i 1) η).dir (qName b) (tName b) ↔
      separates A b i η := by
  rw [gap_iff]
  exact ⟨fun ⟨g,⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨g,h₁,h₂,h₃,h₄⟩,
    fun ⟨g,h₁,h₂,h₃,h₄⟩ => ⟨g,⟨h₁,h₂,h₃⟩,h₄⟩⟩

theorem tableTest_iff [Finite K] [NeZero (2 : K)] (Y : Type)
    [AddCommGroup Y] [Module K Y] (hK : Form.NaturalScalars K) (hA : Data (delta A) cost) :
    tableTest K b (form A b Y (single i i 1) η).Point ↔ η = 0 := by
  classical
  let _ : Nonempty n := ⟨i⟩
  have hf : (frame A b).U (fullName b) = ⊤ := rfl
  exact (Frame.recognition (l := label A b (single i i 1) η) (Y := Y)
    hK hf (qName b) (tName b)).trans ((gap_separates A b i η).trans (separator_iff hA b i η))

theorem test_distinguishes [Finite K] [NeZero (2 : K)]
    (hK : Form.NaturalScalars K) (hA : Data (delta A) cost) :
    tableTest K b (form A b (Fin 0 → K) (single i i 1) 0).Point ∧
    ¬ tableTest K b (form A b (Fin 0 → K) (single i i 1) 1).Point :=
  ⟨(tableTest_iff A b i 0 _ hK hA).mpr rfl,
    fun h => one_ne_zero ((tableTest_iff A b i 1 _ hK hA).mp h)⟩

end PersistentTrace.Encoding.Pattern
