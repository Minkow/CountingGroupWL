module
public import Proof.Agenda
public import Proof.Families
public import Proof.FourierLayers

@[expose] public section

/-! End-to-end dynamic Boolean upper bounds for the three families.
The guard can change the residue field, but not the coefficient field
or the input order. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Encoding Pattern Synch Family Fourier Tests Counting
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [Fintype t]
    [DecidableEq n] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)
    [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]

omit [Fintype (Table A b i 1)] in
theorem class_agenda (hp : 2 < p) (ha : Data (delta A) cost) :
    Agenda (Table A b i 0) (Table A b i 1) (room p) (certBudget t) := by
  let _ := two_ne_zero p hp
  left
  apply obstruction_of_row (K := ZMod p) (x := MonoidHom.id _)
    (L := Module.Dual (ZMod p) (Ambient (ZMod p) n t))
  · rw [ZMod.card]
  · exact ⟨Function.Embedding.refl _⟩
  exact class_row A b i (Form.naturalScalars_zmod p) ha le_rfl

/-- Arbitrary prime p, arbitrary prescribed bit order, on the ordinary table. -/
theorem class_program (hp : 2 < p) (ha : Data (delta A) cost) (F : Type) [Field F] :
    Short F (TableBad (A := Table A b i 0) (B := Table A b i 1)) p (certBudget t) :=
  table_short F (by unfold certBudget; omega) (class_agenda A b i hp ha)

end

section
variable {n t : Type} [Fintype n] [Fintype t] [DecidableEq n] [DecidableEq t]
    (A : t → Matrix n n (ZMod 7)) (B : t → Matrix n n (ZMod 13))
    (b : t) (i j : n)
local notation "L₁" => layer A b i
local notation "L₂" => layer B b j
local notation "G₀" => Source L₁ L₂
local notation "G₁" => Target L₁ L₂
variable [Fintype (Source (layer A b i) (layer B b j))]
    [Fintype (Target (layer A b i) (layer B b j))]

omit [Fintype (Target (layer A b i) (layer B b j))] in
theorem pair_agenda (ha : Data (delta A) cost) (hb : Data (delta B) cost) :
    Agenda G₀ G₁ (room 13) (1 + certBudget t) := by
  let e := sourceEmbedding₇ A B b i j
  let f := sourceEmbedding₁₃ A B b i j
  let _ : Finite (guarded A b i 0) := Finite.of_injective e e.injective
  let _ : Finite (guarded B b j 0) := Finite.of_injective f f.injective
  right
  refine ⟨generator L₁ L₂, fun y => ?_⟩
  rcases pair_rows A B b i j ha hb le_rfl y with ex|⟨x,hx⟩|⟨x,hx⟩
  · exact .inl ex
  · exact .inr (obstruction_of_row (by rw [ZMod.card]; decide) ⟨e⟩ hx)
  · exact .inr (obstruction_of_row (by rw [ZMod.card]) ⟨f⟩ hx)

/-- Both guarded choices are compiled in the very same proof field. -/
theorem pair_programs (ha : Data (delta A) cost) (hb : Data (delta B) cost)
    (hc : Fintype.card G₀ = Fintype.card G₁) (hg : 2 < Fintype.card G₀)
    (F : Type) [Field F] :
    Short F (TableBad (A := G₀) (B := G₁)) 13 (1 + certBudget t) ∧
    Short F (Port.Forbidden G₀ G₁) 13 (1 + certBudget t) := by
  have a := pair_agenda A B b i j ha hb
  exact ⟨table_short F (by unfold certBudget; omega) a,
    graph_short F (by unfold certBudget; omega) a hc hg⟩

end
end PersistentTrace.RO
