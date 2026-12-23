module
public import Proof.GroupCharts
public import Proof.GroupRow
public import Proof.PortCertified
public import Proof.PortChart

@[expose] public section

/-!
# Certified rows on the original table bits

The source table in the extension system can be an injected copy of
a guarded subgroup. At most one extra assignment is retained when the
prime is determined by the quotient generator.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Tests Synch Module Matrix Fourier
open scoped Classical

def certBudget (t : Type) [Fintype t] := 1 + 2 * (11 * Fintype.card t + 3)
variable {n t : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]

section One
variable {K Y G₀ H₀ : Type} [Field K] [NeZero (2 : K)] [AddCommGroup Y] [Module K Y]
    [Group G₀] [Group H₀]
    (A : t → Matrix n n K) (b : t) (i : n)
    {x : (form A b Y (Matrix.single i i 1) 0).Point →* G₀}
    {y : (form A b Y (Matrix.single i i 1) 1).Point →* H₀}
    {D : ℕ} {g : Finset (G₀ × H₀)}

theorem certified_row (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (h : Guarded x y D g) (hd : g.card + certBudget t ≤ D) :
    Nonempty (CertifiedRow K (Dual K (Ambient K n t)) x D g) := by
  let _ : Nonempty n := ⟨i⟩
  apply row_of_exclusion A b i hK hA h hd
  intro a z hz
  exact frame_exclusion hK (by unfold certBudget; omega)
    (fun j => Nat.add_le_add_left (Nat.mul_le_mul_left 2 (tag_bound A b j)) 1) hz

theorem class_row (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (hd : certBudget t ≤ D) :
    Nonempty (CertifiedRow K (Dual K (Ambient K n t))
      (MonoidHom.id (G (Fin 0 → K) A b (single i i 1) 0)) D
      (∅ : Finset (G (Fin 0 → K) A b (single i i 1) 0 × G (Fin 0 → K) A b (single i i 1) 1))) :=
  certified_row A b i hK hA (identity_guard _ _ _) (by simpa using hd)

theorem chart_row {p r : ℕ} {u : G₀} {v : H₀}
    (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (c : Chart p r u (guarded A b i 0)) (d : Chart p r v (guarded A b i 1))
    (hd : 1 + certBudget t ≤ D) :
    Nonempty (CertifiedRow K (Dual K (Ambient K n t)) c.emb D {(u,v)}) :=
  certified_row A b i hK hA (Tests.guarded_charts c d (by unfold certBudget at hd; omega))
    (by simpa using hd)

theorem charts_rows {p r : ℕ} {u : G₀} {v : H₀}
    (hK : Form.NaturalScalars K) (hA : Data (delta A) cost) (hd : 1 + certBudget t ≤ D)
    (c : Nonempty (Chart p r u (guarded A b i 0)) ∧ Nonempty (Chart p r v (guarded A b i 1))) :
    ∃ x : guarded A b i 0 →* G₀, Nonempty (CertifiedRow K (Dual K (Ambient K n t)) x D {(u,v)}) := by
  obtain ⟨e⟩ := c.1
  obtain ⟨f⟩ := c.2
  exact ⟨e.emb, chart_row A b i hK hA e f hd⟩

theorem three_clause {u : G₀} {v : H₀} {P : Prop}
    (hd : 3 ≤ D) (hu : u ^ 3 = 1) (hn : u ≠ 1)
    (h : v ^ 3 = 1 → v ≠ 1 → P) : Exclude TableBad D {(u,v)} ∨ P := by
  by_cases hv : v ^ 3 = 1 ∧ v ≠ 1
  · exact Or.inr (h hv.1 hv.2)
  · left
    apply exclude_of_live (by rw [Finset.card_singleton]; omega)
    intro hs
    exact hv (hs.order_three hd (Finset.mem_singleton_self _) hu hn)
end One

section Two
variable (A : t → Matrix n n (ZMod 7)) (C : t → Matrix n n (ZMod 13))
    (b : t) (i j : n) {D : ℕ}
local notation "L" => layer A b i
local notation "R" => layer C b j
local notation "S" => Source L R
local notation "Tg" => Target L R
local notation "first" => generator L R

/-- Both guarded source tables embed before a target generator is chosen. -/
def sourceEmbedding₇ : guarded A b i 0 ↪ S := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let c := (source₇ L R (layer_reduced A b i)).reparam (unbundle A b i 0)
  exact ⟨c.emb, c.inj⟩

def sourceEmbedding₁₃ : guarded C b j 0 ↪ S := by
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  let c := (source₁₃ L R (layer_reduced C b j)).reparam (unbundle C b j 0)
  exact ⟨c.emb, c.inj⟩

theorem guarded_card [Finite S] :
    Nat.card (guarded A b i 0) ≤ Nat.card S ∧ Nat.card (guarded C b j 0) ≤ Nat.card S :=
  ⟨Nat.card_le_card_of_injective _ (sourceEmbedding₇ A C b i j).injective,
   Nat.card_le_card_of_injective _ (sourceEmbedding₁₃ A C b i j).injective⟩

theorem pair_rows (hA : Data (delta A) cost) (hC : Data (delta C) cost)
    (hd : 1 + certBudget t ≤ D) (y : Tg) :
    Exclude TableBad D {(first,y)} ∨
    (∃ x : guarded A b i 0 →* S,
      Nonempty (CertifiedRow (ZMod 7) (Dual (ZMod 7) (Ambient (ZMod 7) n t)) x D {(first,y)})) ∨
    (∃ x : guarded C b j 0 →* S,
      Nonempty (CertifiedRow (ZMod 13) (Dual (ZMod 13) (Ambient (ZMod 13) n t)) x D {(first,y)})) := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  have h₃ : 3 ≤ D := by unfold certBudget at hd; omega
  exact three_clause (v := y) h₃ (generator_cube L R) (generator_ne L R)
    (fun hy hn => (guarded_charts A C b i j y hy hn).imp
      (charts_rows A b i (Form.naturalScalars_zmod 7) hA hd)
      (charts_rows C b j (Form.naturalScalars_zmod 13) hC hd))

end Two
end PersistentTrace.Encoding.Pattern
