module
public import Proof.PortDiffPCTests
public import Proof.PortDiffNative

@[expose] public section

/-! Composing the alternative rank test with the additive extension
certificate. The ordinary proof uses five slots on the group tables
and eight on their port graphs, independently of the tag sizes. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Encoding Pattern Tests Fourier Native Family
open scoped Classical
universe u

variable {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)

section Pattern
variable [NeZero (2 : ZMod p)] {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    [Fintype (Pattern.G Y A b (Matrix.single i i 1) 0)]
    [Fintype (Pattern.G Y A b (Matrix.single i i 1) 1)]
    {U V : Type} [Fintype U] [Fintype V] {D : ℕ} {bad : Finset (U × V) → Prop}

local notation "G₀" => Pattern.G Y A b (Matrix.single i i 1) 0
local notation "G₁" => Pattern.G Y A b (Matrix.single i i 1) 1

theorem pc_combine (ha : Data (delta A) cost) (hd : 5 ≤ D)
    (J : PCViews G₀ G₁ (ZMod p) bad D)
    (x : G₀ → U) (y : G₁ → V) (he : ∀ a c, J.fwd.index (a,c) = (x a,y c))
    (hv : PCView (ZMod p) bad D x y) :
    PC (F := ZMod p) (PermAxiom bad) (Degree D) 1 := by
  let _ : Nonempty n := ⟨i⟩
  let π := Frame.projection (F := frame A b) (Y := Y) (l := label A b (Matrix.single i i 1) 1)
  let ok := fun a : G₀ => fun c : G₁ => FrameOK a c
  obtain ⟨a,h⟩ := extension_obstruction (Y := Y) A b i ok π (Form.naturalScalars_zmod p) ha
    (fun _ _ h => h)
  have hx (r : G₀) (s : G₁) (hn : ¬ok r s) :
      Derive bad D (assignPoly (ZMod p) ∅ * MvPolynomial.X (x r,y s)) := by
    rw [assign_empty,one_mul, ← he]
    exact pc_directions J hd r s hn
  have hp := hv.exclude_guard (g := ∅) (by rw [Finset.card_empty]; omega) hx
    (π := π) (fun _ _ _ _ _ _ _ => Frame.projection_mul _ _) a h
  rwa [assign_empty] at hp

end Pattern

variable [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]
local notation "G₀" => Table A b i 0
local notation "G₁" => Table A b i 1

theorem matching_pc (k : Type u) [Field k] [CharP k p] (hp : 2 < p)
    (ha : Data (delta A) cost) :
    ∃ l, PC.Script (Tables G₀ G₁ k) 5 (1::l) ∧
      (1::l).length ≤ PC.budget (Fintype.card (G₀ × G₁)) 5 := by
  let _ := two_ne_zero p hp
  let J := PCViews.table G₀ G₁ (ZMod p) (D := 5) (by decide)
  have h := pc_combine (Y := Fin 0 → ZMod p) A b i ha le_rfl J id id (fun _ _ => rfl)
    (tableView _ id (fun _ _ => rfl) (by decide))
  have h' := Native.map_pc (ZMod.castHom (n := p) (m := p) dvd_rfl k) h
  rw [map_one] at h'
  exact PC.compress ((tables_exact.pc (by decide)).mpr h')

attribute [local instance high] Port.vertexDecEq

theorem matching_graph_pc (k : Type u) [Field k] [CharP k p] (hp : 2 < p)
    (ha : Data (delta A) cost) (hc : Fintype.card G₀ = Fintype.card G₁)
    (hg : 2 < Fintype.card G₀) :
    ∃ l, PC.Script (Graphs (Port.graph G₀) (Port.graph G₁) k) 8 (1::l) ∧
      (1::l).length ≤ PC.budget (Fintype.card (Port.Vertex G₀ × Port.Vertex G₁)) 8 := by
  let _ := two_ne_zero p hp
  let J := PCViews.graph (ZMod p) hc hg le_rfl
  have h := pc_combine (Y := Fin 0 → ZMod p) A b i ha (by decide) J
    Port.Vertex.elem Port.Vertex.elem (fun _ _ => rfl)
    (Port.graphView _ hc hg le_rfl id (fun _ _ => rfl))
  have h' := Native.map_pc (ZMod.castHom (n := p) (m := p) dvd_rfl k) h
  rw [map_one] at h'
  exact PC.compress (((graphs_exact _ _).pc (by decide)).mpr h')

end PersistentTrace.Differences
