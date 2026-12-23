module
public import Proof.PortDiffROViews

@[expose] public section

/-! The complete alternative Boolean certificates for one prime.
No simultaneous private-basis enumeration enters these line bounds. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Fourier Encoding Pattern Family Tests RO RO.System Native
open scoped Classical

def localCost (x q D : ℕ) := extraTests x q D + eliminationCost x x x

theorem room_mono {p q : ℕ} (h : p ≤ q) : room p ≤ room q := by
  unfold room
  gcongr

variable {p q D : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)

section Local
variable [NeZero (2 : ZMod p)] {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    [Fintype (Pattern.G Y A b (Matrix.single i i 1) 0)]
    [Fintype (Pattern.G Y A b (Matrix.single i i 1) 1)]
    {X F : Type} [Fintype X] [Field F] {C : RO.System X F} {S : Pool X F}

local notation "G₀" => Pattern.G Y A b (Matrix.single i i 1) 0
local notation "G₁" => Pattern.G Y A b (Matrix.single i i 1) 1

theorem local_program (V : Duplex G₀ G₁ C S D) (ha : Data (delta A) cost)
    (hd : 5 ≤ D) (hp : p ≤ q) (hw : room q ≤ C.width) :
    C.Cost S (localCost (Fintype.card X) q D) 1 := by
  let _ : Nonempty n := ⟨i⟩
  let π := Frame.projection (F := frame A b) (Y := Y) (l := label A b (Matrix.single i i 1) 1)
  let ok := fun a : G₀ => fun c : G₁ => FrameOK a c
  obtain ⟨a,h⟩ := extension_obstruction (Y := Y) A b i ok π (Form.naturalScalars_zmod p) ha
    (fun _ _ h => h)
  have h₁ := (room_mono hp).trans hw
  have h₂ : room (Fintype.card (ZMod p)) ≤ C.width := by rwa [ZMod.card]
  obtain ⟨T,hT,hex⟩ := prepare V hd hp h₁
  have e := eliminate (grow V.fwd T) h₂ (by omega) hex (π := π) Frame.projection_mul a h
  exact charge T hT (e.mono (elimination_mono V.sizes.2.2 V.sizes.2.1))

end Local

variable [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]
local notation "G₀" => Table A b i 0
local notation "G₁" => Table A b i 1

theorem matching_ro (k : Type) [Field k] (o : RO.Order (G₀ × G₁))
    (hp : 2 < p) (ha : Data (delta A) cost) :
    ∃ t, (program o (room p) (room_pos p) (triple (F := k))).Script (1::t) ∧
      (1::t).length ≤ testsBudget G₀ G₁ 5 + localCost (Fintype.card (G₀ × G₁)) p 5 := by
  let _ := two_ne_zero p hp
  have hv := (room_bound p).1
  obtain ⟨S,hs,⟨V⟩⟩ := table_views k o (room_pos p) (by omega) (D := 5) (by decide)
  have h := local_program (Y := Fin 0 → ZMod p) A b i V ha le_rfl le_rfl le_rfl
  obtain ⟨s,h₀,hb,h₁⟩ := h.toScript
  obtain ⟨u,hu,hk⟩ := Native.truncate h₀ h₁
  exact ⟨u,((tables_exact (F := k)).system o _ (room_pos p)).symm ▸ hu,
    hk.trans (hb.trans (Nat.add_le_add_right hs _))⟩

theorem matching_graph_ro (k : Type) [Field k] (o : RO.Order (Port.Vertex G₀ × Port.Vertex G₁))
    (hp : 2 < p) (ha : Data (delta A) cost) (hc : Fintype.card G₀ = Fintype.card G₁)
    (hg : 2 < Fintype.card G₀) :
    ∃ t, (program o (room p) (room_pos p)
      (Native.pair (F := k) (Port.graph G₀) (Port.graph G₁))).Script (1::t) ∧
      (1::t).length ≤ testsBudget (Port.Vertex G₀) (Port.Vertex G₁) 8 +
        localCost (Fintype.card (Port.Vertex G₀ × Port.Vertex G₁)) p 8 := by
  let _ := two_ne_zero p hp
  have hv := (room_bound p).1
  obtain ⟨S,hs,⟨V⟩⟩ := graph_views k o (room_pos p) (by omega) hc hg (D := 8) le_rfl
  have h := local_program (Y := Fin 0 → ZMod p) A b i V ha (by decide) le_rfl le_rfl
  obtain ⟨s,h₀,hb,h₁⟩ := h.toScript
  obtain ⟨u,hu,hk⟩ := Native.truncate h₀ h₁
  exact ⟨u,((graphs_exact (F := k) _ _).system o _ (room_pos p)).symm ▸ hu,
    hk.trans (hb.trans (Nat.add_le_add_right hs _))⟩

end PersistentTrace.Differences.Programs
