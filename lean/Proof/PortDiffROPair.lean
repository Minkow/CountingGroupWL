module
public import Proof.PortDiffROEmbed

@[expose] public section

/-! Synchronized finite-difference proofs. The image of the generator
occupies one slot in addition to the five local slots. Both possible
prime fields are processed in the same coefficient field and with the
same prescribed order of the original variables. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Fourier Encoding Pattern Synch Family Tests RO RO.System Native
open scoped Classical

def embeddedCost (x q : ℕ) := ((x+1)^5 + localCost x q 5) * rowBudget x

def synchronizedCost (x q : ℕ) := queryCost x x (embeddedCost x q)

variable {n t : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
    {X F : Type} [Fintype X] [Field F] {C : RO.System X F} {S : Pool X F} {D : ℕ}

section Embed
variable {p q : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    (A : t → Matrix n n (ZMod p)) (b : t) (i : n)
    {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] (V : Duplex G H C S D)

theorem embedded_program {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    {x : Pattern.G Y A b (Matrix.single i i 1) 0 →* G}
    {y : Pattern.G Y A b (Matrix.single i i 1) 1 →* H}
    {g : Finset (G × H)} (h : Guarded x y D g) (ha : Data (delta A) cost)
    (hd : g.card + 5 ≤ D) (hp : p ≤ q) (hw : room q ≤ C.width) :
    C.Cost S (embeddedCost (Fintype.card X) q) (V.fwd.guard g) := by
  let _ := Fintype.ofInjective x h.src
  let _ := Fintype.ofInjective y h.tgt
  have hv := (room_bound _).1.trans hw
  obtain ⟨P,hP,⟨W⟩⟩ := chart_view V h (by omega) hd
  have h₀ := local_program (Y := Y) A b i W ha le_rfl hp hw
  have h₁ := discharge (V.fwd.guard_width g) h₀
  exact h₁.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hP _))

theorem chart_program {r : ℕ} {u : G} {v : H}
    (hh : Nonempty (Synch.Chart p r u (Pattern.guarded A b i 0)) ∧
      Nonempty (Synch.Chart p r v (Pattern.guarded A b i 1)))
    (ha : Data (delta A) cost) (hd : 6 ≤ D) (hp : p ≤ q) (hw : room q ≤ C.width) :
    C.Cost S (embeddedCost (Fintype.card X) q) (V.fwd.guard {(u,v)}) := by
  obtain ⟨⟨c⟩,⟨d⟩⟩ := hh
  exact embedded_program (Y := extra (K := ZMod p) (n := n) b) A b i V
    (Tests.guarded_charts c d (by omega)) ha (by rw [Finset.card_singleton]; omega) hp hw

end Embed

variable (A : t → Matrix n n (ZMod 7)) (B : t → Matrix n n (ZMod 13))
    (b : t) (i j : n)
local notation "L₁" => layer A b i
local notation "L₂" => layer B b j
local notation "G₀" => Source L₁ L₂
local notation "G₁" => Target L₁ L₂
variable [Fintype (Source (layer A b i) (layer B b j))]
    [Fintype (Target (layer A b i) (layer B b j))]

omit [Fintype G₀] [Fintype G₁] in
theorem synchronization (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (V : Duplex G H C S D)
    (hA : Data (delta A) cost) (hB : Data (delta B) cost)
    (hd : 6 ≤ D) (hw : room 13 ≤ C.width)
    (u : G) (hu : u ^ 3 = 1) (hn : u ≠ 1)
    (charts : ∀ y : H, y ^ 3 = 1 → y ≠ 1 →
      (Nonempty (Synch.Chart 7 2 u (Pattern.guarded A b i 0)) ∧
        Nonempty (Synch.Chart 7 2 y (Pattern.guarded A b i 1))) ∨
      (Nonempty (Synch.Chart 13 3 u (Pattern.guarded B b j 0)) ∧
        Nonempty (Synch.Chart 13 3 y (Pattern.guarded B b j 1)))) :
    C.Cost S (synchronizedCost (Fintype.card X) 13) 1 := by
  let _ : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 13) := ⟨by decide⟩
  have hv := (room_bound _).1.trans hw
  have each (y : H) : C.Cost S (embeddedCost (Fintype.card X) 13)
      (V.fwd.guard (insert (u, y) ∅) * 1) := by
    rw [mul_one]
    rcases Pattern.three_clause (D := D) (v := y) (by omega) hu hn (charts y) with he|h₇|h₁₃
    · exact (V.fwd.tests _ he).cost.mono (Nat.zero_le _)
    · exact chart_program A b i V h₇ hA hd (by decide) hw
    · exact chart_program B b j V h₁₃ hB hd le_rfl hw
  have h := V.fwd.remove u (width_one _) (by omega) each
  rw [V.fwd.guard_empty,mul_one] at h
  apply h.mono
  have := V.sizes.2.2
  unfold synchronizedCost queryCost
  gcongr

theorem synchronize (V : Duplex G₀ G₁ C S D)
    (hA : Data (delta A) cost) (hB : Data (delta B) cost)
    (hd : 6 ≤ D) (hw : room 13 ≤ C.width) :
    C.Cost S (synchronizedCost (Fintype.card X) 13) 1 :=
  synchronization A B b i j G₀ G₁ V hA hB hd hw (generator L₁ L₂)
    (generator_cube L₁ L₂) (generator_ne L₁ L₂) (Pattern.guarded_charts A B b i j)


section Raw
variable (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]

theorem synchronized_table_of (k : Type) [Field k] (o : RO.Order (G × H))
    (h : ∀ S, Duplex G H (permutation k o _ (room_pos 13) TableBad) S 6 →
      (permutation k o _ (room_pos 13) TableBad).Cost S (synchronizedCost
        (Fintype.card (G × H)) 13) 1) :
    ∃ t, (program o (room 13) (room_pos 13) (triple (F := k))).Script (1::t) ∧
      (1::t).length ≤ testsBudget G H 6 + synchronizedCost (Fintype.card (G × H)) 13 := by
  obtain ⟨S,hs,⟨V⟩⟩ := table_views k o (room_pos 13) (by decide) (D := 6) (by decide)
  obtain ⟨s,h₀,hb,h₁⟩ := (h S V).toScript
  obtain ⟨u,hu,hk⟩ := Native.truncate h₀ h₁
  exact ⟨u,((tables_exact (F := k)).system o _ (room_pos 13)).symm ▸ hu,
    hk.trans (hb.trans (Nat.add_le_add_right hs _))⟩

theorem synchronized_graph_of (k : Type) [Field k]
    (o : RO.Order (Port.Vertex G × Port.Vertex H))
    (hc : Fintype.card G = Fintype.card H) (hg : 2 < Fintype.card G)
    (h : ∀ S, Duplex G H (permutation k o _ (room_pos 13) (Port.Forbidden G H)) S 8 →
      (permutation k o _ (room_pos 13) (Port.Forbidden G H)).Cost S (synchronizedCost
        (Fintype.card (Port.Vertex G × Port.Vertex H)) 13) 1) :
    ∃ t, (program o (room 13) (room_pos 13)
      (Native.pair (F := k) (Port.graph G) (Port.graph H))).Script (1::t) ∧
      (1::t).length ≤ testsBudget (Port.Vertex G) (Port.Vertex H) 8 +
        synchronizedCost (Fintype.card (Port.Vertex G × Port.Vertex H)) 13 := by
  obtain ⟨S,hs,⟨V⟩⟩ := graph_views k o (room_pos 13) (by decide) hc hg (D := 8) le_rfl
  obtain ⟨s,h₀,hb,h₁⟩ := (h S V).toScript
  obtain ⟨u,hu,hk⟩ := Native.truncate h₀ h₁
  exact ⟨u,((graphs_exact (F := k) _ _).system o _ (room_pos 13)).symm ▸ hu,
    hk.trans (hb.trans (Nat.add_le_add_right hs _))⟩
end Raw

theorem synchronized_ro (k : Type) [Field k] (o : RO.Order (G₀ × G₁))
    (hA : Data (delta A) cost) (hB : Data (delta B) cost) :
    ∃ t, (program o (room 13) (room_pos 13) (triple (F := k))).Script (1::t) ∧
      (1::t).length ≤ testsBudget G₀ G₁ 6 + synchronizedCost (Fintype.card (G₀ × G₁)) 13 :=
  synchronized_table_of G₀ G₁ k o (fun _ V => synchronize A B b i j V hA hB le_rfl le_rfl)

theorem synchronized_graph_ro (k : Type) [Field k]
    (o : RO.Order (Port.Vertex G₀ × Port.Vertex G₁))
    (hA : Data (delta A) cost) (hB : Data (delta B) cost)
    (hc : Fintype.card G₀ = Fintype.card G₁) (hg : 2 < Fintype.card G₀) :
    ∃ t, (program o (room 13) (room_pos 13)
      (Native.pair (F := k) (Port.graph G₀) (Port.graph G₁))).Script (1::t) ∧
      (1::t).length ≤ testsBudget (Port.Vertex G₀) (Port.Vertex G₁) 8 +
        synchronizedCost (Fintype.card (Port.Vertex G₀ × Port.Vertex G₁)) 13 :=
  synchronized_graph_of G₀ G₁ k o hc hg
    (fun _ V => synchronize A B b i j V hA hB (by decide) le_rfl)

end PersistentTrace.Differences.Programs
