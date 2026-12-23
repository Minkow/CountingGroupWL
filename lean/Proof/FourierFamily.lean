module
public import Proof.FourierClassFamily
public import Proof.FourierSolvableWL
public import Proof.GroupConflict

@[expose] public section

/-!
The simultaneous theorem on the synchronized family. The order, both
uncolored groups, both simple connected graphs and their defining axioms
are fixed before quantification over proof fields.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open SimpleGraph Counting Encoding Synch Family Game
universe u

variable {d e : ℕ}

theorem synchronized_noniso {A : Full (ZMod 7) d} {B : Full (ZMod 13) d} (i : Fin d)
    (ha : Data (delta A) cost) (hb : Data (delta B) cost) :
    IsEmpty (sourceTable A B i ≃* targetTable A B i) := by
  let _ := two_ne_zero 7 (by decide)
  let _ := two_ne_zero 13 (by decide)
  exact Synch.noIso (Pattern.layer A firstSlot i) (Pattern.layer B firstSlot i)
    (Pattern.layer_rigid A firstSlot i (Form.naturalScalars_zmod 7) ha)
    (Pattern.layer_rigid B firstSlot i (Form.naturalScalars_zmod 13) hb)

/-- Each clause is an assertion about the same pair. In particular the
ordinary graph axioms do not use the group elements as colors. -/
structure JointWitness (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (e : ℕ) : Prop where
  size : 2^e ≤ Fintype.card G ∧ Fintype.card G ≤ 2^(jointScale*e)
  equal : Fintype.card G = Fintype.card H
  solvable : Group.IsSolvable G ∧ Group.IsSolvable H
  different : IsEmpty (G ≃* H)
  wl : ∀ m, (m+1)*jointCutoff ≤ Nat.clog 2 (Fintype.card G) → Through G H m
  identified : ∃ m ≤ Nat.clog 2 (Fintype.card G),
    ¬ Indistinguishable (Marked (G := G) (H := H) (m := m))
  vertices : Fintype.card (Port.Vertex G) = Fintype.card G + 13*(Fintype.card G)^2 ∧
    Fintype.card (Port.Vertex H) = Fintype.card (Port.Vertex G)
  connected : (Port.graph G).Connected ∧ (Port.graph H).Connected
  noniso : IsEmpty (Port.graph G ≃g Port.graph H)
  proofs : ∀ (F : Type u) [Field F], BothHard F G H (7^(8*(e*e))) ∧
    TableBounds F G H jointScale ∧ GraphBounds F G H

theorem assemble_joint {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (he : 0 < e) (hg : 2 < Fintype.card G) (hc : Fintype.card G = Fintype.card H)
    (hsize : 2^e ≤ Fintype.card G ∧ Fintype.card G ≤ 2^(jointScale*e))
    (hsolv : Group.IsSolvable G ∧ Group.IsSolvable H) (hn : IsEmpty (G ≃* H))
    (hwl : ∀ m, (m+1)*jointCutoff ≤ Nat.clog 2 (Nat.card G) → Through G H m)
    (h : ∀ (F : Type u) [Field F], BothHard F G H (7^(8*(e*e)))) :
    JointWitness.{u} G H e := by
  have hh : 2 < Fintype.card H := hg.trans_eq hc
  refine ⟨hsize, hc, hsolv, hn, ?_, distinguished_by_generators hc hn,
    ⟨Port.vertex_count G, ?_⟩, ⟨Port.connected, Port.connected⟩, ⟨?_⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card] at hwl
    exact hwl
  · rw [Port.vertex_count, Port.vertex_count, hc]
  · intro f
    obtain ⟨g⟩ := (Port.iso_iff hg hh).mp ⟨f⟩
    exact hn.false g
  · intro F inst
    exact ⟨h F, joint_bounds he hc hg hn hsize.2 (h F)⟩

variable {A₇ : Sample (ZMod 7) e} {B₇ : Sample (ZMod 7) d}
    {A₁₃ : Sample (ZMod 13) e} {B₁₃ : Sample (ZMod 13) d}
    (he : e ≤ d) (i : Fin e)
local notation "T₇" => blocks he A₇ B₇
local notation "T₁₃" => blocks he A₁₃ B₁₃
local notation "j" => Fin.castLE he i

/-- Direct specialization to the two concrete block tuples. -/
theorem joint_blocks [Fintype (sourceTable T₇ T₁₃ j)] [Fintype (targetTable T₇ T₁₃ j)]
    (ha : Data (delta A₇) cost) (hb : Data (delta B₇) cost)
    (ha' : Data (delta A₁₃) cost) (hb' : Data (delta B₁₃) cost)
    (hd : d = 8192*e) (hs : 413696 ≤ e) :
    JointWitness.{u} (sourceTable T₇ T₁₃ j) (targetTable T₇ T₁₃ j) e := by
  have hT := blocks_data he A₇ B₇ hb
  have hT' := blocks_data he A₁₃ B₁₃ hb'
  have heg : 0 < e := by omega
  have hG : Fintype.card (sourceTable T₇ T₁₃ j) = tableOrder T₇ T₁₃ :=
    Nat.card_eq_fintype_card.symm.trans (source_card _ _ _)
  have hH : Fintype.card (targetTable T₇ T₁₃ j) = tableOrder T₇ T₁₃ :=
    Nat.card_eq_fintype_card.symm.trans (target_card _ _ _)
  exact assemble_joint heg ((tableOrder_pos T₇ T₁₃).trans_eq hG.symm) (hG.trans hH.symm)
    (by rw [hG]; exact joint_growth _ _ hd heg)
    ⟨source_solvable _ _, target_solvable _ _⟩ (synchronized_noniso j hT hT')
    (fun _ => solvable_log T₇ T₁₃ j hT hd heg) (synchronized he i ha hb ha' hb' hd hs)

/-- Every sufficiently large corner dimension supplies a witness, with
the four matrix choices discharged by the finite counting theorem. -/
theorem all_characteristic (e : ℕ) (hs : 413696 ≤ e) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      JointWitness.{u} G H e := by
  let d := 8192*e
  have hd : 2 ≤ d := by unfold d; omega
  have he : e ≤ d := by unfold d; omega
  obtain ⟨A, hA⟩ := comparison_data (ZMod 7) e (by omega)
  obtain ⟨B, hB⟩ := comparison_data (ZMod 7) d hd
  obtain ⟨A', hA'⟩ := comparison_data (ZMod 13) e (by omega)
  obtain ⟨B', hB'⟩ := comparison_data (ZMod 13) d hd
  let i : Fin e := ⟨0, by omega⟩
  let T := blocks he A B
  let T' := blocks he A' B'
  let idx := Fin.castLE he i
  let _ := sourceFintype T T' idx
  let _ := targetFintype T T' idx
  exact ⟨sourceTable T T' idx, targetTable T T' idx, inferInstance, inferInstance,
    inferInstance, inferInstance, joint_blocks he i hA hB hA' hB' rfl hs⟩

/-- Both input orders can be required to exceed any prescribed threshold. -/
theorem joint_unbounded (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (e : ℕ),
      r < Fintype.card G ∧ r < Fintype.card (Port.Vertex G) ∧
      JointWitness.{u} G H e := by
  let e := r + 413696
  obtain ⟨G, H, g, h, fg, fh, hw⟩ := all_characteristic.{u} e (by unfold e; omega)
  have hr : r < Fintype.card G :=
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self).trans_le hw.size.1
  exact ⟨G, H, g, h, fg, fh, e, hr, hw.vertices.1.symm ▸
    hr.trans_le (Nat.le_add_right _ _), hw⟩

end PersistentTrace.Fourier
