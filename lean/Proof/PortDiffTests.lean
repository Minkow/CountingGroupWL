module
public import Proof.PortDiffFrame
public import Proof.PortCertified

@[expose] public section

/-! A temporary assignment calculus with one derived kind of leaf.
The new leaves pair two central elements of unequal intrinsic rank.
They will be compiled by finite differences in each proof model.
This construction does not add colors or input polynomials. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Tests Fourier
open scoped Classical commutatorElement

section Abstract
variable {G H : Type} [Group G] [Group H] {D : ℕ} {s : Finset (G × H)}

def Enhanced (s : Finset (G × H)) : Prop :=
  TableBad s ∨ ∃ c d, s = {(c,d)} ∧ c ∈ Subgroup.center G ∧ d ∈ Subgroup.center H ∧
    rowCount c ≠ rowCount d

theorem base_exclude (h : Exclude TableBad D s) : Exclude Enhanced D s := by
  induction h with
  | rowConflict a b c hn hd => exact .rowConflict a b c hn hd
  | columnConflict b a c hn hd => exact .columnConflict b a c hn hd
  | forbidden h hd => exact .forbidden (.inl h) hd
  | weaken _ h hd ih => exact .weaken ih h hd
  | row a hd _ ih => exact .row a hd ih
  | column b hd _ ih => exact .column b hd ih

theorem base_live (h : Live Enhanced D s) : Live TableBad D s :=
  ⟨h.bound,fun he => h.openBranch (base_exclude he)⟩

theorem enhanced_flip (h : Enhanced s) : Enhanced (Tests.flip s) := by
  rcases h with h|⟨c,d,rfl,hc,hd,hn⟩
  · exact .inl (table_flip s h)
  · exact .inr ⟨d,c,flip_singleton _,hd,hc,Ne.symm hn⟩

theorem reverse_live (h : Live Enhanced D s) : Live Enhanced D (Tests.flip s) :=
  h.switch fun _ ht => enhanced_flip ht

theorem preserve_rank (hs : Live Enhanced D s) {c : G} {d : H}
    (h : (c,d) ∈ s) (hc : c ∈ Subgroup.center G) (hd : d ∈ Subgroup.center H) :
    rowCount c = rowCount d := by
  by_contra hn
  exact hs.good (Finset.singleton_subset_iff.mpr h) (.inr ⟨c,d,rfl,hc,hd,hn⟩)

end Abstract

variable {K I X L Y : Type} [Field K] [Fintype K] [NeZero (2 : K)] [DecidableEq I]
    [AddCommGroup X] [Module K X] [AddCommGroup L] [Module K L]
    [AddCommGroup Y] [Module K Y] {F : Frame K I X} {l l' : Label K X L}
    {D : ℕ} {s : Finset (F.G Y l × F.G Y l')} {a : F.G Y l} {b : F.G Y l'}

theorem same_axis (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hs : Live Enhanced D s) {i : I} {r : K} (hr : r ≠ 0)
    (hc : (axisPoint F Y l i r,b) ∈ s) :
    ∃ t : K, t ≠ 0 ∧ b = axisPoint F Y l' i t := by
  obtain ⟨j,t,ht,rfl⟩ := (base_live hs).axis_candidate hK hd hr hc
  have he := preserve_rank hs hc ((F.form Y l).central_mem _) ((F.form Y l').central_mem _)
  rw [Frame.rowCount_axis hK rfl (i := i) hr rfl,
    Frame.rowCount_axis hK rfl (i := j) ht rfl] at he
  have h := Nat.pow_right_injective (show 2 ≤ Nat.card K from Finite.one_lt_card) he
  have hij : i = j := F.tag_inj (by omega)
  subst j
  exact ⟨t,ht,rfl⟩

theorem same_direction (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hs : Live Enhanced D s) (ha : (a,b) ∈ s) (i : I) :
    a.x.1 ∈ (F.U i).dualAnnihilator ↔ b.x.1 ∈ (F.U i).dualAnnihilator := by
  have h := hs.restrict (Finset.singleton_subset_iff.mpr ha)
  obtain ⟨z,hz⟩ := h.extend_row (by rw [Finset.card_singleton]; omega) (axisPoint F Y l i 1)
  obtain ⟨t,ht,rfl⟩ := same_axis hK hd hz one_ne_zero (Finset.mem_insert_self _ _)
  have he := (base_live hz).direction_test hd (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Frame.direction_iff hK rfl (i := i) one_ne_zero rfl,
    Frame.direction_iff hK rfl (i := i) ht rfl] at he
  exact he

variable [Fintype I]

theorem span_image (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hs : Live Enhanced D s) {c : I → K} (hc : ((F.form Y l).central (c,0,0),b) ∈ s) :
    ∃ d : I → K, b = (F.form Y l').central (d,0,0) := by
  let P := fun u : F.G Y l =>
    ∀ (t : Finset (F.G Y l × F.G Y l')) (v : F.G Y l'), Live Enhanced D t → (u,v) ∈ t →
      ∃ d : I → K, v = (F.form Y l').central (d,0,0)
  have h1 : P 1 := fun _ _ ht h => ⟨0,((base_live ht).one_iff h).mp rfl⟩
  have hm : ∀ u u', P u → P u' → P (u*u') := by
    intro u u' hu hu' t v ht h
    have h₀ := ht.restrict (Finset.singleton_subset_iff.mpr h)
    obtain ⟨x,hx⟩ := h₀.extend_row (by rw [Finset.card_singleton]; omega) u
    obtain ⟨y,hy⟩ := hx.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) u'
    have hxy : x*y = v := ((base_live hy).table
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).mp rfl
    obtain ⟨e,he⟩ := hu _ x hx (Finset.mem_insert_self _ _)
    obtain ⟨f,hf⟩ := hu' _ y hy (Finset.mem_insert_self _ _)
    refine ⟨e + f, ?_⟩
    rw [← hxy, he, hf, ← Form.central_add]
    simp
  have ha : ∀ i r, P ((F.form Y l).central (Frame.axis Y i r)) := by
    intro i r
    by_cases hr : r = 0
    · subst r
      rw [Frame.axis_zero, Form.central_zero]
      exact h1
    intro t v ht h
    obtain ⟨u,_,e⟩ := same_axis hK hd ht hr h
    exact ⟨Pi.single i u,e⟩
  exact F.axis_induction Y l P h1 hm ha c s b hs hc

variable [Nontrivial L]

private theorem label_fwd (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hs : Live Enhanced D s) (ha : (a,b) ∈ s) (hx : a.x.1 ∈ l.dir.dualAnnihilator) :
    b.x.1 ∈ l'.dir.dualAnnihilator := by
  apply (Frame.label_iff b).mp
  intro y
  have h₀ := hs.restrict (Finset.singleton_subset_iff.mpr ha)
  obtain ⟨x,hx'⟩ := h₀.extend_column (by rw [Finset.card_singleton]; omega) y
  obtain ⟨z,hz⟩ := hx'.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans
    (by omega)) ⁅a,x⁆
  have he := (base_live hz).comm_power (a := a) (b := b) (c := x) (d := y)
    hd (by simp) (by simp) (Finset.mem_insert_self _ _) 1
  rw [pow_one,pow_one] at he
  have he' := he.mp rfl
  obtain ⟨c,he⟩ := (Frame.label_iff a).mpr hx x
  rw [he']
  rw [he] at hz
  exact span_image hK hd hz (Finset.mem_insert_self _ _)

theorem direction_exclusion (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hn : ¬ FrameOK a b) : Exclude Enhanced D {(a,b)} := by
  apply exclude_of_live (by rw [Finset.card_singleton]; omega)
  intro hs
  have ha := Finset.mem_singleton_self (a,b)
  exact hn ⟨same_direction hK hd hs ha, label_fwd hK hd hs ha,
    label_fwd hK hd (reverse_live hs) (mem_flip.mpr ha)⟩

end PersistentTrace.Differences
