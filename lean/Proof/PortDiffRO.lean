module
public import Proof.PortDiffFrame
public import Proof.PortDiffROCost

@[expose] public section

/-! The complete Boolean certificate for unequal ranks. The order o
is arbitrary, is fixed before any choices, and is kept when the tables
are reversed. Coefficient arithmetic is in ZMod p, whereas the proof
field is arbitrary. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests Encoding RO RO.System Module
open scoped Classical

variable {G H A B F : Type} [Field F] [Group G] [Group H] [Fintype H] [Fintype G]
    {D p w : ℕ} [Fact p.Prime] {hw : 1 ≤ w} {o : RO.Order (G × H)}
    {S : Pool (G × H) F} {g : Finset (G × H)} {c : G} {d : H}

omit [Fact p.Prime] in
theorem forward (hd : 2 ≤ D) (hv : 3 ≤ w)
    (h : ∀ s, Exclude TableBad D s → (permutation F o w hw TableBad).Derived S (mask F s)) :
    ∃ V : View G H (permutation F o w hw TableBad) S D, V.guard g = mask F g := by
  let V : View G H (permutation F o w hw TableBad) S D := {
    index := id
    inj := Function.injective_id
    row a := (row_input hv a).mono (by omega)
    tests _ ht := by simpa using h _ ht
    two := hd }
  exact ⟨V, by simp [View.guard,V]⟩

private theorem same_flip {Z T : Type} (s : Finset (Z × T)) (d : DecidableEq (T × Z)) :
    @Finset.image _ _ d Prod.swap s = Tests.flip s := by
  unfold Tests.flip
  congr 1
  exact Subsingleton.elim _ _

omit [Fact p.Prime] in
theorem backward (hd : 2 ≤ D) (hv : 3 ≤ w)
    (h : ∀ s, Exclude TableBad D s → (permutation F o w hw TableBad).Derived S (mask F s)) :
    ∃ V : View H G (permutation F o w hw TableBad) S D, V.guard (Tests.flip g) = mask F g := by
  let V : View H G (permutation F o w hw TableBad) S D := {
    index := Prod.swap
    inj := Prod.swap_injective
    row a := (column_input hv a).mono (by omega)
    tests t ht := by rw [same_flip]; exact h _ (ht.switch table_flip)
    two := hd }
  refine ⟨V, ?_⟩
  unfold View.guard
  dsimp only [V]
  rw [same_flip, Tests.flip_flip]

variable [AddCommGroup A] [AddCommGroup B] [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] [Fintype A] [Fintype B]

theorem ro_rank (P : Chart c A) (Q : Chart d B)
    (hv : room p ≤ w) (hd : 5 ≤ D) (hc : (c,d) ∈ g) (hg : g.card + 3 ≤ D)
    (hr : finrank (ZMod p) A ≠ finrank (ZMod p) B)
    (h : ∀ s, Exclude TableBad D s → (permutation F o w hw TableBad).Derived S (mask F s)) :
    (permutation F o w hw TableBad).Cost S
      (budget (Fintype.card (G × H)) (max (Fintype.card G) (Fintype.card H)) p) (mask F g) := by
  have hv' := (room_bound _).1.trans hv
  rcases lt_or_gt_of_ne hr with hr|hr
  · obtain ⟨V,he⟩ := backward (g := g) (by omega) (by omega) h
    rw [← he]
    exact rank_cost V Q P hv hd (mem_flip.mpr hc) (by simpa only [flip_card]) hr
      (le_max_right _ _) (le_max_left _ _)
  · obtain ⟨V,he⟩ := forward (g := g) (by omega) (by omega) h
    rw [← he]
    exact rank_cost V P Q hv hd hc hg hr (le_max_left _ _) (le_max_right _ _)

section Frame
variable {I X L Y : Type} [NeZero (2 : ZMod p)] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup L] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) L] [Module (ZMod p) Y]
    {M : Frame (ZMod p) I X} {l l' : Label (ZMod p) X L}
    [Fintype (M.G Y l)] [Fintype (M.G Y l')]
    {g : Finset (M.G Y l × M.G Y l')} {c : M.G Y l} {d : M.G Y l'}

theorem room_pos (p : ℕ) : 1 ≤ room p := by
  have := (room_bound p).1
  omega

/-- End-to-end certificate, including the cost of all local membership
and radical tests and an explicit list of proof lines. -/
theorem frame_ro (F : Type) [Field F] (o : RO.Order (M.G Y l × M.G Y l'))
    (hc : (c,d) ∈ g) (hz : c.x = 0) (hz' : d.x = 0) (hr : rowCount c ≠ rowCount d)
    (hd : 5 ≤ D) (hg : g.card + 3 ≤ D) :
    ∃ s, (permutation F o (room p) (room_pos p) TableBad).Script s ∧
      s.length ≤ testsBudget (M.G Y l) (M.G Y l') D +
        budget (Fintype.card (M.G Y l × M.G Y l'))
          (max (Fintype.card (M.G Y l)) (Fintype.card (M.G Y l'))) p ∧
      mask F g ∈ s := by
  have hv := (room_bound p).1
  obtain ⟨S,hs,h⟩ := compile_tests F o (room_pos p) (by omega) TableBad D
  have hK := Form.naturalScalars_zmod p
  have hp : (permutation F o (room p) (room_pos p) TableBad).Cost S
      (budget (Fintype.card (M.G Y l × M.G Y l'))
        (max (Fintype.card (M.G Y l)) (Fintype.card (M.G Y l'))) p) (mask F g) := by
    rcases frame_cases hK hd (by omega) hc hz hz' hr with he|⟨i,j,r,t,hi,hj,rfl,rfl,hn⟩
    · exact (h _ he).cost.mono (Nat.zero_le _)
    exact ro_rank (axisChart M Y l i hi hK) (axisChart M Y l' j hj hK) le_rfl hd hc hg
      (plane_rank i j hn) h
  obtain ⟨s,hs',hb,hm⟩ := hp.toScript
  exact ⟨s,hs',hb.trans (Nat.add_le_add_right hs _),hm⟩

end Frame
end PersistentTrace.Differences.Programs
