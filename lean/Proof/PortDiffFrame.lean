module
public import Proof.PortDiffPC

@[expose] public section

/-! Reduce arbitrary central lines of the paper's frame groups to
private charts or to a direct bounded test. The intrinsic rank is read
as the logarithm of the number of distinct commutator rows. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Fourier Tests Module
open scoped Classical
universe u

variable {K I X L Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup L] [Module K L] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X L} [DecidableEq I] [NeZero (2 : K)]
    {D : ℕ} {g : Finset (F.G Y l × F.G Y l')} {c : F.G Y l} {d : F.G Y l'}

def Private (c : F.G Y l) := ∃ i : I, ∃ r : K, r ≠ 0 ∧ c = axisPoint F Y l i r

private theorem private_fwd (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hc : (c,d) ∈ g) (hl : Live TableBad D g) (h : Private c) : Private d := by
  obtain ⟨i,r,hr,rfl⟩ := h
  exact hl.axis_candidate hK hd hr hc

private theorem other (hz : c.x = 0) (h : ¬ Private c) : rowCount c = 1 := by
  apply Frame.rowCount_other
  intro i r hr he
  exact h ⟨i,r,hr,Form.Point.ext hz he⟩

theorem frame_cases (hK : Form.NaturalScalars K) (hd : 5 ≤ D)
    (hg : g.card ≤ D) (hc : (c,d) ∈ g) (hz : c.x = 0) (hz' : d.x = 0)
    (hr : rowCount c ≠ rowCount d) :
    Exclude TableBad D g ∨ ∃ i j : I, ∃ r t : K, r ≠ 0 ∧ t ≠ 0 ∧
      c = axisPoint F Y l i r ∧ d = axisPoint F Y l' j t ∧ 2 * F.tag i ≠ 2 * F.tag j := by
  by_cases he : Exclude TableBad D g
  · exact .inl he
  have hl : Live TableBad D g := ⟨hg,he⟩
  have h₀ : Private c := by
    by_contra hn
    have hn' : ¬ Private d := fun h => hn
      (private_fwd hK hd (mem_flip.mpr hc) hl.reverseTable h)
    exact hr ((other hz hn).trans (other hz' hn').symm)
  have h₁ := private_fwd hK hd hc hl h₀
  obtain ⟨i,r,hi,rfl⟩ := h₀
  obtain ⟨j,t,hj,rfl⟩ := h₁
  refine .inr ⟨i,j,r,t,hi,hj,rfl,rfl,fun h => hr ?_⟩
  rw [Frame.rowCount_axis hK hz (i := i) hi rfl, Frame.rowCount_axis hK hz' (i := j) hj rfl, h]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    [Module (ZMod p) X] [Module (ZMod p) L] [Module (ZMod p) Y]
    {F : Frame (ZMod p) I X} {l l' : Label (ZMod p) X L}
    [Fintype (F.G Y l)] [Fintype (F.G Y l')]
    {g : Finset (F.G Y l × F.G Y l')} {c : F.G Y l} {d : F.G Y l'}

omit [DecidableEq I] [NeZero (2 : ZMod p)] in
theorem plane_rank (i j : I) (hn : 2 * F.tag i ≠ 2 * F.tag j) :
    finrank (ZMod p) (Plane (ZMod p) (F.tag i)) ≠
      finrank (ZMod p) (Plane (ZMod p) (F.tag j)) := by
  simpa only [Plane, finrank_prod, finrank_pi, Fintype.card_fin, two_mul] using hn

/-- Finite-difference PC certificate on the uncoloured table axioms for
either orientation and every proof field of characteristic p. -/
theorem frame_pc (k : Type u) [Field k] [CharP k p] (hc : (c,d) ∈ g)
    (hz : c.x = 0) (hz' : d.x = 0) (hr : rowCount c ≠ rowCount d)
    (hd : 5 ≤ D) (hg : g.card + 3 ≤ D) : Derive TableBad D (assignPoly k g) := by
  have hK := Form.naturalScalars_zmod p
  rcases frame_cases hK hd (by omega) hc hz hz' hr with he|⟨i,j,r,t,hi,hj,rfl,rfl,hn⟩
  · exact he.pc k
  exact pc_rank k (axisChart F Y l i hi hK) (axisChart F Y l' j hj hK) hc hd hg
    (plane_rank i j hn)

end Prime
end PersistentTrace.Differences
