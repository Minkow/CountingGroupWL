module
public import Proof.PortDiffRO
public import Proof.PortPCCompress
public import Proof.NativeBounds

@[expose] public section

/-! Both finite-difference certificates on the literal input polynomials.
Even when a forbidden multiplication triple repeats a variable, the
ordinary proof starts with the cubic monomial. The Boolean interpretation
uses the same input list. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Fourier Tests Native RO Programs
open scoped Classical
universe u

variable {I X L Y : Type} {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup L] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) L] [Module (ZMod p) Y]
    {M : Frame (ZMod p) I X} {l l' : Label (ZMod p) X L}
    [Fintype (M.G Y l)] [Fintype (M.G Y l')]
    {g : Finset (M.G Y l × M.G Y l')} {c : M.G Y l} {d : M.G Y l'}

/-- The degree includes the independent local central-line tests. -/
def slots (g : Finset (M.G Y l × M.G Y l')) := max 5 (g.card + 3)

theorem native_pc (k : Type u) [Field k] [CharP k p] (hc : (c,d) ∈ g)
    (hz : c.x = 0) (hz' : d.x = 0) (hr : rowCount c ≠ rowCount d) :
    ∃ t, PC.Script (Tables (M.G Y l) (M.G Y l') k) (slots g) (assignPoly k g :: t) ∧
      (assignPoly k g :: t).length ≤ PC.budget (Fintype.card (M.G Y l × M.G Y l')) (slots g) := by
  have h := frame_pc k hc hz hz' hr (D := slots g) (le_max_left _ _) (le_max_right _ _)
  exact PC.compress ((tables_exact.pc (by unfold slots; omega)).mpr h)

theorem native_ro (k : Type) [Field k] (o : RO.Order (M.G Y l × M.G Y l'))
    (hc : (c,d) ∈ g) (hz : c.x = 0) (hz' : d.x = 0) (hr : rowCount c ≠ rowCount d) :
    ∃ t, (program o (room p) (room_pos p) (triple (F := k))).Script (mask k g :: t) ∧
      (mask k g :: t).length ≤ testsBudget (M.G Y l) (M.G Y l') (slots g) +
        Programs.budget (Fintype.card (M.G Y l × M.G Y l'))
          (max (Fintype.card (M.G Y l)) (Fintype.card (M.G Y l'))) p := by
  obtain ⟨s,hs,hb,hm⟩ := frame_ro k o hc hz hz' hr (D := slots g)
    (le_max_left _ _) (le_max_right _ _)
  obtain ⟨u,hu,hk⟩ := Native.truncate hs hm
  exact ⟨u,((tables_exact (F := k)).system o _ (room_pos p)).symm ▸ hu,hk.trans hb⟩

end PersistentTrace.Differences
