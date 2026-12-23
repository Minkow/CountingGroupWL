module
public import Proof.PortDiffTests
public import Proof.PortPCTable

@[expose] public section

/-! Eliminating every derived rank leaf in ordinary PC. A pair of
oppositely oriented views uses exactly the same indeterminates, so
the comparison may start on either side of a central match. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Tests Fourier MvPolynomial
open scoped Classical

variable {G H U V : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [Fintype U] [Fintype V] {D : ℕ} {bad : Finset (U × V) → Prop}

structure PCViews (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (K : Type) [Field K]
    (bad : Finset (U × V) → Prop) (D : ℕ) where
  fwd : PCIndex G H K bad D
  rev : PCIndex H G K bad D
  agree : ∀ a b, rev.index (b,a) = fwd.index (a,b)

namespace PCViews
variable {K : Type} [Field K] (A : PCViews G H K bad D)

theorem compile {s : Finset (G × H)} (h : Exclude Enhanced D s)
    (rank : ∀ c d, c ∈ Subgroup.center G → d ∈ Subgroup.center H → rowCount c ≠ rowCount d →
      Derive bad D (A.fwd.guard {(c,d)})) :
    Derive bad D (A.fwd.guard s) := by
  induction h with
  | rowConflict a b c hn hd => exact A.fwd.tests _ (.rowConflict a b c hn hd)
  | columnConflict b a c hn hd => exact A.fwd.tests _ (.columnConflict b a c hn hd)
  | forbidden he hd =>
    rcases he with he|⟨c,d,rfl,hc,hd',hn⟩
    · exact A.fwd.tests _ (.forbidden he hd)
    · exact rank c d hc hd' hn
  | weaken _ h hd ih =>
    exact ih.weaken (Finset.image_mono _ h) (Finset.card_image_le.trans hd)
  | @row t a hd _ ih =>
    apply Derive.eliminate (fun b => A.fwd.index (a,b)) _
      ((Nat.succ_le_succ Finset.card_image_le).trans hd) (A.fwd.row a)
    intro b
    rw [← Finset.image_insert]
    exact ih b
  | @column t b hd _ ih =>
    apply Derive.eliminate (fun a => A.rev.index (b,a)) _
      ((Nat.succ_le_succ Finset.card_image_le).trans hd) (A.rev.row b)
    intro a
    rw [A.agree,← Finset.image_insert]
    exact ih a

def table (G H K : Type) [Group G] [Group H] [Fintype G] [Fintype H] [Field K] (hd : 1 ≤ D) :
    PCViews G H K (U := G) (V := H) TableBad D :=
  ⟨PCIndex.forward G H K hd,PCIndex.backward G H K hd,fun _ _ => rfl⟩

attribute [local instance high] Port.vertexDecEq

def graph (K : Type) [Field K] (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D) :
    PCViews G H K (Port.Forbidden G H) D where
  fwd := {
    index := Port.elemPair
    row := Port.element_row K hc hg hd
    tests := fun _ ht => (Port.transfer hc hg hd ht).pc K }
  rev := {
    index := Port.elemPair ∘ Prod.swap
    row := Port.element_column K hc hg hd
    tests := fun t ht => by
      have h := (Port.transfer hc hg hd (ht.switch table_flip)).pc K
      rw [Tests.flip, Finset.image_image] at h
      exact h }
  agree _ _ := rfl

end PCViews

variable {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    {I X L Y : Type} [DecidableEq I]
    [AddCommGroup X] [AddCommGroup L] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) L] [Module (ZMod p) Y]
    {M : Frame (ZMod p) I X} {l l' : Label (ZMod p) X L}
    [Fintype (M.G Y l)] [Fintype (M.G Y l')]

theorem pc_directions [Fintype I] [Nontrivial L]
    (A : PCViews (M.G Y l) (M.G Y l') (ZMod p) bad D) (hd : 5 ≤ D)
    (a : M.G Y l) (b : M.G Y l') (hn : ¬ FrameOK a b) :
    Derive bad D (MvPolynomial.X (A.fwd.index (a,b)) : MvPolynomial (U × V) (ZMod p)) := by
  have hK := Form.naturalScalars_zmod p
  have H : Derive bad D (A.fwd.guard {(a,b)}) := by
    apply A.compile (direction_exclusion hK hd hn)
    intro c d hc hd' h
    have ht := Finset.mem_singleton_self (c,d)
    have hz := (M.center_eq Y l c).mp hc
    have hz' := (M.center_eq Y l' d).mp hd'
    rcases frame_cases hK hd (by rw [Finset.card_singleton]; omega) ht hz hz' h with
      he|⟨i,j,r,t,hi,hj,rfl,rfl,hij⟩
    · exact A.fwd.tests _ he
    let P := axisChart M Y l i hi hK
    let Q := axisChart M Y l' j hj hK
    rcases lt_or_gt_of_ne (plane_rank i j hij) with hl|hl
    · have hp := A.rev.rank (RingHom.id (ZMod p)) Q P hd (Finset.mem_singleton_self _)
        (by rw [Finset.card_singleton]; omega) hl
      unfold PCIndex.guard at hp ⊢
      rwa [Finset.image_singleton, A.agree, ← Finset.image_singleton] at hp
    exact A.fwd.rank (RingHom.id (ZMod p)) P Q hd ht (by rw [Finset.card_singleton]; omega) hl
  simpa [PCIndex.guard] using H

end PersistentTrace.Differences
