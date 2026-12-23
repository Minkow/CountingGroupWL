module
public import Proof.PortDiffROTests
public import Proof.RowPrograms

@[expose] public section

/-! Apply finite differences on both orientations of each central match.
Cache all resulting direction exclusions for the additive test. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Encoding Fourier Tests RO RO.System
open scoped Classical

def rankCap (x q : ℕ) := ((q-1)*x) * stage x x + last x x

theorem rank_bound (x : ℕ) {m p q : ℕ} (hm : m ≤ x) (hp : p ≤ q) :
    budget x m p ≤ rankCap x q := by
  apply (polynomial x m p).trans
  unfold rankCap stage last finishCost pairCost queryCost sumCost
  gcongr

def extraTests (x q D : ℕ) := (x+1)^D * testStep x (rankCap x q)

variable {X F : Type} [Fintype X] [Field F] {C : RO.System X F} {S : Pool X F}
    {p q D : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    {I Z L Y : Type} [DecidableEq I]
    [AddCommGroup Z] [AddCommGroup L] [AddCommGroup Y]
    [Module (ZMod p) Z] [Module (ZMod p) L] [Module (ZMod p) Y]
    {M : Frame (ZMod p) I Z} {l l' : Label (ZMod p) Z L}
    [Fintype (M.G Y l)] [Fintype (M.G Y l')]

theorem rank_leaf (V : Duplex (M.G Y l) (M.G Y l') C S D) (hd : 5 ≤ D)
    (hp : p ≤ q) (hw : room p ≤ C.width)
    (c : M.G Y l) (d : M.G Y l') (hc : c ∈ Subgroup.center (M.G Y l))
    (hd' : d ∈ Subgroup.center (M.G Y l')) (hr : rowCount c ≠ rowCount d) :
    C.Cost S (rankCap (Fintype.card X) q) (V.fwd.guard {(c,d)}) := by
  have hK := Form.naturalScalars_zmod p
  have ht := Finset.mem_singleton_self (c,d)
  have hz := (M.center_eq Y l c).mp hc
  have hz' := (M.center_eq Y l' d).mp hd'
  rcases frame_cases hK hd (by rw [Finset.card_singleton]; omega) ht hz hz' hr with
    he|⟨i,j,r,t,hi,hj,rfl,rfl,hij⟩
  · exact (V.fwd.tests _ he).cost.mono (Nat.zero_le _)
  let P := axisChart M Y l i hi hK
  let Q := axisChart M Y l' j hj hK
  have h₁ := V.sizes.2.1
  have h₂ := V.sizes.2.2
  have h₃ := rank_bound (Fintype.card X) le_rfl hp
  rcases lt_or_gt_of_ne (plane_rank i j hij) with hl|hl
  · rw [← V.reverse_guard]
    exact (rank_cost V.rev Q P hw hd (mem_flip.mpr ht)
      (by rw [flip_card,Finset.card_singleton]; omega) hl h₂ h₁).mono h₃
  exact (rank_cost V.fwd P Q hw hd ht (by rw [Finset.card_singleton]; omega)
    hl h₁ h₂).mono h₃

theorem prepare [Fintype I] [Nontrivial L]
    (V : Duplex (M.G Y l) (M.G Y l') C S D) (hd : 5 ≤ D)
    (hp : p ≤ q) (hw : room p ≤ C.width) :
    ∃ T : Extension S, T.val.card ≤ S.card + extraTests (Fintype.card X) q D ∧
      ∀ a b, ¬ FrameOK a b → C.Derived T.val (V.fwd.guard {(a,b)}) := by
  have h₀ := (room_bound _).1.trans hw
  obtain ⟨T,hT,h⟩ := more_tests V (by omega) (rank_leaf V hd hp hw)
  exact ⟨T,hT,fun _ _ hn => h _ (direction_exclusion (Form.naturalScalars_zmod p) hd hn)⟩

end PersistentTrace.Differences.Programs
