module
public import Proof.FourierStageGame
public import Proof.FourierOrders

@[expose] public section

/-!
Logarithmic counting WL dimension on the synchronized pair. We always
exchange the first layer. The field choice in a PC lower-bound proof
has no role in this strategy.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open Game Family Counting Encoding Synch
variable {d e m : ℕ}

section FirstLayer
variable {n t V W V' W' : Type} [Fintype n] [Fintype t] [DecidableEq n]
    [AddCommGroup V] [Module (ZMod 7) V] [AddCommGroup W] [Module (ZMod 7) W]
    [AddCommGroup V'] [Module (ZMod 13) V'] [AddCommGroup W'] [Module (ZMod 13) W']
    (L : Layer (ZMod 7) V W) (R : Layer (ZMod 13) V' W')
    {A : t → Matrix n n (ZMod 7)} {B k : ℕ} {i : n}

def firstStrategy (D : LocalData A i B L.lo L.hi) (h : Data (delta A) cost)
    (hd : 33 < Fintype.card n) (hk : 48 * (k * (2*B)) < Fintype.card n) :
    GroupStrategy (Source L R) (Target L R) k := by
  apply stageStrategy (L := L) D χ₇ χ₇ (R.act χ₁₃) (R.act χ₁₃⁻¹) (MulEquiv.inv C₃)
    _ _ h hd hk
  · intro j
    exact map_inv χ₇ j
  · intro j
    apply MulEquiv.ext
    intro z
    change R.act χ₁₃⁻¹ j⁻¹ z = _
    rw [R.act_apply, R.act_apply, MonoidHom.inv_apply, map_inv χ₁₃, inv_inv]

end FirstLayer

variable (A : Full (ZMod 7) d) (B : Full (ZMod 13) d) (j : Fin d)

theorem solvable_wl (h : Data (delta A) cost) (hm : 2*(m+1) ≤ d/(64*1214)) :
    Through (sourceTable A B j) (targetTable A B j) m := by
  obtain ⟨hd, hk⟩ := LocalData.cutoff (by decide : 0 < 1214) (by omega) hm
  have hdim : 33 < Fintype.card (Fin d) := by simpa using hd
  have h' : 48*((m+1)*(2*Pattern.B₀ Slots)) < Fintype.card (Fin d) := by
    rw [bound18, Fintype.card_fin, ← Nat.mul_assoc (m+1), Nat.mul_comm (m+1) 2]
    exact hk
  let S := firstStrategy (Pattern.layer A firstSlot j) (Pattern.layer B firstSlot j)
    (Pattern.localData A firstSlot (Fin 0 → ZMod 7) j) h hdim h'
  exact S.groupWL le_rfl

def jointCutoff := (2*(64*1214)) * jointScale

theorem solvable_log (h : Data (delta A) cost) (hd : d = 8192 * e) (he : 0 < e)
    (hm : (m+1) * jointCutoff ≤ Nat.clog 2 (Nat.card (sourceTable A B j))) :
    Through (sourceTable A B j) (targetTable A B j) m := by
  rw [source_card] at hm
  have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (joint_growth A B hd he).2
  have hmul : (2*(m+1))*(64*1214) ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ jointScale_pos
    rw [Nat.mul_comm jointScale, Nat.mul_assoc (2*(m+1)), Nat.mul_comm 2 (m+1),
      Nat.mul_assoc (m+1)]
    exact hm.trans hlog
  apply solvable_wl A B j h
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (hmul.trans (by omega))

end PersistentTrace.Fourier
