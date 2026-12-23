module
public import Proof.FourierGrowth
public import Proof.FourierSynchronized

@[expose] public section

/-!
Uniform growth constants for all three types of input. The estimates
only use the dimension bounds of the subspace encoding and the exact
orders of the point groups, semidirect products and port graphs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace PersistentTrace.Fourier
open Counting Family Encoding Synch

def layerScale (p : ℕ) := p * (cap Slots * 8192)

def jointScale :=
  ((layerScale 7 + layerScale 7) + (layerScale 13 + layerScale 13)) + 2

def portScale := 4 + 2 * jointScale

theorem layerScale_pos {p : ℕ} [Fact p.Prime] : 0 < layerScale p :=
  Nat.mul_pos (Fact.out : p.Prime).pos (Nat.mul_pos (by unfold cap; exact Nat.succ_pos _) (by decide))

theorem jointScale_pos : 0 < jointScale := Nat.succ_pos _
theorem portScale_pos : 0 < portScale := Nat.add_pos_left (by decide) _

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

theorem layer_growth (T : Full (ZMod p) d) (hd : d = 8192*e) (he : 0 < e) :
    2^e ≤ p^(exponent T firstSlot) ∧ p^(exponent T firstSlot) ≤ 2^(layerScale p*e) := by
  have hdim := exponent_bounds T firstSlot (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hdim
  have hp := (Fact.out : p.Prime).two_le
  constructor
  · exact (Nat.pow_le_pow_left hp e).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · have hE : exponent T firstSlot ≤ cap Slots * (8192*e) := hdim.2.trans_eq (by rw [← hd])
    have ep : layerScale p * e = p * (cap Slots * (8192*e)) :=
      (Nat.mul_assoc _ _ _).trans (congrArg (p * ·) (Nat.mul_assoc _ _ _))
    have hp' : p ≤ 2^p := Nat.lt_two_pow_self.le
    exact (Nat.pow_le_pow_left hp' _).trans
      ((pow_mul 2 p _).symm.le.trans (Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left p hE).trans_eq ep.symm)))

private lemma product_growth {m n k l : ℕ} (hm : m ≤ 2^(k*e)) (hn : n ≤ 2^(l*e)) :
    m*n ≤ 2^((k+l)*e) := by
  rw [Nat.add_mul, pow_add]
  exact Nat.mul_le_mul hm hn

theorem joint_growth (A : Full (ZMod 7) d) (B : Full (ZMod 13) d)
    (hd : d = 8192*e) (he : 0 < e) :
    2^e ≤ tableOrder A B ∧ tableOrder A B ≤ 2^(jointScale*e) := by
  have hA := layer_growth A hd he
  have hB := layer_growth B hd he
  have h₃ : 3 ≤ 2^(2*e) := (show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · exact hA.1.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (by decide)))).trans (Nat.le_mul_of_pos_right _ (by decide))))
  · exact product_growth (product_growth (product_growth hA.2 hA.2)
      (product_growth hB.2 hB.2)) h₃

theorem port_growth (A : Full (ZMod 7) d) (B : Full (ZMod 13) d)
    (hd : d = 8192*e) (he : 0 < e) :
    2^e ≤ tableOrder A B + 13*(tableOrder A B)^2 ∧
      tableOrder A B + 13*(tableOrder A B)^2 ≤ 2^(portScale*e) :=
  ⟨(joint_growth A B hd he).1.trans (Nat.le_add_right _ _),
    graph_growth he (joint_growth A B hd he).2⟩

end PersistentTrace.Fourier
