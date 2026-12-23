module
public import Proof.FourierVerifyMeter

@[expose] public section

/-!
# Magnitudes during the cached pivot calculation

The bit measure counts one sign and the two binary magnitudes of the
reduced rational. The predicate on cached batches follows the pivot
selection used by the operation counter.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape.Heights
open Pivot

def exponent (n w : ℕ) : ℕ :=
  let s := checkWidth w
  4 * height s (s * (n+1)) + 1

def bitBound (n w : ℕ) : ℕ := 2 * exponent n w + 3

def size (q : ℚ) : ℕ := 1 + Nat.clog 2 (q.den+1) + Nat.clog 2 (q.num.natAbs+1)

def Small (n w : ℕ) (q : ℚ) : Prop :=
  RationalSize (exponent n w) q ∧ size q ≤ bitBound n w

variable {n w h k : ℕ} {q : ℚ}

private theorem magnitude {a d : ℕ} (h : a ≤ 2^d) : Nat.clog 2 (a+1) ≤ d+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  have : 1 ≤ 2^d := Nat.one_le_two_pow
  omega

theorem small (hq : RationalSize h q) (hh : h ≤ exponent n w) : Small n w q := by
  have h' := hq.mono hh
  refine ⟨h',?_⟩
  have hn := magnitude h'.1
  have hd := magnitude h'.2
  unfold size bitBound
  omega

theorem small_integral (hq : Integral k q) (hk : k ≤ 2^exponent n w) : Small n w q := by
  obtain ⟨z,rfl,hz⟩ := hq
  apply small (h := exponent n w) _ le_rfl
  rw [RationalSize,Rat.num_intCast,Rat.den_intCast]
  exact ⟨hz.trans hk,Nat.one_le_two_pow⟩

theorem small_sign (hq : Signed q) : Small n w q :=
  small_integral (Integral.signed hq) Nat.one_le_two_pow

theorem height_mono {s b t d : ℕ} (hs : s ≤ t) (hb : b ≤ d) : height s b ≤ height t d := by
  unfold height
  exact Nat.succ_le_succ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add hs hb) hs) (Nat.mul_le_mul_left 2 hs))
    (Nat.mul_le_mul_left 2 hb))

theorem logarithm (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

theorem paths_fit {s : ℕ} (hs : s ≤ checkWidth w) {j : ℕ} (hj : j ≤ n+1) :
    s^j ≤ 2^exponent n w := by
  have h : s^j ≤ 2^(s*j) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have hb := Nat.mul_le_mul hs hj
  unfold exponent height
  dsimp only
  omega

variable {S : Type}

def UpdateOK (n w : ℕ) (u v : Row S ℚ) (i j : S) : Prop :=
  Small n w (v i)⁻¹ ∧
  Small n w (u i * (v i)⁻¹) ∧
  Small n w (u i * (v i)⁻¹ * v j) ∧
  Small n w (u j - u i * (v i)⁻¹ * v j)

private theorem update_ok {u v : Row S ℚ} {i j : S}
    (a : StepShort h u v i j) (hh : 4*h+1 ≤ exponent n w) :
    UpdateOK n w u v i j :=
  ⟨small a.1 (by omega),small a.2.1 (by omega),
    small a.2.2.1 (by omega),small a.2.2.2 hh⟩

variable [DecidableEq S]

/-- Every residual coordinate tested and every arithmetic intermediate
in the cached update of the pivot routine. -/
def PivotsOK (n w : ℕ) (cols : List S) (Y : List (Row S ℚ × Row S ℚ)) : List S → Prop
  | [] => ∀ a ∈ Y, ∀ j, Small n w (a.2 j)
  | i::l =>
    (∀ a ∈ Y, ∀ j, Small n w (a.2 j)) ∧
    match Y.find? (fun a => decide (a.2 i ≠ 0)) with
    | none => PivotsOK n w cols Y l
    | some (_,v) => (∀ a ∈ Y, ∀ j, UpdateOK n w a.2 v i j) ∧
        PivotsOK n w cols (update cols i v Y) l

omit [DecidableEq S] in
private theorem batch_small {L : List (Row S ℚ)} {r : Transform S ℚ}
    (hl : ∀ u ∈ L, ∀ j, RationalSize h (r u j)) (hh : 4*h+1 ≤ exponent n w) :
    ∀ a ∈ batch L r, ∀ j, Small n w (a.2 j) := by
  rintro a ha j
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact small (hl u hu j) (by omega)

theorem cached {cols : List S} (hc : ∀ i, i ∈ cols) (L : List (Row S ℚ))
    (r : Transform S ℚ) (l : List S) (hL : Safe L h r l)
    (hh : 4*h+1 ≤ exponent n w) : PivotsOK n w cols (batch L r) l := by
  induction l generalizing r with
  | nil =>
    rw [PivotsOK]
    exact batch_small hL hh
  | cons i l ih =>
    rw [Safe] at hL
    rw [PivotsOK]
    have hf : (batch L r).find? (fun p => decide (p.2 i ≠ 0)) =
        (L.find? (fun u => decide (r u i ≠ 0))).map (fun u => (u, r u)) := by
      rw [batch,List.find?_map]
      rfl
    refine ⟨batch_small hL.1 hh,?_⟩
    rw [hf]
    cases e : L.find? (fun u => decide (r u i ≠ 0)) with
    | none =>
      rw [e] at hL
      exact ih r hL.2
    | some v =>
      rw [e] at hL
      change (∀ a ∈ batch L r, ∀ j, UpdateOK n w a.2 (r v) i j) ∧
        PivotsOK n w cols (update cols i (r v) (batch L r)) l
      rw [update_batch hc]
      refine ⟨?_,ih _ hL.2.2⟩
      intro a ha j
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact update_ok (hL.2.1 u hu j) hh

end PersistentTrace.RO.Tape.Heights
