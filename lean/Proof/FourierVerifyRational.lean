module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Proof.FourierVerifyDenominators

@[expose] public section

/-! Clearing layer denominators in an arbitrary rational matrix product.
The two transitions of a variable share a single positive multiplier. -/
set_option autoImplicit false
namespace PersistentTrace.RO.Rational
open Pivot

structure Program (X S : Type) where
  start : Row S ℚ
  step : X → Bool × S × S → ℚ
  stop : Row S ℚ

namespace Program
variable {X S : Type} [Fintype S] (P : Program X S)

def advance (x : X) (b : Bool) : Transform S ℚ where
  toFun u j := ∑ i, u i * P.step x (b,i,j)
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext j; simp [Finset.mul_sum, mul_assoc]

def run (a : X → Bool) : List X → Transform S ℚ
  | [] => LinearMap.id
  | x :: l => (run a l).comp (P.advance x (a x))

def value (l : List X) (a : X → Bool) := Machine.dot P.stop (P.run a l P.start)

def scaled : Program X S where
  start i := denominator P.start * P.start i
  step x p := denominator (P.step x) * P.step x p
  stop i := denominator P.stop * P.stop i

def factor (l : List X) : ℕ := (l.map (fun x => denominator (P.step x))).prod
def encoding (l : List X) : ℕ := (l.map (fun x => bits (P.step x))).sum

def rowFactor (l : List X) := P.factor l * denominator P.start

def rowBits (l : List X) :=
  bits P.start + P.encoding l + l.length * Nat.clog 2 (Fintype.card S)

def totalBits (l : List X) :=
  bits P.start + P.encoding l + bits P.stop + (l.length+1)*Nat.clog 2 (Fintype.card S)

theorem factor_pos (l : List X) : 0 < P.factor l := by
  apply List.prod_pos
  intro d hd
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
  exact denominator_pos _

theorem factor_bound (l : List X) : P.factor l ≤ 2^P.encoding l := by
  induction l with
  | nil => simp [factor, encoding]
  | cons x l ih =>
    change denominator (P.step x) * P.factor l ≤ 2^(bits (P.step x) + P.encoding l)
    rw [pow_add]
    exact Nat.mul_le_mul (denominator_bits _) ih

theorem rowFactor_pos (l : List X) : 0 < P.rowFactor l :=
  Nat.mul_pos (P.factor_pos l) (denominator_pos _)

theorem rowFactor_bound (l : List X) : P.rowFactor l ≤ 2^P.rowBits l := by
  rw [rowFactor, rowBits, mul_comm]
  apply (Nat.mul_le_mul (denominator_bits _) (P.factor_bound l)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem advance_scaled (x : X) (b : Bool) (u : Row S ℚ) :
    P.scaled.advance x b u =
      (denominator (P.step x) : ℚ) • P.advance x b u := by
  ext j
  simp only [advance, LinearMap.coe_mk, AddHom.coe_mk, scaled, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem run_scaled (a : X → Bool) (l : List X) (u : Row S ℚ) :
    P.scaled.run a l u = (P.factor l : ℚ) • P.run a l u := by
  induction l generalizing u with
  | nil => simp [run, factor]
  | cons x l ih =>
    rw [run, run, LinearMap.comp_apply, LinearMap.comp_apply, ih, advance_scaled,
      map_smul, smul_smul]
    change _ = ((denominator (P.step x) * P.factor l : ℕ):ℚ) • _
    rw [Nat.cast_mul, mul_comm]

theorem start_scaled (a : X → Bool) (l : List X) :
    P.scaled.run a l P.scaled.start = (P.rowFactor l : ℚ) • P.run a l P.start := by
  rw [run_scaled]
  have hs : P.scaled.start = (denominator P.start : ℚ) • P.start := rfl
  rw [hs, map_smul, smul_smul, rowFactor, Nat.cast_mul]

theorem value_scaled (a : X → Bool) (l : List X) :
    P.scaled.value l a = ((P.rowFactor l * denominator P.stop : ℕ):ℚ) * P.value l a := by
  rw [value, P.start_scaled, value, Nat.cast_mul]
  simp only [Machine.dot, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, scaled, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem zero_scaled_iff (a : X → Bool) (l : List X) :
    P.scaled.value l a = 0 ↔ P.value l a = 0 := by
  have hp := Nat.mul_pos (P.rowFactor_pos l) (denominator_pos P.stop)
  rw [P.value_scaled, mul_eq_zero]
  exact or_iff_right (by exact_mod_cast hp.ne')

theorem advance_bits {k : ℕ} {u : Row S ℚ} (hu : ∀ i, Integral (2^k) (u i))
    (x : X) (b : Bool) (j : S) :
    Integral (2^(k + bits (P.step x) + Nat.clog 2 (Fintype.card S)))
      (P.scaled.advance x b u j) := by
  apply (Integral.sum (f := fun i => u i * P.scaled.step x (b,i,j))
    (fun i => (hu i).mul (clear (P.step x) (b,i,j)))).mono
  rw [pow_add, pow_add, mul_comm (Fintype.card S)]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem run_bits {k : ℕ} {u : Row S ℚ} (hu : ∀ i, Integral (2^k) (u i))
    (a : X → Bool) (l : List X) (j : S) :
    Integral (2^(k + P.encoding l + l.length * Nat.clog 2 (Fintype.card S)))
      (P.scaled.run a l u j) := by
  induction l generalizing k u with
  | nil => simpa [run, encoding] using hu j
  | cons x l ih =>
    rw [run, LinearMap.comp_apply]
    have he := ih (P.advance_bits hu x (a x))
    rw [show P.encoding (x::l) = bits (P.step x) + P.encoding l from rfl,
      List.length_cons, Nat.succ_mul]
    exact he.mono (Nat.pow_le_pow_right (by decide) (by omega))

theorem scaled_path_bits (a : X → Bool) (l : List X) (j : S) :
    Integral (2^P.rowBits l) (P.scaled.run a l P.scaled.start j) :=
  P.run_bits (clear P.start) a l j

theorem original_path_bits (a : X → Bool) (l : List X) (j : S) :
    RationalSize (P.rowBits l) (P.run a l P.start j) := by
  apply unscale (P.rowFactor_pos l) (P.rowFactor_bound l)
  have h := P.scaled_path_bits a l j
  rw [start_scaled] at h
  exact h

theorem scaled_value_bits (a : X → Bool) (l : List X) :
    Integral (2^P.totalBits l) (P.scaled.value l a) := by
  have h := Integral.sum (f := fun j => P.scaled.run a l P.scaled.start j * P.scaled.stop j)
    (fun j => (P.scaled_path_bits a l j).mul (clear P.stop j))
  apply h.mono
  apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (b := 2) (by decide) _)).trans
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold rowBits totalBits
  rw [Nat.succ_mul]
  omega

theorem original_value_bits (a : X → Bool) (l : List X) :
    RationalSize (P.totalBits l) (P.value l a) := by
  apply unscale (Nat.mul_pos (P.rowFactor_pos l) (denominator_pos P.stop))
  · apply (Nat.mul_le_mul (P.rowFactor_bound l) (denominator_bits _)).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold rowBits totalBits
    rw [Nat.succ_mul]
    omega
  · rw [← value_scaled]
    exact P.scaled_value_bits a l

end Program
end PersistentTrace.RO.Rational
