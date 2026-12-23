module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Proof.FourierVerifyHeight

@[expose] public section

/-!
Arbitrary rational coefficients, independently of the signed programs
used by the proof compiler. The layer denominator includes both bit
choices, so the scaling is independent of the path of input bits.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Rational
variable {I : Type} [Fintype I]

def denominator (v : I → ℚ) : ℕ := ∏ i, (v i).den
def denBits (v : I → ℚ) : ℕ := ∑ i, Nat.clog 2 ((v i).den+1)
def numBits (v : I → ℚ) : ℕ := ∑ i, Nat.clog 2 ((v i).num.natAbs+1)

/-- Sign bit and the binary magnitudes of numerator and denominator. -/
def bits (v : I → ℚ) : ℕ := ∑ i,
  (1 + Nat.clog 2 ((v i).den+1) + Nat.clog 2 ((v i).num.natAbs+1))

theorem bits_split (v : I → ℚ) :
    bits v = Fintype.card I + denBits v + numBits v := by
  simp [bits, denBits, numBits, Finset.sum_add_distrib]

theorem denominator_pos (v : I → ℚ) : 0 < denominator v :=
  Finset.prod_pos (fun i _ => (v i).den_pos)

theorem denominator_bound (v : I → ℚ) : denominator v ≤ 2 ^ denBits v := by
  rw [denBits, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ =>
    (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))

theorem denominator_bits (v : I → ℚ) : denominator v ≤ 2 ^ bits v :=
  (denominator_bound v).trans (Nat.pow_le_pow_right (by decide)
    (by rw [bits_split]; omega))

theorem numerator_bound (v : I → ℚ) (i : I) : (v i).num.natAbs ≤ 2 ^ numBits v := by
  have h : Nat.clog 2 ((v i).num.natAbs+1) ≤ numBits v :=
    Finset.single_le_sum (f := fun j => Nat.clog 2 ((v j).num.natAbs+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) h))

theorem clear (v : I → ℚ) (i : I) : Integral (2^bits v) (denominator v * v i) := by
  obtain ⟨k,hk⟩ : (v i).den ∣ denominator v :=
    Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
  have hk' : k ≤ 2^denBits v :=
    (Nat.le_mul_of_pos_right k (v i).den_pos).trans (by
      rw [mul_comm, ← hk]; exact denominator_bound _)
  refine ⟨(k : ℤ) * (v i).num, ?_, ?_⟩
  · rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm, ← mul_assoc,
      Rat.mul_den_eq_num, mul_comm]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine (Nat.mul_le_mul hk' (numerator_bound v i)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [bits_split]; omega)

theorem unscale {d k : ℕ} {q : ℚ} (hd : 0 < d)
    (hd' : d ≤ 2^k) (h : Integral (2^k) (d*q)) : RationalSize k q :=
  Integral.fraction (by exact_mod_cast hd.ne') ⟨d, by simp, by simpa using hd'⟩ h

end PersistentTrace.RO.Rational
