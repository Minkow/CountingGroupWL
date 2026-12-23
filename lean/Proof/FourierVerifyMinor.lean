module
public import Proof.FourierVerifyHistory

@[expose] public section

/-! Uniform arithmetic bounds from the original pivot minor. This
avoids an exponential recurrence for heights of intermediate fractions. -/
set_option autoImplicit false
namespace PersistentTrace.RO
open Matrix
namespace Integral
variable {a b : ℚ} {B D : ℕ}

theorem mono (h : Integral B a) (hd : B ≤ D) : Integral D a := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_, rfl, hz.trans hd⟩

theorem sub (h : Integral B a) (g : Integral D b) : Integral (B+D) (a-b) := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨w, rfl, hw⟩ := g
  exact ⟨z-w, by simp, (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hz hw)⟩

theorem fraction (hb : b ≠ 0) (h : Integral D b) (k : Integral B (b*a)) :
    a.num.natAbs ≤ B ∧ a.den ≤ D := by
  obtain ⟨y, rfl, hy⟩ := h
  obtain ⟨x, hxy, hx⟩ := k
  have he : a = Rat.divInt x y := by
    rw [Rat.divInt_eq_div, eq_div_iff hb, mul_comm]
    exact hxy
  have hy' : y ≠ 0 := Int.cast_ne_zero.mp hb
  rw [he]
  constructor
  · by_cases hx' : x = 0
    · simp [hx', Rat.divInt_eq_div]
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hx')
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd _ hy'))).trans hx
  · rw [Rat.den_divInt, ite_eq_right hy']
    exact (Nat.div_le_self _ _).trans hy

variable {I : Type} [Fintype I]
theorem prod {f : I → ℚ} (h : ∀ i, Integral B (f i)) :
    Integral (B ^ Fintype.card I) (∏ i, f i) := by
  choose z hz hB using h
  refine ⟨∏ i, z i, by simp [hz], ?_⟩
  rw [Int.natAbs_prod]
  simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => hB i)

variable [DecidableEq I] {A : Matrix I I ℚ}

def detBound (s B : ℕ) := s.factorial * B^s

theorem det (h : ∀ i j, Integral B (A i j)) :
    Integral (detBound (Fintype.card I) B) A.det := by
  rw [det_apply', detBound, ← Fintype.card_perm (α := I)]
  apply Integral.sum
  intro σ
  rw [mul_comm]
  apply (prod (fun i => h (σ i) i)).times
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]

theorem adj (hB : 1 ≤ B) (h : ∀ i j, Integral B (A i j)) (i j : I) :
    Integral (detBound (Fintype.card I) B) (A.adjugate i j) := by
  rw [adjugate_apply]
  apply det
  intro k l
  rw [updateRow_apply, Pi.single_apply]
  split
  · apply Integral.mono _ hB
    split <;> exact signed (by simp)
  · exact h _ _
end Integral

namespace Pivot.History
open Integral
variable {S I : Type} [Fintype I] [DecidableEq I]
    {L : List (Row S ℚ)} {r : Transform S ℚ} (H : History L r I)

theorem numerator (u : Row S ℚ) :
    ∃ a : I → ℚ,
      (∀ j, r u j = u j - ∑ i, a i * H.row i j) ∧
      (∀ i, H.minor.det * a i = ∑ k, u (H.col k) * H.minor.adjugate k i) := by
  obtain ⟨a, ha⟩ := H.combination u
  refine ⟨a, ha, ?_⟩
  have he : a ᵥ* H.minor = (fun i => u (H.col i)) := by
    ext i
    exact (sub_eq_zero.mp ((ha _).symm.trans (H.cleared u i))).symm
  have hm := congrArg (fun z => z ᵥ* H.minor.adjugate) he
  rw [vecMul_vecMul, Matrix.mul_adjugate, vecMul_smul, vecMul_one] at hm
  exact fun i => congrFun hm i

def numBound (k B : ℕ) :=
  let D := detBound k B
  D*B + k * (k * (B*D) * B)

include H in
theorem residual {B : ℕ} (hB : 1 ≤ B) (hL : ∀ v ∈ L, ∀ j, Integral B (v j))
    {u : Row S ℚ} (hu : u ∈ L) (j : S) :
    (r u j).num.natAbs ≤ numBound (Fintype.card I) B ∧
    (r u j).den ≤ detBound (Fintype.card I) B := by
  have hm : ∀ i j, Integral B (H.minor i j) := fun i j => hL _ (H.original i) _
  obtain ⟨a, ha, hc⟩ := H.numerator u
  apply Integral.fraction H.invertible (Integral.det hm)
  rw [ha, mul_sub, Finset.mul_sum]
  simp_rw [← mul_assoc, hc]
  refine (Integral.det hm |>.mul (hL _ hu _)).sub (Integral.sum fun i => ?_)
  exact (Integral.sum fun k => (hL _ hu _).mul (Integral.adj hB hm k i)).mul
    (hL _ (H.original i) _)

end Pivot.History
end PersistentTrace.RO
