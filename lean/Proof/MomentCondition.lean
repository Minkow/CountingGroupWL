module
public import Proof.MomentCone
public import Proof.NativeInput
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Conditioning on a single positive assignment. Products and all
multipliers are measured at their ordinary degrees before cancellation. -/
noncomputable section
namespace PersistentTrace.Moments.Pseudo
set_option autoImplicit false
open Fourier MvPolynomial
variable {σ : Type} {P Q : MvPolynomial σ ℝ} {Ax : MvPolynomial σ ℝ → Prop}
    {D d : ℕ} (f : Pseudo Ax D)
    (bool : ∀ i, Ax (X i * X i - X i))

include bool in
theorem reduce (a : σ →₀ ℕ) (P : MvPolynomial σ ℝ)
    (h : 2*a.degree + P.totalDegree ≤ 2*D) :
    f.E ((monomial a 1 * monomial a 1) * P) = f.E (monomial a 1 * P) := by
  by_cases hz : a = 0
  · simp [hz,monomial_zero']
  obtain ⟨i,b,e,hb⟩ := remove a hz
  let u := monomial b (1 : ℝ)
  have hd : u.totalDegree = b.degree := bound_one
  have he : (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  have hq : (u*u*P).totalDegree + (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2*D := by
    have := totalDegree_mul u u
    have := totalDegree_mul (u*u) P
    omega
  have t : 2*b.degree + (X i * P).totalDegree ≤ 2*D := by
    have u' := totalDegree_mul (X i) P
    rw [totalDegree_X] at u'
    omega
  have ih := reduce b (X i * P) t
  have u₀ := f.vanishes _ _ (bool i) hq
  have g : monomial a (1 : ℝ) = X i * u := by
    rw [X,show u = monomial b 1 from rfl,monomial_mul_monomial,one_mul,e]
  rw [show u*u*P*(X i * X i - X i) =
    (X i*u)*(X i*u)*P - (u*u)*(X i*P) by ring, map_sub, sub_eq_zero] at u₀
  rw [g,u₀,show (X i*u)*P = u*(X i*P) by ring]
  exact ih
termination_by a.degree
decreasing_by omega

include bool in
theorem weight_nonneg (a : σ →₀ ℕ) (ha : a.degree ≤ D) : 0 ≤ f.E (monomial a 1) := by
  have h := f.positive _ (bound_one.le.trans ha)
  have e := f.reduce bool a 1 (by simp; omega)
  simpa only [mul_one] using (show 0 ≤ f.E (monomial a 1 * 1) by rw [← e,mul_one]; exact h)

def condition (bool : ∀ i, Ax (X i * X i - X i))
    (a : σ →₀ ℕ) (ha : a.degree + d ≤ D) (hp : 0 < f.E (monomial a 1)) :
    Pseudo Ax d where
  E := (f.E (monomial a 1))⁻¹ • f.E.comp (LinearMap.mul ℝ _ (monomial a 1))
  unit := by
    change (f.E (monomial a 1))⁻¹ * f.E (monomial a 1 * 1) = 1
    rw [mul_one,inv_mul_cancel₀ hp.ne']
  positive := by
    intro P hP
    change 0 ≤ (f.E (monomial a 1))⁻¹ * f.E (monomial a 1 * (P*P))
    apply mul_nonneg (inv_nonneg.mpr hp.le)
    have hu := totalDegree_mul P P
    rw [← f.reduce bool a (P*P) (by omega), mul_mul_mul_comm]
    exact f.positive _ ((totalDegree_mul _ _).trans (by rw [bound_one]; omega))
  vanishes := by
    intro P Q hQ hPQ
    change (f.E (monomial a 1))⁻¹ * f.E (monomial a 1 * (P*Q)) = 0
    rw [← mul_assoc,f.vanishes _ _ hQ, mul_zero]
    have e := totalDegree_mul (monomial a 1) P
    rw [bound_one] at e
    omega

theorem null (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D)
    (hz : f.E (P*P) = 0) : f.E (P*Q) = 0 := by
  have h (r : ℝ) : 0 ≤ f.E (Q*Q) + 2*r*f.E (P*Q) := by
    have hr : (Q + C r * P).totalDegree ≤ D :=
      (totalDegree_add _ _).trans (max_le hq ((InCone.scalar r P).trans hp))
    have e := f.positive _ hr
    rw [show (Q + C r * P)*(Q + C r * P) =
      Q*Q + C r * (P*Q) + C r * (P*Q) + C r * (C r * (P*P)) by ring] at e
    simp only [← MvPolynomial.smul_eq_C_mul, map_add,map_smul,smul_eq_mul,hz,mul_zero,add_zero] at e
    linarith
  by_contra hn
  have a := h (-(f.E (Q*Q)+1)/(2*f.E (P*Q)))
  rw [show f.E (Q*Q) + 2*(-(f.E (Q*Q)+1)/(2*f.E (P*Q)))*f.E (P*Q) = -1 by
    field_simp; ring] at a
  exact absurd a (by norm_num)

theorem input (ha : Ax P) (hP : P.totalDegree ≤ 2*D) : f.E P = 0 := by
  simpa using f.vanishes 1 P ha (by simpa using hP)

include bool in
theorem cancel (i : σ) (h : P.totalDegree + 2 ≤ 2*D) :
    f.E (P * X i * X i) = f.E (P * X i) := by
  have he : (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  have e := f.vanishes P _ (bool i) (by omega)
  rwa [mul_sub,← mul_assoc,map_sub,sub_eq_zero] at e

include bool in
theorem drop (i : σ) (hi : f.E (X i) = 1) (hD : 1 ≤ D) (hQ : Q.totalDegree ≤ D) :
    f.E (X i * Q) = f.E Q := by
  have a := f.cancel bool (P := 1) i (by simp; omega)
  simp only [one_mul,hi] at a
  have hc : (1-X i : MvPolynomial σ ℝ).totalDegree ≤ D := by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le (by simp) (by simpa using hD))
  have he : f.E ((1-X i)*(1-X i)) = 0 := by
    rw [mul_sub,sub_mul,sub_mul,one_mul,one_mul,mul_one,map_sub,map_sub,map_sub,hi,a,f.unit]
    ring
  have h := f.null hc hQ he
  rwa [sub_mul,one_mul,map_sub,sub_eq_zero,eq_comm] at h

include bool in
theorem kill (i : σ) (hi : f.E (X i) = 0) (hD : 1 ≤ D) (hQ : Q.totalDegree ≤ D) :
    f.E (X i * Q) = 0 := by
  apply f.null (by simpa using hD) hQ
  simpa [hi] using f.cancel bool (P := 1) i (by simp; omega)

end PersistentTrace.Moments.Pseudo
