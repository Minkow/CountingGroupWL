module
public import Proof.FourierMonomials
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Separation in bounded degree. This is a second, independent route to
the real SOS upper bound. We prove the order-unit property of 1 in the
truncated cone. M. Riesz extension then separates it from -1 without
assuming that an image of a positive semidefinite cone is closed. -/
noncomputable section
namespace PersistentTrace.Moments
set_option autoImplicit false
open Fourier MvPolynomial
variable {σ : Type} {P Q : MvPolynomial σ ℝ} {Ax : MvPolynomial σ ℝ → Prop}
    {D : ℕ}

/-- The finite-degree cone is closed under arbitrary nonnegative real scaling. -/
theorem scale (h : InCone Ax D P) {a : ℝ} (ha : 0 ≤ a) : InCone Ax D (C a * P) := by
  have e := h.scale_square (Real.sqrt a)
  rwa [← mul_assoc, ← map_mul, Real.mul_self_sqrt ha] at e

theorem cone_zero : InCone Ax D 0 := by
  simpa using (InCone.square (Ax := Ax) (P := 0) (D := D) (by simp))

theorem bound_one {a : σ →₀ ℕ} :
    ((monomial a) (1 : ℝ)).totalDegree = a.degree := totalDegree_monomial a one_ne_zero

theorem remove (a : σ →₀ ℕ) (ha : a ≠ 0) :
    ∃ (i : σ) (b : σ →₀ ℕ), Finsupp.single i 1 + b = a ∧ b.degree + 1 = a.degree := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hl : Finsupp.single i 1 ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have e := add_tsub_cancel_of_le hl
  exact ⟨i, _, e, by simpa [Nat.add_comm] using congrArg Finsupp.degree e⟩

/-- The identity 1 - (Xᵢu)² is the sum of 1-u², the square (u-Xᵢu)²
and a degree-bounded multiple of Xᵢ²-Xᵢ. -/
theorem complement (bool : ∀ i, Ax (X i * X i - X i)) (a : σ →₀ ℕ)
    (ha : a.degree ≤ D) : InCone Ax D (1 - (monomial a 1 * monomial a 1)) := by
  induction D generalizing a with
  | zero =>
    have := (Finsupp.degree_eq_zero_iff a).mp (by omega)
    simpa [this,monomial_zero'] using (cone_zero (Ax := Ax) (D := 0))
  | succ D ih =>
    by_cases hz : a = 0
    · simpa [hz,monomial_zero'] using (cone_zero (Ax := Ax) (D := D+1))
    obtain ⟨i,b,e,hb⟩ := remove a hz
    let u : MvPolynomial σ ℝ := monomial b 1
    have hu : u.totalDegree ≤ D := by unfold u; rw [bound_one]; omega
    have hx : (X i * u).totalDegree ≤ D+1 := (totalDegree_mul _ _).trans
      (by rw [totalDegree_X]; omega)
    have hd : (u + -(X i * u)).totalDegree ≤ D+1 :=
      (totalDegree_add _ _).trans (max_le (by omega) ((totalDegree_neg _).le.trans hx))
    have he : (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
    have hh : (-((u*u)+(u*u))).totalDegree + (X i * X i - X i : MvPolynomial σ ℝ).totalDegree ≤ 2*(D+1) := by
      rw [totalDegree_neg]
      have := totalDegree_mul u u
      have := totalDegree_add (u*u) (u*u)
      omega
    have lo : InCone Ax (D+1) (1-u*u) := by
      obtain ⟨n,m,t,r,w,ht,hr,eq⟩ := ih b (by omega)
      exact ⟨n,m,t,r,w,fun i => Nat.le_succ_of_le (ht i),
        fun j => ⟨(hr j).1,(hr j).2.trans (by omega)⟩,eq⟩
    have g : monomial a (1 : ℝ) = X i * u := by
      rw [X,show u = monomial b 1 from rfl,monomial_mul_monomial,one_mul,e]
    rw [g]
    convert (lo.add (.square hd)).add (.multiple (bool i) hh) using 1
    ring

theorem split (a : σ →₀ ℕ) (m n : ℕ) (h : a.degree ≤ m+n) :
    ∃ b c : σ →₀ ℕ, b+c=a ∧ b.degree ≤ m ∧ c.degree ≤ n := by
  induction m generalizing a with
  | zero => exact ⟨0,a,zero_add _,by simp,by omega⟩
  | succ m ih =>
    by_cases hz : a = 0
    · exact ⟨0,0,by simp [hz],by simp,by simp⟩
    obtain ⟨i,b,e,hb⟩ := remove a hz
    obtain ⟨x,y,rfl,hx,hy⟩ := ih b (by omega)
    exact ⟨Finsupp.single i 1 + x,y,(add_assoc _ _ _).trans e,
      by rw [map_add,Finsupp.degree_single]; omega,hy⟩

theorem halve (h : InCone Ax D (P+P)) : InCone Ax D P := by
  have u := scale h (show 0 ≤ (1:ℝ)/2 by norm_num)
  rwa [mul_add, ← add_mul, ← map_add, add_halves, map_one, one_mul] at u

theorem cross (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D)
    (a : InCone Ax D (1-P*P)) (b : InCone Ax D (1-Q*Q)) :
    InCone Ax D (1+P*Q) ∧ InCone Ax D (1-P*Q) := by
  constructor
  · have h := (totalDegree_add P Q).trans (max_le hp hq)
    apply halve
    convert (a.add b).add (.square h) using 1
    ring
  · have h := (totalDegree_add P (-Q)).trans (max_le hp ((totalDegree_neg _).le.trans hq))
    apply halve
    convert (a.add b).add (.square h) using 1
    ring

theorem term (bool : ∀ i, Ax (X i * X i - X i)) (a : σ →₀ ℕ)
    (ha : a.degree ≤ 2*D) (r : ℝ) : InCone Ax D (C |r| + monomial a r) := by
  obtain ⟨x,y,e,hx,hy⟩ := split a D D (by omega)
  have z := cross (bound_one.le.trans hx) (bound_one.le.trans hy)
    (complement bool x hx) (complement bool y hy)
  rw [monomial_mul_monomial,one_mul,e] at z
  rcases le_total 0 r with h|h
  · simpa [mul_add,C_mul_monomial, abs_of_nonneg h] using scale z.1 h
  · have u := scale z.2 (neg_nonneg.mpr h)
    rw [mul_sub,mul_one,C_mul_monomial,mul_one,map_neg,map_neg,sub_neg_eq_add] at u
    rwa [abs_of_nonpos h,map_neg]

/-- All directions of degree at most 2D are bounded by 1 in the order
induced by the truncated cone, with an explicit coefficient bound. -/
theorem order_unit (bool : ∀ i, Ax (X i * X i - X i)) (h : P.totalDegree ≤ 2*D) :
    InCone Ax D (C (∑ a ∈ P.support, |P.coeff a|) + P) := by
  have lift (S : Finset (σ →₀ ℕ)) (hS : S ⊆ P.support) :
      InCone Ax D (∑ a ∈ S, (C |P.coeff a| + monomial a (P.coeff a))) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (cone_zero (Ax := Ax) (D := D))
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (term bool _ ((le_totalDegree (hS (Finset.mem_insert_self _ _))).trans h) _).add
        (ih ((Finset.subset_insert a _).trans hS))
  have t := lift _ (Finset.Subset.refl _)
  rwa [Finset.sum_add_distrib, ← map_sum, ← as_sum] at t

abbrev Trunc (σ : Type) (D : ℕ) := restrictTotalDegree σ ℝ (2*D)

def cone (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) : PointedCone ℝ (Trunc σ D) where
  carrier := {P | InCone Ax D P.val}
  zero_mem' := cone_zero
  add_mem' ha hb := InCone.add ha hb
  smul_mem' := by
    rintro ⟨r,hr⟩ P h
    change InCone Ax D (r • P.val)
    rw [MvPolynomial.smul_eq_C_mul]
    exact scale h hr

def unit (σ : Type) (D : ℕ) : Trunc σ D :=
  ⟨1,(mem_restrictTotalDegree _ _ _).mpr (by simp)⟩

def atZero (σ : Type) (D : ℕ) : Trunc σ D →ₗ[ℝ] ℝ where
  toFun P := constantCoeff P.val
  map_add' _ _ := map_add _ _ _
  map_smul' := by
    intro r P
    change constantCoeff (r • P.val) = r * constantCoeff P.val
    rw [MvPolynomial.smul_eq_C_mul,map_mul,constantCoeff_C]

theorem separate (bool : ∀ i, Ax (X i * X i - X i)) (hn : ¬ InCone Ax D (-1)) :
    ∃ f : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, f 1 = 1 ∧
      ∀ P, P.totalDegree ≤ 2*D → InCone Ax D P → 0 ≤ f P := by
  let u := unit σ D
  let p := (atZero σ D).toPMap (ℝ ∙ u)
  have hpos (x : p.domain) (hx : x.val ∈ cone Ax D) : 0 ≤ p x := by
    change 0 ≤ atZero σ D x.val
    have hv : u.val = 1 := rfl
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show x.val ∈ ℝ ∙ u from x.property)
    rw [← hr] at hx ⊢
    change 0 ≤ constantCoeff (r • u.val)
    rw [hv,MvPolynomial.smul_eq_C_mul,mul_one,constantCoeff_C]
    by_contra! h
    change InCone Ax D (r • u.val) at hx
    rw [hv,MvPolynomial.smul_eq_C_mul,mul_one] at hx
    have q := scale hx (neg_nonneg.mpr (inv_nonpos.mpr h.le))
    rw [← map_mul,neg_mul,inv_mul_cancel₀ h.ne,map_neg,map_one] at q
    exact hn q
  have hdense (P : Trunc σ D) : ∃ x : p.domain, x.val + P ∈ cone Ax D := by
    let r := ∑ a ∈ P.val.support, |P.val.coeff a|
    refine ⟨⟨r • u, Submodule.mem_span_singleton.mpr ⟨r,rfl⟩⟩, ?_⟩
    change InCone Ax D (r • (1 : MvPolynomial σ ℝ) + P.val)
    rw [MvPolynomial.smul_eq_C_mul,mul_one]
    exact order_unit bool ((mem_restrictTotalDegree _ _ _).mp P.property)
  obtain ⟨f,hf,hpos'⟩ := riesz_extension _ p hpos hdense
  obtain ⟨F,hF⟩ := LinearMap.exists_extend f
  have he (a : Trunc σ D) : F a.val = f a := LinearMap.congr_fun hF a
  refine ⟨F,?_,fun P hP hp => ?_⟩
  · have h := (he u).trans (hf ⟨u,Submodule.mem_span_singleton_self _⟩)
    change F 1 = constantCoeff (1 : MvPolynomial σ ℝ) at h
    simpa using h
  · let a : Trunc σ D := ⟨P,(mem_restrictTotalDegree _ _ _).mpr hP⟩
    exact (he a).symm ▸ hpos' a hp

structure Pseudo (Ax : MvPolynomial σ ℝ → Prop) (D : ℕ) where
  E : MvPolynomial σ ℝ →ₗ[ℝ] ℝ
  unit : E 1 = 1
  positive : ∀ P, P.totalDegree ≤ D → 0 ≤ E (P*P)
  vanishes : ∀ P Q, Ax Q → P.totalDegree + Q.totalDegree ≤ 2*D → E (P*Q) = 0

theorem duality (bool : ∀ i, Ax (X i * X i - X i)) :
    (¬ ∃ c : SOS Ax, c.DegreeLE (2*D)) ↔ Nonempty (Pseudo Ax D) := by
  constructor
  · intro hn
    obtain ⟨E,he,h⟩ := separate (D := D) bool (fun hc => hn hc.certificate)
    refine ⟨E,he,fun P hp => ?_,fun P Q ha hd => ?_⟩
    · exact h _ ((totalDegree_mul _ _).trans (by omega)) (.square hp)
    · have hlo := h _ ((totalDegree_mul _ _).trans hd) (.multiple ha hd)
      have hd' : (-P).totalDegree + Q.totalDegree ≤ 2*D := by rwa [totalDegree_neg]
      have hhi := h _ ((totalDegree_mul _ _).trans hd') (.multiple ha hd')
      rw [neg_mul,map_neg] at hhi
      exact le_antisymm (neg_nonneg.mp hhi) hlo
  · rintro ⟨f⟩ ⟨c,hc⟩
    have e := congrArg f.E c.identity
    rw [map_neg,f.unit,map_add,map_sum,map_sum,
      Finset.sum_eq_zero (fun j _ => f.vanishes _ _ (c.ax j) (hc.2 j)),add_zero] at e
    have h : 0 ≤ (∑ i, f.E (c.base i * c.base i)) :=
      Finset.sum_nonneg (fun i _ => f.positive _ (by have := hc.1 i; omega))
    linarith

end PersistentTrace.Moments
