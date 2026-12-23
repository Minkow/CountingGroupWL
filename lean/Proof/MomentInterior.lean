module
public import Proof.MomentOpen
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Geometric separation in ordinary finite-dimensional coordinates.
We give two proofs of interiority and use the quotient Gram argument
for separation. Both proofs avoid any closed-image premise.
The cone is the full inverse image of the SOS cone modulo allowed axiom
multiples. The argument applies to every linear choice of coordinates. -/
noncomputable section
namespace PersistentTrace.Moments
set_option autoImplicit false
open Fourier MvPolynomial
open scoped Classical

variable {σ V : Type} [Fintype σ] {Ax : MvPolynomial σ ℝ → Prop}
    {D : ℕ} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] Trunc σ D)

def body (Ax : MvPolynomial σ ℝ → Prop) (e : V ≃ₗ[ℝ] Trunc σ D) : Set V :=
  {x | InCone Ax D (e x).val}

omit [Fintype σ] [FiniteDimensional ℝ V] in
theorem body_convex : Convex ℝ (body Ax e) := by
  intro x hx y hy a b ha hb _
  change InCone Ax D (e (a • x + b • y)).val
  rw [map_add,map_smul,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul]
  exact (scale hx ha).add (scale hy hb)

def radius (x : V) : ℝ :=
  ∑ a ∈ monomials σ (2*D), |(e x).val.coeff a|

theorem continuous_radius : Continuous (radius e) := by
  apply continuous_finsetSum
  intro a _
  let f := ((lcoeff ℝ a).comp (Trunc σ D).subtype).comp e.toLinearMap
  exact f.continuous_of_finiteDimensional.abs

theorem interior_one (bool : ∀ i, Ax (X i * X i - X i)) :
    e.symm (unit σ D) ∈ interior (body Ax e) := by
  let u := e.symm (unit σ D)
  let B := {x | radius e (x-u) < 1}
  have ho : IsOpen B :=
    isOpen_lt ((continuous_radius e).comp (continuous_id.sub continuous_const)) continuous_const
  have hu : u ∈ B := by
    change radius e (u-u) < 1
    simp [radius]
  refine interior_maximal (t := B) ?_ ho hu
  intro x hx
  let P := (e (x-u)).val
  have hp : P.totalDegree ≤ 2*D :=
    (mem_restrictTotalDegree _ _ _).mp (e (x-u)).property
  have he : e u = unit σ D := e.apply_symm_apply _
  have ha : P = (e x).val - 1 := by unfold P; rw [map_sub,he]; rfl
  let r := ∑ a ∈ P.support, |P.coeff a|
  have hr : r ≤ radius e (x-u) := Finset.sum_le_sum_of_subset_of_nonneg
    (charged_of_degree hp) (fun _ _ _ => abs_nonneg _)
  have extra := scale (InCone.square (Ax := Ax) (P := 1) (D := D) (by simp))
    (sub_nonneg.mpr (hr.trans (le_of_lt hx)))
  have t := (order_unit bool hp).add extra
  change InCone Ax D (C r + P + C (1-r) * (1*1)) at t
  rw [map_sub,map_one,one_mul,mul_one,ha] at t
  change InCone Ax D (e x).val
  convert t using 1
  ring

omit [Fintype σ] [FiniteDimensional ℝ V] in
theorem add_interior {x y : V} (h : x ∈ interior (body Ax e)) (hy : y ∈ body Ax e) :
    x + y ∈ interior (body Ax e) := by
  let O := (fun z => z-y) ⁻¹' interior (body Ax e)
  have hO : IsOpen O := isOpen_interior.preimage (continuous_id.sub continuous_const)
  refine interior_maximal (t := O) ?_ hO (by change x+y-y ∈ interior _; simpa using h)
  intro z hz
  have t : InCone Ax D (e (z-y)).val := interior_subset (show z-y ∈ interior (body Ax e) from hz)
  have a := t.add hy
  rwa [← Submodule.coe_add,← map_add,sub_add_cancel] at a

theorem strict_positive (bool : ∀ i, Ax (X i * X i - X i)) (hn : ¬ InCone Ax D (-1)) :
    ∃ f : V →ₗ[ℝ] ℝ, f (e.symm (unit σ D)) = 1 ∧ ∀ y ∈ body Ax e, 0 ≤ f y := by
  let u := e.symm (unit σ D)
  have hu : u ∈ interior (body Ax e) := Gram.pullback e bool
  have h : -u ∉ interior (body Ax e) := by
    intro h
    have a : InCone Ax D (e (-u)).val :=
      interior_subset (s := body Ax e) h
    rw [map_neg,show e u = _ from e.apply_symm_apply _] at a
    exact hn a
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open
    (body_convex (Ax := Ax) e).interior isOpen_interior h
  have hp : 0 < f u := by
    have := hf u hu
    rw [map_neg] at this
    linarith
  refine ⟨(f u)⁻¹ • f.toLinearMap,inv_mul_cancel₀ hp.ne',?_⟩
  intro y hy
  change 0 ≤ (f u)⁻¹ * f y
  apply mul_nonneg (inv_nonneg.mpr hp.le)
  by_contra! hh
  let r := (2*f u+1)/(-f y)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hs : r • y ∈ body Ax e := by
    change InCone Ax D (e (r • y)).val
    rw [map_smul,Submodule.coe_smul_of_tower,MvPolynomial.smul_eq_C_mul]
    exact scale hy hr
  have a := hf _ (add_interior e hu hs)
  rw [map_neg,map_add,map_smul,smul_eq_mul] at a
  have b : r * (-f y) = 2*f u+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hh.ne)
  rw [mul_neg] at b
  linarith

/-- The real separation assertion in the ambient polynomial space.
Finite-dimensional coordinates are supplied by an arbitrary basis. -/
theorem geometric_separation (bool : ∀ i, Ax (X i * X i - X i)) (hn : ¬ InCone Ax D (-1)) :
    ∃ F : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, F 1 = 1 ∧
      ∀ P, P.totalDegree ≤ 2*D → InCone Ax D P → 0 ≤ F P := by
  let b := Module.finBasis ℝ (Trunc σ D)
  obtain ⟨f,hf,hpos⟩ := strict_positive b.equivFun.symm bool hn
  obtain ⟨F,hF⟩ := (f.comp b.equivFun.toLinearMap).exists_extend
  have he (a : Trunc σ D) : F a.val = f (b.equivFun a) := LinearMap.congr_fun hF a
  refine ⟨F,(he (unit σ D)).trans hf,fun P hP hp => ?_⟩
  let a : Trunc σ D := ⟨P,(mem_restrictTotalDegree _ _ _).mpr hP⟩
  change 0 ≤ F a.val
  rw [he]
  apply hpos
  change InCone Ax D (b.equivFun.symm (b.equivFun a)).val
  rw [b.equivFun.symm_apply_apply]
  exact hp

/-- The geometric argument supplies a pseudoexpectation with the exact
truncation for the conditioning proof. Both signs of each allowed
multiple must vanish. -/
theorem geometric_dual (bool : ∀ i, Ax (X i * X i - X i))
    (hn : ¬ ∃ c : SOS Ax, c.DegreeLE (2*D)) : Nonempty (Pseudo Ax D) := by
  obtain ⟨E,he,h⟩ := geometric_separation (D := D) bool (fun hc => hn hc.certificate)
  refine ⟨E,he,fun P hp => ?_,fun P Q ha hd => ?_⟩
  · exact h _ ((totalDegree_mul _ _).trans (by omega)) (.square hp)
  · have hlo := h _ ((totalDegree_mul _ _).trans hd) (.multiple ha hd)
    have hd' : (-P).totalDegree + Q.totalDegree ≤ 2*D := by rwa [totalDegree_neg]
    have hhi := h _ ((totalDegree_mul _ _).trans hd') (.multiple ha hd')
    rw [neg_mul,map_neg] at hhi
    exact le_antisymm (neg_nonneg.mp hhi) hlo

/-- The complete route through the quotient Gram map, geometric
separation, generator conditioning and compression of the squares. -/
theorem gram_upper {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (h : Fintype.card G = Fintype.card H) (hn : IsEmpty (G ≃* H)) :
    let d := Nat.clog 2 (Fintype.card G) + 3
    ∃ c : SOS (Native.Tables G H ℝ), c.DegreeLE (2*d) ∧
      c.Charges (monomials (G × H) (2*d)) ∧ c.n ≤ (monomials (G × H) d).card := by
  let d := Nat.clog 2 (Fintype.card G) + 3
  suffices t : ∃ c : SOS (Native.Tables G H ℝ), c.DegreeLE (2*d) by
    obtain ⟨c,hc⟩ := t
    obtain ⟨u,hu,hs,hl,_⟩ := compact c hc
    exact ⟨u,hu,hs,hl⟩
  by_contra bad
  obtain ⟨f⟩ := geometric_dual Native.Input.boolean bad
  obtain ⟨T,hT,ht⟩ := small_generators G
  obtain ⟨g,hg⟩ := conditional f T (Nat.add_le_add_right hT 3)
  obtain ⟨a⟩ := propagate g T ht hg h
  exact hn.false a

end PersistentTrace.Moments
