module
public import Proof.MomentTable
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
A Gram representation can be compressed to one square per monomial of
half the degree.  Project the column vectors of the coefficient array
onto an orthonormal basis for their span.  This argument also works for an
empty list of squares and is independent of the number of generators.
-/
noncomputable section
namespace PersistentTrace.Moments
open Fourier MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {σ : Type} {n D : ℕ} {Ax : MvPolynomial σ ℝ → Prop}

def col (F : Fin n → MvPolynomial σ ℝ) (a : σ →₀ ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (F i).coeff a)

theorem project_squares (F : Fin n → MvPolynomial σ ℝ)
    (hd : ∀ i, (F i).totalDegree ≤ D)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hs : ∀ a, col F a ∈ S) :
    ∃ R : Fin (Module.finrank ℝ S) → MvPolynomial σ ℝ,
      (∀ j, (R j).totalDegree ≤ D) ∧ ∑ j, R j * R j = ∑ i, F i * F i := by
  let b := stdOrthonormalBasis ℝ S
  let R := fun j => ∑ i, (b j).val i • F i
  have exp (j) (a : σ →₀ ℕ) :
      (R j).coeff a = inner ℝ (b j) (⟨col F a,hs a⟩ : S) := by
    change (R j).coeff a = inner ℝ (b j).val (col F a)
    simp only [R,coeff_sum,coeff_smul,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,Pi.star_apply,star_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have recover (i : Fin n) : ∑ j, (b j).val i • R j = F i := by
    ext a
    simp only [coeff_sum,coeff_smul,smul_eq_mul,exp]
    have h := congrArg (fun x : S => x.val i) (b.sum_repr' ⟨col F a,hs a⟩)
    simp only [Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      PiLp.smul_apply,smul_eq_mul] at h
    exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans h
  refine ⟨R,fun j => totalDegree_finsetSum_le
    (fun i _ => (totalDegree_smul_le _ _).trans (hd i)),?_⟩
  calc
    ∑ j, R j * R j = ∑ j, ∑ i, (b j).val i • R j * F i := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rhs; unfold R
      simp only [Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
    _ = ∑ i, F i * F i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => by rw [← Finset.sum_mul,recover])

variable [Fintype σ]

theorem compress_squares (F : Fin n → MvPolynomial σ ℝ)
    (hd : ∀ i, (F i).totalDegree ≤ D) :
    ∃ (m : ℕ) (R : Fin m → MvPolynomial σ ℝ), m ≤ (monomials σ D).card ∧
      (∀ j, (R j).totalDegree ≤ D) ∧ ∑ j, R j * R j = ∑ i, F i * F i := by
  let T := monomials σ D
  let v := fun a : T => col F a.val
  let S := Submodule.span ℝ (Set.range v)
  have hdim : Module.finrank ℝ S ≤ T.card :=
    (finrank_range_le_card (R := ℝ) v).trans_eq (Fintype.card_coe T)
  have hmem (a) : col F a ∈ S := by
    by_cases ha : a ∈ T
    · exact Submodule.subset_span (Set.mem_range_self (f := v) ⟨a,ha⟩)
    have hz : col F a = 0 := by
      ext i
      change (F i).coeff a = 0
      exact by_contra fun h => ha (charged_of_degree (hd i) (mem_support_iff.mpr h))
    rw [hz]
    exact S.zero_mem
  obtain ⟨R,hR,eq⟩ := project_squares F hd S hmem
  exact ⟨_,R,hdim,hR,eq⟩

/-- Keep every axiom and multiplier. Only the list of square bases changes. -/
theorem compact (c : SOS Ax) (hc : c.DegreeLE (2*D)) :
    ∃ d : SOS Ax, d.DegreeLE (2*D) ∧ d.Charges (monomials σ (2*D)) ∧
      d.n ≤ (monomials σ D).card ∧ d.m = c.m := by
  obtain ⟨n,R,hn,hR,hq⟩ := compress_squares (D := D) c.base
    (fun i => by have := hc.1 i; omega)
  let d : SOS Ax := ⟨n,c.m,R,c.mult,c.used,c.ax,by rw [hq]; exact c.identity⟩
  have hd : d.DegreeLE (2*D) := ⟨fun i => Nat.mul_le_mul_left 2 (hR i),hc.2⟩
  exact ⟨d,hd,SOS.monomial_bound hd,hn,rfl⟩

theorem compact_table {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (h : Fintype.card G = Fintype.card H) (hno : IsEmpty (G ≃* H)) :
    let D := Nat.clog 2 (Fintype.card G) + 3
    ∃ c : SOS (Native.Tables G H ℝ), c.DegreeLE (2*D) ∧
      c.Charges (monomials (G × H) (2*D)) ∧ c.n ≤ (monomials (G × H) D).card := by
  obtain ⟨c,hc,_⟩ := real_upper h hno
  obtain ⟨d,hd,hs,hn,_⟩ := compact c hc
  exact ⟨d,hd,hs,hn⟩

end PersistentTrace.Moments
