module
public import Proof.MomentInterior
public import Proof.FourierPositive
public import Proof.FourierGrowth

@[expose] public section

/-!
Two precise statements used in the numerical bounds. The Fourier
quadratic form has zero imaginary part. The enumeration bounds hold on
literal table axioms, uniformly over all pairs of equal order.
-/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
namespace Fourier
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {g : Geometry p V} {r a : ℕ} {f : V → ℂ}

theorem positive_real (t : Local g r) (ha : 2*a ≤ r) (hf : f ∈ band g (complexPhase p) a) :
    ∃ b : ℝ, 0 ≤ b ∧ moment g (complexPhase p) t t.L 0 (star f * f) = (b : ℂ) := by
  refine ⟨_,positive t ha hf,?_⟩
  apply Complex.ext
  · rw [Complex.ofReal_re]
  have hπ : ∀ x ∈ ball g a, t.L.mkQ x ∈ (ball g a).image t.L.mkQ :=
    fun _ h => Finset.mem_image_of_mem t.L.mkQ h
  rw [Complex.ofReal_im,moment_square t hf,← Finset.sum_fiberwise_of_maps_to hπ,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro C hC
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hC
  rw [moment_block ha hf ((mem_ball _).mp hy), Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_im]

end Fourier

namespace Native
open Fourier
universe u

theorem enumeration {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (hc : Fintype.card G = Fintype.card H) (hn : IsEmpty (G ≃* H)) :
    let D := Nat.clog 2 (Fintype.card G)+3
    (∀ (F : Type u) [Field F],
      PC (Tables G H F) (fun P => Degree D P ∧ Charged (monomials (G × H) D) P) 1 ∧
      Sparse (Tables G H F) (monomials (G × H) D) 1) ∧
    ∃ c : SOS (Tables G H ℝ), c.DegreeLE (2*D) ∧
      c.Charges (monomials (G × H) (2*D)) ∧ c.n ≤ (monomials (G × H) D).card := by
  refine ⟨?_,Moments.gram_upper hc hn⟩
  intro F _
  have h : PC (Tables G H F) (Degree (Nat.clog 2 (Fintype.card G)+3)) 1 :=
    (tables_exact.pc (by omega)).mpr
    (pc_enumeration F hc (fun ⟨f⟩ => hn.false f))
  exact ⟨h.monomial_bound,h.toSparse (by omega)⟩

end Native
end PersistentTrace
