module
public import Proof.FourierIdeal
public import Proof.FourierRoots

@[expose] public section

/-!
Positivity on the half ball. Each nonempty coset contributes one squared
absolute value. The representative is chosen inside that same ball, so that
all phase differences used below lie in the certified radius.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Submodule
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable {g : Geometry p V} {r a : ℕ} {t : Local g r}
variable {f : V → ℂ}
local notation "ω" => complexPhase p

lemma star_wave (g : Geometry p V) (x : V) : star (wave g ω x) = wave g ω (-x) := by
  ext u
  simp [wave, phase_conj]

lemma theta_neg {x : V} (hx : x ∈ t.L) (h : g.cost x ≤ 2*r) :
    t.θ (-x) = -t.θ x := by
  have e := t.add (t.L.neg_mem hx) hx (by simpa [g.neg] using h) h
    (by rw [neg_add_cancel, g.zero]; exact Nat.zero_le _)
  rw [neg_add_cancel, t.zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

variable [Fintype V]

/-- Multiplication by the conjugate of a character shifts a moment. -/
lemma moment_shift (t : Local g r) (x : V) (hf : f ∈ band g ω a) :
    moment g ω t t.L 0 (wave g ω (-x) * f) = moment g ω t t.L x f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z, _, rfl⟩ := h
    rw [← wave_add, moment_wave, moment_wave, sub_zero, add_comm, ← sub_eq_add_neg]
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add, map_add, map_add, i, j]
  | smul _ _ _ i => rw [mul_smul_comm, map_smul, map_smul, i]

lemma moment_change (ha : 2*a ≤ r) (hf : f ∈ band g ω a)
    {x y : V} (hx : g.cost x ≤ a) (hy : g.cost y ≤ a) (hxy : x-y ∈ t.L) :
    moment g ω t t.L x f = conj ((complexPhase p).χ (t.θ (x-y))) * moment g ω t t.L y f := by
  have hrel := relation_mem ω (t := t) (x := -x) (y := -y)
    (a := a) (by simpa [g.neg] using hx) (by simpa [g.neg] using hy)
    (by rw [neg_sub_neg]; simpa only [neg_sub] using t.L.neg_mem hxy)
  have hproduct := mul_relations hf hrel
  have hz := moment_zero (show a+a ≤ r by omega) (y := 0) (by rw [g.zero]; exact Nat.zero_le _)
    hproduct
  rw [mul_comm f, sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
    moment_shift t _ hf, moment_shift t _ hf, sub_eq_zero] at hz
  have hxmy := g.sub x y
  rw [phase_conj, ← theta_neg hxy (by omega), neg_sub]
  simpa only [neg_sub_neg] using hz

lemma moment_square (t : Local g r) (hf : f ∈ band g ω a) :
    moment g ω t t.L 0 (star f * f) =
      ∑ x ∈ ball g a, conj (coeff g ω x f) * moment g ω t t.L x f := by
  have hstar : star f = ∑ x ∈ ball g a, conj (coeff g ω x f) • wave g ω (-x) := by
    conv_lhs => rw [← expansion_band hf, star_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [star_smul, star_wave]; rfl
  rw [hstar, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, moment_shift t x hf]

lemma moment_block (ha : 2*a ≤ r) (hf : f ∈ band g ω a) {y : V} (hy : g.cost y ≤ a) :
    (∑ x ∈ ball g a with t.L.mkQ x = t.L.mkQ y,
       conj (coeff g ω x f) * moment g ω t t.L x f) =
      conj (moment g ω t t.L y f) * moment g ω t t.L y f := by
  conv_rhs => lhs; rw [moment_fiber t.L y hf, map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨gx, e⟩ := Finset.mem_filter.mp hx
  rw [moment_change ha hf ((mem_ball _).mp gx) hy ((Submodule.Quotient.eq _).mp e),
    map_mul, mul_assoc]

theorem positive (t : Local g r) (ha : 2*a ≤ r) (hf : f ∈ band g ω a) :
    0 ≤ (moment g ω t t.L 0 (star f * f)).re := by
  have hπ : ∀ x ∈ ball g a, t.L.mkQ x ∈ (ball g a).image t.L.mkQ :=
    fun _ h => Finset.mem_image_of_mem t.L.mkQ h
  rw [moment_square t hf, ← Finset.sum_fiberwise_of_maps_to hπ, Complex.re_sum]
  apply Finset.sum_nonneg
  intro C hC
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hC
  rw [moment_block ha hf ((mem_ball _).mp hy), Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

end PersistentTrace.Fourier
