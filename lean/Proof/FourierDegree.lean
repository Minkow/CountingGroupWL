module
public import Proof.FourierTrace
public import Proof.FourierBad
public import Proof.FourierInvariant
public import Proof.LocalMarking

@[expose] public section

/-!
Degree lower bounds from the actual point observations and marked
multiplication lemma. The cost of a variable is bounded before any
multiplication, and a single extra multiplication fits in the larger radius.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial Encoding
open scoped Classical

universe u v
variable {p : ℕ} [Fact p.Prime]
variable {n t V W : Type} [Fintype n] [DecidableEq n] [Fintype t]
variable [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
variable {A : t → Matrix n n (ZMod p)} {i : n} {B r D : ℕ}
variable {b d : Form (ZMod p) V W} (L : LocalData A i B b d)
variable {bad : Finset (b.Point × d.Point) → Prop}
variable {F : Type u} [Field F] {E : Type v} [Field E]
local notation "G" => matrixGeometry p n t

lemma point_band (φ : F →+* E) (w : Phase p E) (j : b.Point × d.Point) :
    evaluate φ L.act (X j) ∈ band G w B := by
  apply matrix_band w (LinearMap.ker (L.O j.1.x))
  · intro ξ hξ
    apply visible_cost (L.bound j.1.x)
    exact mem_orth.mpr fun x hx => (pair_comm x ξ).trans (hξ x hx)
  · intro U Z hZ
    have e : L.act (U+Z) j.1 = L.act U j.1 := by
      apply Form.Point.ext
      · exact L.fixed _ _ _ (by rw [map_add, LinearMap.mem_ker.mp hZ, add_zero])
      · rfl
    rw [evaluate_X, evaluate_X, e]

variable [Fintype b.Point] [Fintype d.Point]

/-- For a forbidden assignment, the equations used here depend on its
source tuple. All solutions to those equations lead to a marked subgroup
isomorphism. -/
lemma point_axiom (h : Data (delta A) cost) (hr : 48 * (2*r) < Fintype.card n)
    (hd : 33 < Fintype.card n) (hbad : BadOnSubgroup bad)
    (φ : F →+* E) (w : Phase p E) (hD : D*B ≤ r)
    {P : MvPolynomial (b.Point × d.Point) F} (hP : PermAxiom bad P) (ho : Degree D P) :
    evaluate φ L.act P ∈ relations G w (traceLocal h i hr) (D*B) := by
  refine evaluate_axiom φ L.act bad (Degree D) _ ?_ hP ho
  intro m hm hdeg
  have hmb : m.support.card ≤ D := by
    rw [Degree, totalDegree_monomial m one_ne_zero] at hdeg
    exact (support_size m).trans hdeg
  let S := m.support.image Prod.fst
  have hS : S.card ≤ D := Finset.card_image_le.trans hmb
  have hs : 48 * (S.card * B) < Fintype.card n := by
    have := (Nat.mul_le_mul_right B hS).trans hD
    omega
  obtain ⟨U, hu⟩ := exists_compatible L.readPoint h i (fun a => L.bound a.x) hs
  have hl : evaluate φ L.act (monomial m 1) ∈ band G w (D*B) := by
    rw [evaluate_mono_prod]
    exact band_mono (Nat.mul_le_mul_right B hmb)
      (evaluate_prod_band (point_band L φ w) m.support)
  apply matrix_vanishing h i hr hD hl (observed L.readPoint A S) (observed_le _ _) U
    (fun x hx _ => hu x hx)
  intro Z hZ
  have hc := compatible_coset L.readPoint hu (mem_orth.mpr hZ)
  obtain ⟨H, hH, hmultip⟩ := L.good_multiplication hd hc
  rw [evaluate_mono]
  exact ite_eq_right fun hπ => hbad _ hm _ hπ H
    (fun j hj => hH j.1 (Finset.mem_image_of_mem Prod.fst hj)) hmultip

include L

/-- Ordinary PC, including arbitrary Boolean reduction before a line is
charged, cannot derive one at this degree. -/
theorem pc_degree (h : Data (delta A) cost) (hd : 33 < Fintype.card n)
    (hbad : BadOnSubgroup bad) (hc : ringChar F ≠ p)
    (hr : 48 * (2 * ((D+1)*B)) < Fintype.card n) :
    ¬ BooleanPC (F := F) (PermAxiom bad) (Degree D) 1 := by
  let φ := algebraMap F (AlgebraicClosure F)
  let w := extensionPhase hc
  have hD : D * B ≤ (D+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  apply no_calculus (φ := φ) (π := L.act) (w := w) (t := traceLocal h i hr)
    (b := B) (a := D*B) (by rw [Nat.add_mul, one_mul, add_comm])
  · exact fun _ ha ho => point_axiom L h hr hd hbad φ w hD ha ho
  · exact fun P ho => band_mono (Nat.mul_le_mul_right B ho)
      (degree_band (point_band L φ w) P)
  · rintro _ ⟨j, rfl⟩
    exact point_band L φ w j

/-- The same radius suffices for equality SOS. The base and multiplier
degrees are tracked separately, before summing the certificate. -/
theorem sos_degree (h : Data (delta A) cost) (hd : 33 < Fintype.card n)
    (hbad : BadOnSubgroup bad) (hr : 48 * (2 * ((D+1)*B)) < Fintype.card n)
    (c : SOS (F := ℝ) (PermAxiom bad)) : ¬ c.DegreeLE D := by
  intro hc
  let φ := Complex.ofRealHom
  let w := complexPhase p
  have hD : D * B ≤ (D+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  apply no_sos (π := L.act) (t := traceLocal h i hr) (a := (D/2)*B) c
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2*(D/2) ≤ D by omega)).trans hD
  · intro j
    have hb := hc.1 j
    have hj : (c.base j).totalDegree ≤ D/2 := by omega
    exact band_mono (Nat.mul_le_mul_right B hj) (degree_band (point_band L φ w) _)
  · intro j
    have hj := hc.2 j
    have haj := (Nat.mul_le_mul_right B ((Nat.le_add_left _ _).trans hj)).trans hD
    have he := point_axiom L h hr hd hbad φ w haj (c.ax j) le_rfl
    rw [map_mul]
    apply relations_mono _ (mul_relations (degree_band (point_band L φ w) _) he)
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right B hj).trans hD

omit L in
lemma degree_arithmetic (B d : ℕ) (hb : 0 < B) (hd : 128*B ≤ d) :
    48 * (2 * ((d / (128*B) - 1 + 1) * B)) < d := by
  have hq : 1 ≤ d / (128*B) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  rw [Nat.sub_add_cancel hq]
  have h := Nat.div_mul_le_self d (128*B)
  rw [Nat.mul_comm (d / _), Nat.mul_assoc, Nat.mul_comm B] at h
  omega

/-- The stated cutoff, with an explicit sufficient lower bound on d. -/
theorem degree_lower_bound (h : Data (delta A) cost) (hbad : BadOnSubgroup bad)
    (hb : 0 < B) (hd : 128*B ≤ Fintype.card n) (hc : ringChar F ≠ p) :
    let D := Fintype.card n / (128*B) - 1
    (¬ BooleanPC (F := F) (PermAxiom bad) (Degree D) 1) ∧
    (∀ c : SOS (F := ℝ) (PermAxiom bad), ¬ c.DegreeLE D) := by
  have hdim : 33 < Fintype.card n := by omega
  have hr := degree_arithmetic B _ hb hd
  exact ⟨pc_degree L h hdim hbad hc hr, sos_degree L h hdim hbad hr⟩

end PersistentTrace.Fourier
