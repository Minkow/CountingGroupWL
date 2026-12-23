module
public import Proof.PortDiffEngine
public import Proof.FourierMonomials
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! A second proof of the target-space vanishing in the rank test.
Here the filtration is generated forward from the zero indicator,
and cancellation of the leading terms is proved in the polynomial
ring, before evaluation at a point of the finite vector space. -/

noncomputable section
namespace PersistentTrace.Differences.PolynomialTest
set_option autoImplicit false
open MvPolynomial Module
open scoped Classical

variable {K I V : Type} [Field K]

def translate (v : I → K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => X i + C (v i))

@[simp] theorem translate_C (v : I → K) (c : K) : translate v (C c) = C c := by
  rw [translate, aeval_C]
  rfl

@[simp] theorem translate_X (v : I → K) (i : I) : translate v (X i) = X i + C (v i) :=
  aeval_X _ _

theorem translate_eval (v x : I → K) (P : MvPolynomial I K) :
    eval x (translate v P) = eval (x+v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp => simp [hp]

def Lowers (v : I → K) (P : MvPolynomial I K) : Prop :=
  translate v P - P ≠ 0 → (translate v P - P).totalDegree < P.totalDegree

theorem lowers_monomial (v : I → K) (s : I →₀ ℕ) (a : K) :
    Lowers v (monomial s a) := by
  refine MvPolynomial.induction_on_monomial (motive := Lowers v) ?_ ?_ s a
  · intro a
    simp [Lowers]
  intro P i ih h
  have hp : P ≠ 0 := by
    intro he
    simp [he] at h
  have he : translate v (P * X i) - P * X i =
      (translate v P - P) * X i + (translate v P - P) * C (v i) + P * C (v i) := by
    rw [map_mul,translate_X]
    ring
  rw [he, totalDegree_mul_of_isDomain hp (X_ne_zero _), totalDegree_X]
  apply Nat.lt_succ_of_le
  apply (totalDegree_add _ _).trans
  refine max_le ?_ ((totalDegree_mul _ _).trans (by simp))
  by_cases h₀ : translate v P - P = 0
  · simp [h₀]
  have hd := ih h₀
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
  · rw [totalDegree_X]
    exact hd
  rw [totalDegree_C, add_zero]
  exact hd.le

theorem lower_degree (v : I → K) (P : MvPolynomial I K) : Lowers v P := by
  intro hd
  by_cases hz : P.totalDegree = 0
  · have he := totalDegree_eq_zero_iff_eq_C.mp hz
    rw [he,translate_C,sub_self] at hd
    contradiction
  suffices (translate v P - P).totalDegree ≤ P.totalDegree - 1 by omega
  have he : translate v P - P =
      ∑ s ∈ P.support, (translate v (monomial s (P.coeff s)) - monomial s (P.coeff s)) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← P.as_sum]
  rw [he]
  apply totalDegree_finsetSum_le
  intro s hs
  by_cases h : translate v (monomial s (P.coeff s)) - monomial s (P.coeff s) = 0
  · simp [h]
  have h₁ := lowers_monomial v s (P.coeff s) h
  have h₂ := (totalDegree_monomial_le s (P.coeff s)).trans (le_totalDegree hs)
  omega

variable {p : ℕ} [Fact p.Prime] [Fintype I]

def indicator : MvPolynomial I (ZMod p) := ∏ i : I, (1 - X i ^ (p-1))

theorem indicator_degree :
    (indicator (I := I) (p := p)).totalDegree ≤ (p-1) * Fintype.card I := by
  apply (totalDegree_finsetProd _ _).trans
  have h (i : I) (_ : i ∈ Finset.univ) :
      (1 - (X i : MvPolynomial I (ZMod p)) ^ (p-1)).totalDegree ≤ p-1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])
  simpa [Nat.mul_comm] using Finset.sum_le_sum h

theorem indicator_eval (x : I → ZMod p) :
    eval x indicator = deltaZero (ZMod p) (I → ZMod p) x := by
  simp only [indicator, map_prod, map_sub, map_one, map_pow, eval_X, deltaZero]
  split
  next h =>
    have hp := (Fact.out : p.Prime).one_lt
    subst x
    simp [zero_pow (show p-1 ≠ 0 by omega)]
  next h =>
    have he : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ZMod.pow_card_sub_one_eq_one hi, sub_self])

variable [AddCommGroup V] [Module K V]

def realize (β : Basis I K V) (P : MvPolynomial I K) (x : V) : K :=
  eval (β.equivFun x) P

theorem realize_step (β : Basis I K V) (P : MvPolynomial I K) (v : V) :
    diff v (realize β P) = realize β (translate (β.equivFun v) P - P) := by
  funext x
  rw [diff_apply,realize,realize,realize,map_add,map_sub,translate_eval]

theorem iterate_zero (β : Basis I K V) (P : MvPolynomial I K) (l : List V)
    (h : P.totalDegree < l.length) : iterate l (realize β P) = 0 := by
  induction l generalizing P with
  | nil => simp at h
  | cons v l ih =>
    rw [iterate_cons, realize_step]
    by_cases h₀ : translate (β.equivFun v) P - P = 0
    · have he : realize β (0 : MvPolynomial I K) = 0 := by funext x; simp [realize]
      rw [h₀, he, map_zero]
    exact ih _ ((lower_degree _ P h₀).trans_le (Nat.le_of_lt_succ h))

variable [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]

theorem target_vanish (l : List V) (h : (p-1) * finrank (ZMod p) V < l.length) :
    iterate l (deltaZero (ZMod p) V) = 0 := by
  let β := finBasis (ZMod p) V
  have he : realize β indicator = deltaZero (ZMod p) V := by
    funext x
    rw [realize, indicator_eval]
    simp [deltaZero]
  rw [← he]
  exact iterate_zero β _ _ ((indicator_degree.trans_eq (by rw [Fintype.card_fin])).trans_lt h)

/-- The subspaces generated forward by successive differences of the
zero indicator. Their dimensions never exceed the number of points. -/
def generated (K V : Type) [Field K] [AddCommGroup V] : ℕ → Submodule K (V → K)
  | 0 => Submodule.span K {deltaZero K V}
  | i+1 => Submodule.span K {g | ∃ (v : V) (f : V → K), f ∈ generated K V i ∧ diff v f = g}

theorem generated_dimension [Fintype V] (K : Type) [Field K] (i : ℕ) :
    finrank K (generated K V i) ≤ Fintype.card V :=
  (generated K V i).finrank_le.trans_eq (finrank_pi _)

theorem generated_step (K : Type) [Field K] (v : V) {i : ℕ} {f : V → K}
    (hf : f ∈ generated K V i) : diff v f ∈ generated K V (i+1) := by
  rw [generated]
  exact Submodule.subset_span ⟨v,f,hf,rfl⟩

theorem generated_le {L i : ℕ} (hL : (p-1) * finrank (ZMod p) V < L) (hi : i ≤ L) :
    generated (ZMod p) V i ≤ killed (ZMod p) V (L-i) := by
  induction i with
  | zero =>
    rw [generated,Nat.sub_zero]
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = deltaZero (ZMod p) V) l hl
    exact target_vanish _ (hL.trans_eq hl.symm)
  | succ i ih =>
    rw [generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,f,hf,rfl⟩
    apply killed_step _ v
    rw [show L-(i+1)+1 = L-i by omega]
    exact ih (by omega) hf

theorem generated_terminal {L : ℕ} (hL : (p-1) * finrank (ZMod p) V < L) :
    generated (ZMod p) V L = ⊥ := by
  have hl := generated_le hL (le_refl L)
  rw [Nat.sub_self] at hl
  exact eq_bot_iff.mpr fun _ hf => killed_zero (hl hf)

end PersistentTrace.Differences.PolynomialTest

namespace PersistentTrace.Differences.Inputs
open Module PolynomialTest
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime] {A B R S V W : Type} [Mul A] [Fintype A]
    [AddCommGroup R] [Module (ZMod p) R] [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [FiniteDimensional (ZMod p) V]
    [FiniteDimensional (ZMod p) W] {q : A → V} {q' : B → W}
    {E : Engine (ZMod p) A B R S} (T : Inputs E q q')

omit [FiniteDimensional (ZMod p) V] [Module (ZMod p) V] in
theorem generated_stage (s₀ : S) (l : List A) (i : ℕ)
    (h : (p-1)*finrank (ZMod p) W < i+l.length) :
    ∃ s : S, E.size s ≤ E.size s₀ + l.length * T.stageCost ∧
      ∀ f ∈ generated (ZMod p) W i, ∀ x,
        E.cost s (basisCost W) none (onRows (K := ZMod p) l (T.P f) x) := by
  have hi := generated_le h (Nat.le_add_right i _)
  rw [Nat.add_sub_cancel_left] at hi
  obtain ⟨s,hs,hr⟩ := T.descend s₀ l
  exact ⟨s,hs,fun f hf => hr f (hi hf)⟩

theorem collapse_by_degree (hq : ∀ a b, q (a*b) = q a + q b) (ho : Function.Surjective q)
    (h : finrank (ZMod p) W < finrank (ZMod p) V) (s₀ : S) (x₀ : A) :
    ∃ s : S, E.size s ≤ E.size s₀ + ((p-1)*finrank (ZMod p) V) * T.stageCost ∧
      E.cost s T.lastCost none T.ref := by
  obtain ⟨l,hl,he⟩ := source_lifts (p := p) q hq ho
  rw [← hl]
  apply T.collapse s₀ l x₀ he
  intro l' hl'
  apply target_vanish
  rw [hl',hl]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

end PersistentTrace.Differences.Inputs
