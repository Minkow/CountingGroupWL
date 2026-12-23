module
public import Proof.FourierCalculus
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An algebraic implementation of the PC-to-SOS degree simulation for the
generator upper bound. It works by deriving a certificate for −P² at each
ordinary PC line P. This gives a direct alternative to the separation and
conditioning argument and retains explicit bases and multipliers.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial
universe u
variable {σ : Type} {F : Type u} [Field F] {D : ℕ}
variable {Ax : MvPolynomial σ F → Prop} {P Q : MvPolynomial σ F}

/-- Membership in the finite-degree SOS cone plus the axiom space,
witnessed by actual finite families of polynomials. -/
def InCone (Ax : MvPolynomial σ F → Prop) (D : ℕ) (P : MvPolynomial σ F) : Prop :=
  ∃ (n m : ℕ) (base : Fin n → MvPolynomial σ F) (mult used : Fin m → MvPolynomial σ F),
    (∀ i, (base i).totalDegree ≤ D) ∧
    (∀ j, Ax (used j) ∧ (mult j).totalDegree + (used j).totalDegree ≤ 2*D) ∧
    P = (∑ i, base i * base i) + ∑ j, mult j * used j

namespace InCone

lemma square (hp : P.totalDegree ≤ D) : InCone Ax D (P*P) :=
  ⟨1, 0, fun _ => P, Fin.elim0, Fin.elim0, fun _ => hp, fun j => Fin.elim0 j, by simp⟩

lemma multiple (hQ : Ax Q) (hd : P.totalDegree + Q.totalDegree ≤ 2*D) :
    InCone Ax D (P*Q) :=
  ⟨0, 1, Fin.elim0, fun _ => P, fun _ => Q, fun i => Fin.elim0 i,
    fun _ => ⟨hQ, hd⟩, by simp⟩

lemma add (hP : InCone Ax D P) (hQ : InCone Ax D Q) : InCone Ax D (P+Q) := by
  obtain ⟨n, m, f, h, U, hf, hU, ep⟩ := hP
  obtain ⟨n', m', g, k, V, hg, hV, eq⟩ := hQ
  refine ⟨n+n', m+m', Fin.append f g, Fin.append h k, Fin.append U V, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hf i
    | right i => rw [Fin.append_right]; exact hg i
  · intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]; exact hU j
    | right j => rw [Fin.append_right, Fin.append_right]; exact hV j
  · rw [ep, eq, Fin.sum_univ_add (a := n) (b := n'), Fin.sum_univ_add (a := m) (b := m')]
    simp only [Fin.append_left, Fin.append_right]
    ring

lemma scalar (z : F) (P : MvPolynomial σ F) : (C z * P).totalDegree ≤ P.totalDegree :=
  (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add])

lemma scale_square (hP : InCone Ax D P) (a : F) :
    InCone Ax D (C a * (C a * P)) := by
  obtain ⟨n, m, f, h, U, hf, hU, ep⟩ := hP
  refine ⟨n, m, fun i => C a * f i, fun j => C a * (C a * h j), U,
    fun i => (scalar _ _).trans (hf i), ?_, ?_⟩
  · intro j
    exact ⟨(hU j).1, (Nat.add_le_add_right ((scalar _ _).trans (scalar _ _)) _).trans (hU j).2⟩
  · rw [ep, mul_add, mul_add]
    simp only [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring

lemma certificate (h : InCone Ax D (-1)) : ∃ c : SOS Ax, c.DegreeLE (2*D) := by
  obtain ⟨n, m, f, h, U, hf, hU, ep⟩ := h
  exact ⟨⟨n, m, f, h, U, fun j => (hU j).1, ep⟩,
    fun i => Nat.mul_le_mul_left 2 (hf i), fun j => (hU j).2⟩

/-- For a linear combination, two copies of each old identity and the
difference square cancel the cross term. -/
lemma combine (hP : InCone Ax D (-(P*P))) (hQ : InCone Ax D (-(Q*Q)))
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) (a b : F) :
    InCone Ax D (-((C a * P + C b * Q) * (C a * P + C b * Q))) := by
  have hs : (C a * P + -(C b * Q)).totalDegree ≤ D :=
    (totalDegree_add _ _).trans (max_le ((scalar _ _).trans hp)
      ((totalDegree_neg _).le.trans ((scalar _ _).trans hq)))
  have z := (hP.scale_square a).add (hQ.scale_square b)
  have done := (z.add z).add (InCone.square hs)
  convert done using 1
  ring

/-- Booleanity supplies the single-variable multiplication step. The
degree is determined by the output XP, before multilinearization. -/
lemma times (hP : InCone Ax D (-(P*P))) (i : σ) (hx : Ax (X i * X i - X i))
    (hxp : (X i * P).totalDegree ≤ D) : InCone Ax D (-(X i * P * (X i * P))) := by
  by_cases hp : P = 0
  · simpa [hp] using hP
  have hs : P.totalDegree + 1 ≤ D := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp, totalDegree_X, Nat.add_comm] at hxp
    exact hxp
  have hsq : (P + -(X i * P)).totalDegree ≤ D :=
    (totalDegree_add _ _).trans (max_le (by omega) ((totalDegree_neg _).le.trans hxp))
  have he : ((X i * X i - X i : MvPolynomial σ F)).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  have hmul : (-((P*P)+(P*P))).totalDegree +
      (X i * X i - X i : MvPolynomial σ F).totalDegree ≤ 2*D := by
    have hpp := totalDegree_mul P P
    have hab := totalDegree_add (P*P) (P*P)
    rw [totalDegree_neg]
    omega
  have done := (hP.add (InCone.square hsq)).add (InCone.multiple hx hmul)
  convert done using 1
  ring

end InCone

theorem PC.syntactic_degree (h : PC Ax (Degree D) P) : P.totalDegree ≤ D := by
  cases h with
  | ax _ ok | lin _ _ _ _ _ ok | replace _ _ ok | mul _ _ _ ok => exact ok

theorem PC.negative_square (bool : ∀ i, Ax (X i * X i - X i))
    (h : PC Ax (Degree D) P) : InCone Ax D (-(P*P)) := by
  induction h with
  | @ax P hP hd =>
    rw [← neg_mul]
    exact InCone.multiple hP (by rw [totalDegree_neg]; unfold Degree at hd; omega)
  | lin a b hi hj he _ i j =>
    rw [← he]
    exact i.combine j (PC.syntactic_degree hi) (PC.syntactic_degree hj) a b
  | replace _ he _ i => rw [← he]; exact i
  | mul _ hQ he ho i =>
    obtain ⟨x, rfl⟩ := hQ
    rw [← he] at ho ⊢
    exact i.times x (bool x) ho

/-- Ordinary PC of degree D gives an explicit equality SOS certificate
of degree at most 2D over the same field. -/
theorem PC.toSOS (bool : ∀ i, Ax (X i * X i - X i)) (h : PC Ax (Degree D) 1) :
    ∃ c : SOS Ax, c.DegreeLE (2*D) := by
  apply InCone.certificate
  simpa using h.negative_square bool

end PersistentTrace.Fourier
