module
public import Proof.FourierSimulation

@[expose] public section

/-!
Counting distinct monomials from ordinary degree. A monomial of degree at
most D can be encoded by a word of length D, with empty letters for
padding. This uniform finite set works across all lines, independently of
the number of arithmetic steps.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial
open scoped Classical
variable {σ : Type} {D : ℕ} {F : Type*} [Field F]
variable {Ax OK OK' : MvPolynomial σ F → Prop} {P : MvPolynomial σ F}

/-- The exponent vector encoded by a word, with none representing 1. -/
def exponentOf (w : Fin D → Option σ) : σ →₀ ℕ :=
  ∑ i, (w i).elim 0 (fun x => Finsupp.single x 1)

lemma exponent_word (m : σ →₀ ℕ) (hm : m.degree ≤ D) :
    ∃ w : Fin D → Option σ, exponentOf w = m := by
  induction D generalizing m with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨fun _ => none, by simp [exponentOf, he]⟩
  | succ D ih =>
    by_cases he : m = 0
    · exact ⟨fun _ => none, by simp [exponentOf, he]⟩
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr he
    have hl : Finsupp.single x 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    let n := m - Finsupp.single x 1
    have en : Finsupp.single x 1 + n = m :=
      (add_comm _ _).trans (tsub_add_cancel_of_le hl)
    have hn : n.degree ≤ D := by
      rw [← en, map_add, Finsupp.degree_single] at hm
      omega
    obtain ⟨w, hw⟩ := ih n hn
    refine ⟨Fin.cons (some x) w, ?_⟩
    unfold exponentOf
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Option.elim_some]
    exact (congrArg (Finsupp.single x 1 + ·) hw).trans en

lemma PC.map_resources (h : PC Ax OK P) (ho : ∀ Q, OK Q → OK' Q) : PC Ax OK' P := by
  induction h with
  | ax ha ok => exact .ax ha (ho _ ok)
  | lin a b _ _ he ok i j => exact .lin a b i j he (ho _ ok)
  | replace _ he ok i => exact .replace i he (ho _ ok)
  | mul _ hq he ok i => exact .mul i hq he (ho _ ok)

variable [Fintype σ]

def monomials (σ : Type) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.univ.image (exponentOf (σ := σ) (D := D))

lemma monomials_card (σ : Type) [Fintype σ] (D : ℕ) :
    (monomials σ D).card ≤ (Fintype.card σ + 1)^D := by
  unfold monomials
  exact Finset.card_image_le.trans_eq (by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin])

lemma charged_of_degree (hd : P.totalDegree ≤ D) : Charged (monomials σ D) P := by
  intro m hm
  have h : m.degree ≤ D := (le_totalDegree hm).trans hd
  obtain ⟨w, hw⟩ := exponent_word m h
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩

lemma PC.monomial_bound (h : PC Ax (Degree D) P) :
    PC Ax (fun Q => Degree D Q ∧ Charged (monomials σ D) Q) P :=
  h.map_resources (fun _ hQ => ⟨hQ, charged_of_degree hQ⟩)

lemma SOS.monomial_bound {c : SOS Ax} (h : c.DegreeLE D) : c.Charges (monomials σ D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact charged_of_degree (by have := h.1 i; omega)
  · intro j
    exact charged_of_degree ((Nat.le_add_right _ _).trans (h.2 j))
  · intro j
    exact charged_of_degree ((Nat.le_add_left _ _).trans (h.2 j))

end PersistentTrace.Fourier
