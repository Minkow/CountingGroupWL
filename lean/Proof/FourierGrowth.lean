module
public import Proof.FourierUpper
public import Proof.FourierSize

@[expose] public section

/-!
Finite inequalities expressing the logarithmic exponents without limits
or conventions about real powers. All logarithms here are rounded up and
use base two. Integer division in the lower exponent rounds down.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
universe u
variable {m n e k D p : ℕ}

/-- A fixed linear upper bound on log₂ m converts the corner lower
bound into a quasipolynomial lower bound in m. -/
lemma power_lower (hk : 0 < k) (hm : m ≤ 2^(k*e)) (hp : 2 ≤ p) :
    m^(Nat.clog 2 m / (k*k)) ≤ p^(8*(e*e)) := by
  have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm
  let q := Nat.clog 2 m / (k*k)
  have hq : k*q ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← Nat.mul_assoc]
    exact (Nat.mul_div_le _ _).trans hlog
  calc
    m^q ≤ (2^(k*e))^q := Nat.pow_le_pow_left hm _
    _ = 2^(e*(k*q)) := by rw [← pow_mul, Nat.mul_comm k e, Nat.mul_assoc]
    _ ≤ 2^(e*e) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e hq)
    _ ≤ p^(e*e) := Nat.pow_le_pow_left hp _
    _ ≤ p^(8*(e*e)) := Nat.pow_le_pow_right (by omega) (by omega)

lemma power_upper (hm : 2 ≤ m) (hd : D ≤ k * Nat.clog 2 m) :
    (m*m+1)^D ≤ m^((3*k)*Nat.clog 2 m) := by
  have hpos := Nat.mul_pos (show 0 < m by omega) (show 0 < m by omega)
  have hb : m*m+1 ≤ m^3 := by
    rw [pow_succ, pow_two]
    have hmul := Nat.mul_le_mul_left (m*m) hm
    omega
  exact (Nat.pow_le_pow_left hb D).trans (by
    rw [← pow_mul, Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 hd))

lemma graph_growth (hk : 0 < e) (hm : m ≤ 2^(k*e)) :
    m + 13*m^2 ≤ 2^((4+2*k)*e) := by
  have ht : m ≤ m^2 := Nat.le_self_pow (by decide) m
  calc
    m + 13*m^2 ≤ 16*m^2 := by omega
    _ ≤ 2^(4*e) * (2^(k*e))^2 := by
      apply Nat.mul_le_mul
      · exact (show 16 = (2:ℕ)^4 by decide).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.pow_le_pow_left hm _
    _ = 2^((4+2*k)*e) := by
      rw [← pow_mul, ← pow_add, Nat.add_mul, Nat.mul_comm (k*e) 2, Nat.mul_assoc 2]

variable {A B : Type} [Fintype A] [Fintype B] {bad : Finset (A × B) → Prop}
variable {F : Type u} [Field F]

/-- The ordinary proof is already an admissible sparse proof. All its
one-variable multipliers fit in the uniformly charged degree ball. -/
lemma PC.toSparse {σ : Type} [Fintype σ] {Ax : MvPolynomial σ F → Prop}
    {P : MvPolynomial σ F} (h : PC Ax (Degree D) P) (hd : 1 ≤ D) :
    Sparse Ax (monomials σ D) P := by
  induction h with
  | ax ha ho => exact .ax ha (charged_of_degree ho)
  | lin a b _ _ he ho i j =>
    exact .lin a b i j (fun _ => by rw [he]) (charged_of_degree ho)
  | replace _ he ho i =>
    exact .replace i (fun _ => by rw [he]) (charged_of_degree ho)
  | mul _ hQ he ho i =>
    obtain ⟨x, rfl⟩ := hQ
    exact .mul i (charged_of_degree ((MvPolynomial.totalDegree_X x).le.trans hd))
      (fun _ => by rw [he]) (charged_of_degree ho)

/-- Quasipolynomial upper bounds in terms of the actual input order. -/
structure LogUpper (F : Type u) [Field F] (bad : Finset (A × B) → Prop) (c : ℕ) : Prop where
  pc : ∃ S : Finset ((A × B) →₀ ℕ), S.card ≤ Fintype.card A^(c * Nat.clog 2 (Fintype.card A)) ∧
    PC (F := F) (PermAxiom bad) (Charged S) 1
  sparse : ∃ S : Finset ((A × B) →₀ ℕ), S.card ≤ Fintype.card A^(c * Nat.clog 2 (Fintype.card A)) ∧
    Sparse (F := F) (PermAxiom bad) S 1
  sos : ∃ (h : SOS (F := ℝ) (PermAxiom bad)) (S : Finset ((A × B) →₀ ℕ)),
    S.card ≤ Fintype.card A^(c * Nat.clog 2 (Fintype.card A)) ∧ h.Charges S

theorem Upper.logarithmic (h : Upper F bad D) (hc : Fintype.card A = Fintype.card B)
    (ha : 2 ≤ Fintype.card A) (hD : 1 ≤ D) (hd : 2*D ≤ k * Nat.clog 2 (Fintype.card A)) :
    LogUpper F bad (3*k) := by
  obtain ⟨S, hS, hP⟩ := h.pc
  obtain ⟨c, T, hT, _, hC⟩ := h.sos
  rw [← hc] at hS hT
  have hb := power_upper ha (show D ≤ k * Nat.clog 2 (Fintype.card A) by omega)
  have hm := monomials_card (A × B) D
  rw [Fintype.card_prod, ← hc] at hm
  exact ⟨⟨S, hS.trans hb, hP.map_resources fun _ h => h.2⟩,
    ⟨_, hm.trans hb, (hP.map_resources (OK' := Degree D) fun _ h => h.1).toSparse hD⟩,
    ⟨c, T, hT.trans (power_upper ha hd), hC⟩⟩

end PersistentTrace.Fourier
