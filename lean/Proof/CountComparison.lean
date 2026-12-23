module
public import Proof.CountMatrices

@[expose] public section

/-! The eight-matrix rank comparison. The union bound below uses a uniform
integer budget for each distance j. At j = 1 the rank cutoff is exactly zero,
which provides room for the bound also over the two-element field. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Module
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {d j : ℕ}

abbrev Sample (K : Type) (d : ℕ) := Fin 8 → Mat K d

def band (K : Type) [Field K] [Fintype K] (d j : ℕ) : Finset (Mat K d) :=
  Finset.univ.filter fun T => (∃ a : K, (T - a • (1 : Mat K d)).rank ≤ j) ∧
    ∀ a : K, j ≤ (T - a • (1 : Mat K d)).rank

def failed (T : Mat K d) (j : ℕ) : Finset (Sample K d) :=
  Finset.univ.filter fun A => ∀ i, (comm T (A i)).rank ≤ j / 16

def failedAt (K : Type) [Field K] [Fintype K] (d j : ℕ) : Finset (Sample K d) :=
  (band K d j).biUnion fun T => failed T j

theorem sample_card (K : Type) [Field K] [Fintype K] (d : ℕ) :
    Fintype.card (Sample K d) = Fintype.card K ^ (8 * (d * d)) := by
  rw [Fintype.card_fun, Fintype.card_fin, matrix_card, ← pow_mul, Nat.mul_comm]

/-- Choose a scalar and a rank-j factorization of the difference. -/
theorem band_card (K : Type) [Field K] [Fintype K] (d j : ℕ) :
    (band K d j).card ≤ Fintype.card K ^ (1 + 2 * (d * j)) := by
  let decode : K × Factors K d j → Mat K d :=
    fun x => x.2.1 * x.2.2 + x.1 • (1 : Mat K d)
  have h : ∀ T ∈ band K d j, ∃ x, decode x = T := by
    intro T hT
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hT).2.1
    obtain ⟨P, hP⟩ := factors_of_rank_le _ ha
    use (a, P)
    change P.1 * P.2 + a • 1 = T
    rw [hP, sub_add_cancel]
  refine (code_bound _ decode h).trans_eq ?_
  rw [Fintype.card_prod, factors_card, pow_add, pow_one]

/-- The exponent for coding one output and choosing one point in each fibre,
repeated independently for all eight positions. -/
def budget (T : Mat K d) (j : ℕ) :=
  8 * (2 * (d * (j / 16)) + finrank K (LinearMap.ker (comm T)))

theorem failed_card (T : Mat K d) (j : ℕ) :
    (failed T j).card ≤ Fintype.card K ^ budget T j := by
  obtain ⟨decode, hdecode⟩ := fibre_code (comm T)
    (fun P : Factors K d (j / 16) => P.1 * P.2)
  let encode := fun z : Fin 8 → Factors K d (j / 16) × LinearMap.ker (comm T) =>
    fun i => decode (z i)
  have h : ∀ A ∈ failed T j, ∃ x, encode x = A := by
    intro A hA
    have hz := fun i => hdecode (A i) (factors_of_rank_le _ ((Finset.mem_filter.mp hA).2 i))
    choose z hZ using hz
    exact ⟨z, funext hZ⟩
  refine (code_bound _ encode h).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, factors_card,
      space_card K (LinearMap.ker _), ← pow_add, ← pow_mul, Nat.mul_comm]
  rfl

private lemma exponent (T : Mat K d) (hj : 1 ≤ j) (hT : T ∈ band K d j) :
    budget T j + 3 * (d * j) ≤ 8 * (d * d) ∧
    1 + 2 * (d * j) + budget T j + d ≤ 8 * (d * d) := by
  have h := centralizer_matrix T j ((Finset.mem_filter.mp hT).2.2)
  have hd : 1 ≤ d := by
    have hu := (Finset.mem_filter.mp hT).2.2 0
    have hb := (T - (0 : K) • (1 : Mat K d)).rank_le_card_width
    rw [Fintype.card_fin] at hb
    exact hj.trans (hu.trans hb)
  have hm := Nat.mul_le_mul_left d (Nat.mul_div_le j 16)
  rw [← Nat.mul_assoc d 16, Nat.mul_comm d 16, Nat.mul_assoc] at hm
  unfold budget
  refine ⟨by omega, ?_⟩
  by_cases hj1 : j = 1
  · subst j
    simp only [Nat.mul_one, show 1 / 16 = 0 from rfl, Nat.mul_zero] at h ⊢
    omega
  have h2 := Nat.mul_le_mul_left d (show 2 ≤ j by omega)
  rw [Nat.mul_two] at h2
  omega

/-- At distance j the probability for any fixed T of failure in all slots
is at most q^(-3dj), where q is the field size. -/
theorem failure_bound (T : Mat K d) (hj : 1 ≤ j) (hT : T ∈ band K d j) :
    (failed T j).card * Fintype.card K ^ (3 * (d * j)) ≤ Fintype.card (Sample K d) := by
  refine (Nat.mul_le_mul_right _ (failed_card T j)).trans ?_
  rw [← pow_add, sample_card]
  exact Nat.pow_le_pow_right Fintype.card_pos (exponent T hj hT).1

/-- A uniform budget at every positive distance. -/
private theorem band_bound (K : Type) [Field K] [Fintype K] (d j : ℕ) (hj : 1 ≤ j) :
    (failedAt K d j).card * Fintype.card K ^ d ≤ Fintype.card (Sample K d) := by
  let b := 8 * (d * d) - (1 + 2 * (d * j) + d)
  by_cases h : (band K d j).Nonempty
  · have he : 1 + 2 * (d * j) + b + d ≤ 8 * (d * d) := by
      obtain ⟨T, hT⟩ := h
      have := (exponent T hj hT).2
      unfold b
      omega
    have hbound : ∀ T ∈ band K d j, (failed T j).card ≤ Fintype.card K ^ b := by
      intro T hT
      have := (exponent T hj hT).2
      exact (failed_card T j).trans (Nat.pow_le_pow_right Fintype.card_pos (by unfold b; omega))
    have h1 := Finset.card_biUnion_le_card_mul (band K d j) (fun T => failed T j) _ hbound
    have h2 := h1.trans (Nat.mul_le_mul_right _ (band_card K d j))
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [← pow_add, ← pow_add, sample_card]
    exact Nat.pow_le_pow_right Fintype.card_pos he
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [failedAt, h]

/-- The union of d simultaneous failure events is small whenever each
has probability at most q^(-d). -/
private theorem avoid_union {X : Type} [Fintype X] [Nonempty X] {q : ℕ} (hq : 2 ≤ q)
    (E : Fin d → Finset X) (hE : ∀ i, (E i).card * q ^ d ≤ Fintype.card X) :
    ∃ x, ∀ i, x ∉ E i := by
  by_contra! h
  have hu : (Finset.univ : Finset X) ⊆ Finset.univ.biUnion E := by
    intro x _
    obtain ⟨i, hi⟩ := h x
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have h1 := (Finset.card_le_card hu).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at h1
  have h2 := Nat.mul_le_mul_right (q ^ d) h1
  rw [Finset.sum_mul] at h2
  have h3 := h2.trans (Finset.sum_le_sum fun i _ => hE i)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at h3
  have hlt : d < q ^ d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq d)
  rw [Nat.mul_comm] at h3
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos)) h3

/-- Eight matrices suffice in every finite field. The conclusion already
provides the scalar used to define the local lift. -/
theorem comparison (K : Type) [Field K] [Fintype K] (d : ℕ) (_hd : 2 ≤ d) :
    ∃ A : Fin 8 → Matrix (Fin d) (Fin d) K,
      ∀ T : Matrix (Fin d) (Fin d) K, ∃ a : K,
        (T - a • (1 : Matrix (Fin d) (Fin d) K)).rank ≤
          16 * Finset.univ.sup (fun i => (T * A i - A i * T).rank) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨A, hA⟩ := avoid_union hq (fun i : Fin d => failedAt K d (i.val + 1))
    (fun i => band_bound K d (i.val + 1) (by omega))
  refine ⟨A, fun T => ?_⟩
  let dist := fun a : K => (T - a • (1 : Mat K d)).rank
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ dist Finset.univ_nonempty
  use a
  by_contra! h
  let j := dist a
  have h0 : 0 < j := Nat.zero_lt_of_lt h
  have hj : j ≤ d := by
    simpa using (T - a • (1 : Mat K d)).rank_le_card_width
  have hT : T ∈ band K d j := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨a, le_rfl⟩, fun b => ha b (Finset.mem_univ _)⟩
  have hf : A ∈ failed T j := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 16), Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Finset.le_sup
      (f := fun i => (T * A i - A i * T).rank) (Finset.mem_univ i))).trans h.le
  let i : Fin d := ⟨j-1, by omega⟩
  apply hA i
  rw [show i.val + 1 = j by change j - 1 + 1 = j; omega]
  exact Finset.mem_biUnion.mpr ⟨T, hT, hf⟩

end PersistentTrace.Counting
