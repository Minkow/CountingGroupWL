module
public import Proof.PortSymmetry
public import Mathlib.Algebra.Group.Commutator

@[expose] public section

/-! Word tests on arbitrary tables. At an unexcluded node one may query
an intermediate product and then discard other choices. Computation of
an arbitrary fixed power retains only one previous power at a time. -/

noncomputable section
namespace PersistentTrace.Tests.Live
set_option autoImplicit false
open Fourier
open scoped Classical commutatorElement
variable {A B : Type} [Group A] [Group B] {D : ℕ} {s : Finset (A × B)}
    {a c u : A} {b d v : B}

theorem one_iff (hs : Live TableBad D s) (ha : (a,b) ∈ s) : a = 1 ↔ b = 1 := by
  have hh : a*a = a ↔ b*b = b := hs.table ha ha ha
  simpa using hh

theorem keep_one (hs : Live TableBad D s) (hd : s.card + 1 ≤ D) :
    Live TableBad D (insert (1,1) s) := by
  obtain ⟨v, hv⟩ := hs.extend_row hd 1
  have he : v = 1 := (hv.one_iff (Finset.mem_insert_self _ _)).mp rfl
  subst v
  exact hv

theorem keep_mul (hs : Live TableBad D s) (hd : s.card + 1 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) :
    Live TableBad D (insert (a*c,b*d) s) := by
  obtain ⟨v, hv⟩ := hs.extend_row hd (a*c)
  have he : b*d = v := (hv.table (Finset.mem_insert_of_mem ha)
    (Finset.mem_insert_of_mem hc) (Finset.mem_insert_self _ _)).mp rfl
  subst v
  exact hv

theorem keep_div (hs : Live TableBad D s) (hd : s.card + 1 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) :
    Live TableBad D (insert (a*c⁻¹,b*d⁻¹) s) := by
  obtain ⟨v, hv⟩ := hs.extend_row hd (a*c⁻¹)
  have he : v*d = b := (hv.table (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc)
    (Finset.mem_insert_of_mem ha)).mp (inv_mul_cancel_right _ _)
  have hv' : v = b*d⁻¹ := (eq_mul_inv_iff_mul_eq.mpr he)
  subst v
  exact hv

theorem keep_pow (hs : Live TableBad D s) (hd : s.card + 2 ≤ D)
    (ha : (a,b) ∈ s) (n : ℕ) : Live TableBad D (insert (a^n,b^n) s) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hs.keep_one (by omega)
  | succ n ih =>
    have he := ih.keep_mul ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans hd)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
    rw [pow_succ, pow_succ]
    exact he.restrict (Finset.insert_subset_insert _ (Finset.subset_insert _ _))

theorem power (hs : Live TableBad D s) (hd : 3 ≤ D)
    (ha : (a,b) ∈ s) (hu : (u,v) ∈ s) (n : ℕ) : a^n = u ↔ b^n = v := by
  induction n generalizing s u v with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨fun h => ((hs.one_iff hu).mp h.symm).symm,
      fun h => ((hs.one_iff hu).mpr h.symm).symm⟩
  | succ n ih =>
    have h := hs.restrict (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hu))
    obtain ⟨w, hw⟩ := h.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans hd) (a^n)
    have h₀ : (a,b) ∈ insert (a^n,w) ({(a,b),(u,v)} : Finset _) := by simp
    have h₁ : (u,v) ∈ insert (a^n,w) ({(a,b),(u,v)} : Finset _) := by simp
    have e : b^n = w := (ih hw h₀ (Finset.mem_insert_self _ _)).mp rfl
    rw [pow_succ, pow_succ, e]
    exact hw.table (Finset.mem_insert_self _ _) h₀ h₁

theorem power_one (hs : Live TableBad D s) (hd : 3 ≤ D)
    (ha : (a,b) ∈ s) (n : ℕ) : a^n = 1 ↔ b^n = 1 := by
  have he := (hs.restrict (Finset.singleton_subset_iff.mpr ha)).keep_pow
    (by rw [Finset.card_singleton]; exact hd) (Finset.mem_singleton_self _) n
  exact he.one_iff (Finset.mem_insert_self _ _)

theorem commute (hs : Live TableBad D s) (hd : 3 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) : a*c = c*a ↔ b*d = d*b := by
  have h := hs.restrict (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hc))
  have ht := h.keep_mul ((Nat.succ_le_succ Finset.card_le_two).trans hd)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hh : c*a = a*c ↔ d*b = b*d := ht.table (x := (c,d)) (y := (a,b))
    (by simp) (by simp) (Finset.mem_insert_self _ _)
  exact ⟨fun he => (hh.mp he.symm).symm, fun he => (hh.mpr he.symm).symm⟩

theorem keep_commutator (hs : Live TableBad D s) (hd : s.card + 3 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) :
    Live TableBad D (insert (⁅a,c⁆,⁅b,d⁆) s) := by
  have h₁ := hs.keep_mul (by omega) ha hc
  have h₂ := h₁.keep_mul ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans (by omega))
    (Finset.mem_insert_of_mem hc) (Finset.mem_insert_of_mem ha)
  have h₃ := h₂.keep_div ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_insert_le _ _)))).trans hd)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
  simp only [mul_inv_rev, commutatorElement_def, mul_assoc] at h₃ ⊢
  exact h₃.restrict (Finset.insert_subset_insert _ ((Finset.subset_insert _ _).trans
    (Finset.subset_insert _ _)))

theorem comm_value (hs : Live TableBad D s) (hd : 5 ≤ D) (ha : (a,b) ∈ s)
    (hc : (c,d) ∈ s) (hu : (⁅a,c⁆,v) ∈ s) : ⁅b,d⁆ = v := by
  have h := hs.restrict (Finset.insert_subset ha (Finset.insert_subset hc
    (Finset.singleton_subset_iff.mpr hu)))
  have hm := h.keep_mul ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_le_two))).trans (by omega))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hm' := hm.keep_mul (a := c) (c := a) (b := d) (d := b)
    ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))))).trans hd)
    (by simp) (by simp)
  have he : v * (d*b) = b*d := (hm'.table (x := (⁅a,c⁆,v)) (y := (c*a,d*b)) (z := (a*c,b*d))
    (by simp) (by simp) (by simp)).mp (by simp [commutatorElement_def, mul_assoc])
  simpa only [commutatorElement_def, mul_inv_rev, mul_assoc] using
    (eq_mul_inv_iff_mul_eq.mpr he).symm

theorem comm_power (hs : Live TableBad D s) (hd : 5 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) (hu : (u,v) ∈ s) (n : ℕ) :
    ⁅a,c⁆ = u ^ n ↔ ⁅b,d⁆ = v ^ n := by
  have h := hs.restrict (Finset.insert_subset ha (Finset.insert_subset hc
    (Finset.singleton_subset_iff.mpr hu)))
  obtain ⟨w,hw⟩ := h.extend_row ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_le_two))).trans (by omega)) ⁅a,c⁆
  have he := hw.comm_value (a := a) (c := c) (b := b) (d := d) hd
    (by simp) (by simp) (Finset.mem_insert_self _ _)
  have hp := hw.power (a := u) (b := v) (by omega) (by simp) (Finset.mem_insert_self _ _) n
  rw [he]
  exact ⟨fun h' => (hp.mp h'.symm).symm, fun h' => (hp.mpr h'.symm).symm⟩

theorem central (hs : Live TableBad D s) (hd : 3 ≤ D) (ha : (a,b) ∈ s) :
    a ∈ Subgroup.center A ↔ b ∈ Subgroup.center B := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  have h := hs.restrict (Finset.singleton_subset_iff.mpr ha)
  constructor
  · intro h₀ y
    obtain ⟨x,hx⟩ := h.extend_column (by rw [Finset.card_singleton]; omega) y
    exact (hx.commute hd (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).mp (h₀ x)
  · intro h₀ x
    obtain ⟨y,hy⟩ := h.extend_row (by rw [Finset.card_singleton]; omega) x
    exact (hy.commute hd (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).mpr (h₀ y)

end PersistentTrace.Tests.Live
