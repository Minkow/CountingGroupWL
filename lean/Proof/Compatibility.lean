module
public import Proof.Observation

@[expose] public section

/-! The extension and simultaneous bijection in the orbit lemma. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Submodule Matrix
variable {K n t α Y : Type} [Field K] [Fintype n] [Fintype t]
variable [AddCommGroup Y] [Module K Y]
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K
variable {A : t → Matrix n n K}
variable (O : α → (t → Matrix n n K) →ₗ[K] Y)

def observed (A : t → M) (S : Finset α) : Submodule K (t → M) :=
  seen O S ⊓ LinearMap.range (delta A)

theorem observed_mono {S R : Finset α} (hs : S ⊆ R) : observed O A S ≤ observed O A R :=
  inf_le_inf (seen_mono O hs) le_rfl
  
theorem observed_le (S : Finset α) : observed O A S ≤ LinearMap.range (delta A) := inf_le_right

variable [DecidableEq n] {B : ℕ}

def Compatible (h : Data (delta A) cost) (i : n) (S : Finset α) (U : P) : Prop :=
  ∀ ξ ∈ observed O A S, pair ξ U = theta h i ξ

theorem compatible_mono {h : Data (delta A) cost} {i : n} {S R : Finset α} {U : P}
    (hu : Compatible O h i R U) (hs : S ⊆ R) : Compatible O h i S U :=
  fun ξ hξ => hu ξ (observed_mono O hs hξ)

theorem exists_compatible (h : Data (delta A) cost) (i : n)
    (b : ∀ x, Bounded B (O x)) {S : Finset α} (hs : 48 * (S.card * B) < Fintype.card n) :
    ∃ U, Compatible O h i S U :=
  realize_local h i hs _ (observed_le O S) (fun ξ hξ => seen_cost O b S ξ hξ.1)

theorem compatible_coset {h : Data (delta A) cost} {i : n} {S : Finset α} {U : P}
    (hu : Compatible O h i S U) {V : P} (hv : V ∈ orth (observed O A S)) :
    Compatible O h i S (U + V) := by
  intro ξ hξ
  rw [pair_add_right, mem_orth.mp hv ξ hξ, add_zero, hu ξ hξ]

/-- Extend the discrepancy through the quotient by the old observation space.
Thus the correction kills *all* old readings, including those outside im Δ. -/
theorem extend_observations (h : Data (delta A) cost) (i : n)
    (b : ∀ x, Bounded B (O x)) {S R : Finset α} {U : P}
    (hu : Compatible O h i S U) (hr : 48 * (R.card * B) < Fintype.card n) :
    ∃ U' : P, Compatible O h i R U' ∧ ∀ x ∈ S, O x U' = O x U := by
  let H := observed O A R
  let D := seen O S
  let q := D.mkQ.comp H.subtype
  let F := localFunctional h i hr H (observed_le O R)
    (fun ξ hξ => seen_cost O b R ξ hξ.1) - (pairing U).comp H.subtype
  have f_apply (x : H) : F x = theta h i x.val - pair x.val U := by
    change _ - pair U x.val = _
    rw [pair_comm]
    rfl
  have hker : LinearMap.ker q ≤ LinearMap.ker F := by
    intro x hx
    have hD : x.val ∈ D := (Quotient.mk_eq_zero D).mp hx
    rw [LinearMap.mem_ker, f_apply, sub_eq_zero]
    exact (hu _ ⟨hD, x.property.2⟩).symm
  obtain ⟨g, hg⟩ := (factor_iff q F).mpr hker
  obtain ⟨V, hV⟩ := pair_rep (g.comp D.mkQ)
  have hn : V ∈ orth D := by
    apply mem_orth.mpr
    intro x hx
    rw [hV, LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero D).mpr hx, map_zero]
  refine ⟨U + V, ?_, ?_⟩
  · intro x hx
    have e : pair x V = F ⟨x, hx⟩ :=
      (hV x).trans (LinearMap.congr_fun hg ⟨x, hx⟩)
    rw [pair_add_right, e, f_apply]
    exact add_sub_cancel _ _
  · intro x hx
    rw [map_add, (undetected O).mp hn x hx, add_zero]

variable [DecidableEq α]

omit [DecidableEq n] in
theorem observed_insert_eq {x y : α} {S : Finset α} (he : O x = O y) :
    observed O A (insert x S) = observed O A (insert y S) := by
  simp only [observed, seen, Finset.sup_insert, he]

/-- Choose by observation value. This is at least as coarse as choosing
by orbit, and avoids having to construct a transversal. -/
theorem simultaneous (h : Data (delta A) cost) (i : n)
    (b : ∀ x, Bounded B (O x)) (T : (t → M) → Equiv.Perm α)
    (hinv : ∀ U x, O (T U x) = O x)
    (hfix : ∀ U V x, O x U = O x V → T U x = T V x)
    {S : Finset α} {U : P} (hu : Compatible O h i S U)
    (hsize : 48 * ((S.card + 1) * B) < Fintype.card n) :
    ∃ f : Equiv.Perm α, (∀ x ∈ S, f x = T U x) ∧
      ∀ x, ∃ V, Compatible O h i (insert x S) V ∧ T V x = f x ∧
        ∀ y ∈ S, T V y = T U y := by
  classical
  have chooseF (w : (t → M) →ₗ[K] Y) :
      ∃ V : P, (∀ x, O x = w → Compatible O h i (insert x S) V) ∧
        ∀ y ∈ S, T V y = T U y := by
    by_cases he : ∃ x, O x = w
    · obtain ⟨x, rfl⟩ := he
      have hr : 48 * ((insert x S).card * B) < Fintype.card n :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Finset.card_insert_le _ _))) hsize
      obtain ⟨V, hv, keep⟩ := extend_observations O h i b hu hr
      refine ⟨V, ?_, fun y hy => hfix _ _ y (keep y hy)⟩
      intro z hz ξ hξ
      rw [observed_insert_eq O hz] at hξ
      exact hv ξ hξ
    · exact ⟨U, fun x hx => (he ⟨x, hx⟩).elim, fun _ _ => rfl⟩
  choose V fit keep using chooseF
  have inverse (U : P) (x : α) : O ((T U).symm x) = O x := by
    simpa using (hinv U ((T U).symm x)).symm
  let f : Equiv.Perm α :=
    { toFun := fun x => T (V (O x)) x
      invFun := fun x => (T (V (O x))).symm x
      left_inv := fun x => by simp only [hinv, Equiv.symm_apply_apply]
      right_inv := fun x => by simp only [inverse, Equiv.apply_symm_apply] }
  exact ⟨f, fun x hx => keep (O x) x hx, fun x => ⟨V (O x), fit (O x) x rfl, rfl, keep (O x)⟩⟩

end PersistentTrace
