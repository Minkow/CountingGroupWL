module
public import Proof.CountScalarExtension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! Frobenius conjugacy and geometric multiplicity. All arguments apply
to any extension of a finite field, including its algebraic closure.
No diagonalizability or perfection of the extension is required. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module Polynomial
open scoped Classical

variable {K L V : Type} [Field K] [Field L] [AddCommGroup V] [Module L V]
    {d j : ℕ}

theorem eigenspaces_meet_bot (T : Module.End L V) {a b : L} (h : a ≠ b) :
    T.eigenspace a ⊓ T.eigenspace b = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  by_contra hn
  apply h
  exact smul_left_injective L (show x ≠ 0 from hn)
    ((Module.End.mem_eigenspace_iff.mp hx.1).symm.trans (Module.End.mem_eigenspace_iff.mp hx.2))

theorem geom_rank (T : Mat K d) (a : K) :
    (T - a • (1 : Mat K d)).rank + finrank K (Module.End.eigenspace T.mulVecLin a) = d := by
  have h : (T - a • (1 : Mat K d)).mulVecLin = T.mulVecLin - a • 1 := by
    change Matrix.toLin' (T - a • (1 : Mat K d)) = _
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  rw [Matrix.rank, h, Module.End.eigenspace_def, LinearMap.finrank_range_add_finrank_ker,
    finrank_pi, Fintype.card_fin]

theorem geom_map (φ : K →+* L) (T : Mat K d) (a : K) :
    finrank L (Module.End.eigenspace (T.map φ).mulVecLin (φ a)) =
      finrank K (Module.End.eigenspace T.mulVecLin a) := by
  have h := geom_rank (T.map φ) (φ a)
  rw [rank_shift] at h
  exact Nat.add_left_cancel (h.trans (geom_rank T a).symm)

variable [Fintype K] [Algebra K L]

/-- Exactly the ground-field elements are fixed by the q-th power. -/
theorem fixed (K : Type) [Field K] [Fintype K] [Algebra K L] (x : L) :
    FiniteField.frobeniusAlgHom K L x = x ↔ x ∈ Set.range (algebraMap K L) := by
  let f := FiniteField.frobeniusAlgHom K L
  let P : L[X] := X ^ Fintype.card K - X
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hP : P ≠ 0 := X_pow_sub_X_ne_zero hq
  have he (y : L) : y ∈ P.roots.toFinset ↔ f y = y := by
    rw [Multiset.mem_toFinset, mem_roots hP, Polynomial.IsRoot.def]
    simp only [P, f, eval_sub, eval_pow, eval_X, sub_eq_zero, FiniteField.frobeniusAlgHom_apply]
  have hsub : Finset.univ.image (algebraMap K L) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact (he _).mpr (f.commutes a)
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image (algebraMap K L)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
    exact P.roots.toFinset_card_le.trans (P.card_roots'.trans_eq (natDegree_X_pow_sub_X hq))
  change f x = x ↔ _
  rw [← he, ← Finset.eq_of_subset_of_card_le hsub hcard]
  simp

theorem frobenius_geom (T : Mat K d) (x : L) :
    finrank L (Module.End.eigenspace (T.map (algebraMap K L)).mulVecLin
      (FiniteField.frobeniusAlgHom K L x)) =
    finrank L (Module.End.eigenspace (T.map (algebraMap K L)).mulVecLin x) := by
  let f := FiniteField.frobeniusAlgHom K L
  have h := geom_map f.toRingHom (T.map (algebraMap K L)) x
  have hT : (T.map (algebraMap K L)).map f.toRingHom = T.map (algebraMap K L) := by
    ext i k
    exact f.commutes (T i k)
  rw [hT] at h
  exact h

/-- Each geometric multiplicity outside the base field is at most d/2.
The conjugate eigenspace has equal dimension and zero intersection. -/
theorem outside (T : Mat K d) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    2 * finrank L (Module.End.eigenspace (T.map (algebraMap K L)).mulVecLin x) ≤ d := by
  let A : Module.End L (Fin d → L) := (T.map (algebraMap K L)).mulVecLin
  let y := FiniteField.frobeniusAlgHom K L x
  have hn : y ≠ x := fun he => hx ((fixed K x).mp he)
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (A.eigenspace y) (A.eigenspace x)
  have he : finrank L (A.eigenspace y) = finrank L (A.eigenspace x) := frobenius_geom T x
  rw [eigenspaces_meet_bot A hn, finrank_bot, add_zero, he, ← two_mul] at hm
  have hb := (A.eigenspace y ⊔ A.eigenspace x).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hb
  exact hm.symm.trans_le hb

theorem geometric_bound (T : Mat K d) (hj : ∀ a : K, j ≤ (T - a • (1 : Mat K d)).rank)
    (x : L) :
    finrank L (Module.End.eigenspace (T.map (algebraMap K L)).mulVecLin x) ≤ max (d-j) (d/2) := by
  by_cases h : x ∈ Set.range (algebraMap K L)
  · obtain ⟨a,rfl⟩ := h
    rw [geom_map]
    have := geom_rank T a
    have := hj a
    omega
  · have := outside T h
    omega

end PersistentTrace.Counting.Jordan
