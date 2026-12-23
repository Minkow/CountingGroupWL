module
public import Proof.CountCentralizer

@[expose] public section

/-! Finite-field counts for rank and commutator fibres. All probability
bounds are expressed by integer inequalities between cardinalities. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Submodule Module Matrix

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
                        [AddCommGroup W] [Module K W]
variable {d r : ℕ}

abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K
abbrev Factors (K : Type) (d r : ℕ) :=
  Matrix (Fin d) (Fin r) K × Matrix (Fin r) (Fin d) K

def comm (T : Mat K d) : Mat K d →ₗ[K] Mat K d :=
  LinearMap.mulLeft K T - LinearMap.mulRight K T

@[simp] theorem comm_apply (T X : Mat K d) : comm T X = T * X - X * T := rfl

/-- The bound in matrix coordinates. -/
theorem centralizer_matrix (T : Mat K d) (j : ℕ)
    (hj : ∀ a : K, j ≤ (T - a • (1 : Mat K d)).rank) :
    2 * finrank K (LinearMap.ker (comm T)) + d * j ≤ 2 * (d * d) := by
  let C := LinearMap.ker (comm T)
  let e : Mat K d ≃ₗ[K] ((Fin d → K) →ₗ[K] (Fin d → K)) := Matrix.toLin'
  have he := (C.equivMapOfInjective e.toLinearMap e.injective).finrank_eq
  have hdist : ∀ a : K, j ≤ finrank K (LinearMap.range (e T - a • LinearMap.id)) := by
    intro a
    have h : (T - a • (1 : Mat K d)).mulVecLin = e T - a • LinearMap.id := by
      change e (T - a • (1 : Mat K d)) = _
      rw [map_sub, map_smul]
      exact congrArg (fun u => e T - a • u) Matrix.toLin'_one
    rw [← h]
    exact hj a
  have hc : ∀ B ∈ C.map e.toLinearMap, ∀ x, B (e T x) = e T (B x) := by
    rintro _ ⟨X, hX, rfl⟩ x
    have h : T * X = X * T := sub_eq_zero.mp (LinearMap.mem_ker.mp hX)
    exact LinearMap.congr_fun (by rw [← Matrix.toLin'_mul, ← h, Matrix.toLin'_mul] :
      Matrix.toLin' X ∘ₗ Matrix.toLin' T = Matrix.toLin' T ∘ₗ Matrix.toLin' X) x
  have b := centralizer_bound (e T) j hdist _ hc
  rw [← he, finrank_pi, Fintype.card_fin] at b
  exact b

/-- Even for rank strictly less than r we can use exactly r intermediate coordinates. -/
theorem factors_of_rank_le (X : Mat K d) (hx : X.rank ≤ r) :
    ∃ P : Factors K d r, P.1 * P.2 = X := by
  let f := Matrix.toLin' X
  have hr : finrank K (LinearMap.range f) ≤ finrank K (Fin r → K) := by
    rw [finrank_pi, Fintype.card_fin]
    exact hx
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hr
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  use (LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ p),
    LinearMap.toMatrix' (i ∘ₗ f.rangeRestrict))
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    LinearMap.comp_assoc, ← LinearMap.comp_assoc f.rangeRestrict i p, hp, LinearMap.id_comp]
  rfl

/-- Cardinality from a basis, also for kernel subtypes. -/
theorem space_card (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype K] [Fintype V] : Fintype.card V = Fintype.card K ^ finrank K V := by
  simpa only [Fintype.card_fin] using Module.card_fintype (Module.finBasis K V)

theorem matrix_card (K : Type) [Field K] [Fintype K] (d r : ℕ) :
    Fintype.card (Matrix (Fin d) (Fin r) K) = Fintype.card K ^ (d * r) := by
  rw [space_card K, finrank_matrix, finrank_self, Nat.mul_one, Fintype.card_fin,
      Fintype.card_fin]

theorem factors_card (K : Type) [Field K] [Fintype K] (d r : ℕ) :
    Fintype.card (Factors K d r) = Fintype.card K ^ (2 * (d * r)) := by
  rw [Fintype.card_prod, matrix_card, matrix_card, ← pow_add, Nat.mul_comm r d, two_mul]

theorem code_bound {X Y : Type} [Fintype Y] (s : Finset X) (f : Y → X)
    (h : ∀ x ∈ s, ∃ y, f y = x) : s.card ≤ Fintype.card Y := by
  classical
  have hs : s ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- For every output with a description, each input is described by the same
output code together with one arbitrary kernel element. -/
theorem fibre_code {ι : Type} (f : V →ₗ[K] W) (g : ι → W) :
    ∃ decode : ι × LinearMap.ker f → V, ∀ x, (∃ i, g i = f x) → ∃ y, decode y = x := by
  classical
  let s := Function.invFun f
  refine ⟨fun y => s (g y.1) + y.2.val, ?_⟩
  rintro x ⟨i, hi⟩
  have hf : f (s (g i)) = g i := Function.invFun_eq ⟨x, hi.symm⟩
  have hk : x - s (g i) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hf, hi, sub_self]
  exact ⟨(i, ⟨x - s (g i), hk⟩), add_sub_cancel _ _⟩

end PersistentTrace.Counting
