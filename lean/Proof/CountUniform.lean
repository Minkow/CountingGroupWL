module
public import Proof.CountSpec

@[expose] public section

/-! Exact fibre counts. Uniformity of individual coordinates suffices,
even under arbitrary dependence between them. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Module Matrix Submodule
open scoped Classical

section Fibres
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V]

def fibre (f : V →ₗ[K] W) (w : W) : Finset V := Finset.univ.filter fun x => f x = w

@[simp] theorem mem_fibre (f : V →ₗ[K] W) (w : W) (x : V) :
    x ∈ fibre f w ↔ f x = w := by simp [fibre]

variable [Fintype K] [FiniteDimensional K V]

/-- Exact shifted-kernel count for every output, in integers. -/
theorem fibre_card (f : V →ₗ[K] W) (hf : Function.Surjective f) (w : W) :
    (fibre f w).card * Fintype.card K ^ finrank K W = Fintype.card V := by
  obtain ⟨x, hx⟩ := hf w
  let E : {y : V // f y = w} ≃ LinearMap.ker f :=
    { toFun := fun y => ⟨y.val - x, by rw [LinearMap.mem_ker, map_sub, y.property, hx, sub_self]⟩
      invFun := fun y => ⟨y.val + x, by rw [map_add, LinearMap.mem_ker.mp y.property, zero_add, hx]⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right _ _) }
  have he := Fintype.card_congr E
  rw [Fintype.card_subtype, space_card K (LinearMap.ker f)] at he
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hr
  unfold fibre
  rw [he, ← pow_add, Nat.add_comm, hr, space_card K V]

/-- An event on which f is constant is at most one whole fibre. -/
theorem constant_event (f : V →ₗ[K] W) (hf : Function.Surjective f) (E : Finset V)
    (he : ∀ x ∈ E, ∀ y ∈ E, f x = f y) :
    E.card * Fintype.card K ^ finrank K W ≤ Fintype.card V := by
  by_cases h : E.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hs : E ⊆ fibre f (f y) := fun x hx => (mem_fibre _ _ _).mpr (he _ hx _ hy)
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans_eq (fibre_card f hf _)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

end Fibres

variable {K ι : Type} [Field K] {d : ℕ}

def component (H : Submodule K (ι → Mat K d)) (i : ι) : H →ₗ[K] Mat K d :=
  (LinearMap.proj i).comp H.subtype

def Marginal (H : Submodule K (ι → Mat K d)) : Prop :=
  ∀ i, Function.Surjective (component H i)

theorem marginal_card [Fintype K] [Fintype ι] (H : Submodule K (ι → Mat K d))
    (hH : Marginal H) (i : ι) (X : Mat K d) :
    (fibre (component H i) X).card * Fintype.card K ^ (d * d) = Fintype.card H := by
  simpa only [Mat, finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one]
    using fibre_card (component H i) (hH i) X

/-- Prescribing outputs on a subspace of directions. -/
def readMap (S : Submodule K (Vec K d)) : Mat K d →ₗ[K] (S →ₗ[K] Vec K d) :=
  (LinearMap.lcomp K (Vec K d) S.subtype).comp Matrix.toLin'.toLinearMap

theorem readMap_surjective (S : Submodule K (Vec K d)) : Function.Surjective (readMap S) := by
  intro f
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  obtain ⟨X, rfl⟩ := Matrix.toLin'.surjective g
  exact ⟨X, hg⟩

theorem readMap_eq_of_tests (P : Set (Vec K d × Vec K d)) (X Y : Mat K d)
    (hx : ∀ p ∈ P, X *ᵥ p.1 = p.2) (hy : ∀ p ∈ P, Y *ᵥ p.1 = p.2) :
    readMap (span K (Prod.fst '' P)) X = readMap (span K (Prod.fst '' P)) Y := by
  have h : span K (Prod.fst '' P) ≤ LinearMap.ker (Matrix.toLin' X - Matrix.toLin' Y) := by
    apply span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (hx _ hp).trans (hy _ hp).symm
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h v.property))

end PersistentTrace.Counting
