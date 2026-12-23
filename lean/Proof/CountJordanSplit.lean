module
public import Proof.CountJordanForm

@[expose] public section

/-! Additivity of the kernel and intertwiner dimensions under a split
Jordan summand. The target of an intertwiner need not be split at the
same time as its source. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K A B V W : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem kernel_map {S : Module.End K A} {T : Module.End K V} (e : A ≃ₗ[K] V)
    (he : e.toLinearMap ∈ intertwine S T) (a : K) (m : ℕ) :
    finrank K (LinearMap.ker ((T-a • 1)^m)) =
      finrank K (LinearMap.ker ((S-a • 1)^m)) := by
  let U := LinearMap.ker ((S-a • 1)^m)
  have h : U.map e.toLinearMap = LinearMap.ker ((T-a • 1)^m) := by
    ext x
    obtain ⟨u,rfl⟩ := e.surjective x
    change e.toLinearMap u ∈ _ ↔ e.toLinearMap u ∈ _
    rw [LinearMap.mem_ker, ← inter_power he, map_eq_zero_iff e.toLinearMap e.injective]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact e.injective hy' ▸ (LinearMap.mem_ker.mp hy)
    · intro h'
      exact ⟨u,h',rfl⟩
  rw [← h]
  exact (U.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm

theorem kernel_prod (R : Module.End K A) (S : Module.End K B) (a : K) (m : ℕ) :
    LinearMap.ker ((R.prodMap S-a • 1)^m) =
      (LinearMap.ker ((R-a • 1)^m)).prod (LinearMap.ker ((S-a • 1)^m)) := by
  have ha : LinearMap.fst K A B ∈ intertwine (R.prodMap S) R := fun _ => rfl
  have hb : LinearMap.snd K A B ∈ intertwine (R.prodMap S) S := fun _ => rfl
  ext x
  rw [LinearMap.mem_ker, Prod.ext_iff, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_ker]
  exact and_congr (by rw [← LinearMap.fst_apply (R := K), inter_power ha]; rfl)
    (by rw [← LinearMap.snd_apply (R := K), inter_power hb]; rfl)

theorem kernel_split [FiniteDimensional K A] [FiniteDimensional K B]
    {R : Module.End K A} {S : Module.End K B} {T : Module.End K V} (e : (A × B) ≃ₗ[K] V)
    (he : e.toLinearMap ∈ intertwine (R.prodMap S) T) (a : K) (m : ℕ) :
    finrank K (LinearMap.ker ((T-a • 1)^m)) =
      finrank K (LinearMap.ker ((R-a • 1)^m)) + finrank K (LinearMap.ker ((S-a • 1)^m)) := by
  rw [kernel_map e he, kernel_prod, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]

variable {R : Module.End K A} {S : Module.End K B} {T : Module.End K V}
    (U : Module.End K W) (e : (A × B) ≃ₗ[K] V)
    (he : e.toLinearMap ∈ intertwine (R.prodMap S) T)

def splitHom (he : e.toLinearMap ∈ intertwine (R.prodMap S) T) :
    intertwine T U →ₗ[K] (intertwine R U × intertwine S U) where
  toFun f :=
    (⟨f.val ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl K A B, by
      intro x
      have h := he (x,0)
      rw [LinearMap.prodMap_apply,map_zero] at h
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, h, f.property _]⟩,
     ⟨f.val ∘ₗ e.toLinearMap ∘ₗ LinearMap.inr K A B, by
      intro x
      have h := he (0,x)
      rw [LinearMap.prodMap_apply,map_zero] at h
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, h, f.property _]⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_injective (he : e.toLinearMap ∈ intertwine (R.prodMap S) T) :
    Function.Injective (splitHom U e he) := by
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
  have ha : f.val (e (a,0)) = g.val (e (a,0)) :=
    congrArg (fun z => z.1.val a) h
  have hb : f.val (e (0,b)) = g.val (e (0,b)) :=
    congrArg (fun z => z.2.val b) h
  rw [show (a,b) = (a,(0:B)) + (0,b) by simp, map_add, map_add, map_add, ha, hb]

theorem split_surjective (he : e.toLinearMap ∈ intertwine (R.prodMap S) T) :
    Function.Surjective (splitHom U e he) := by
  rintro ⟨f,g⟩
  let k := (f.val.coprod g.val) ∘ₗ e.symm.toLinearMap
  have hk : k ∈ intertwine T U := by
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    have hx : e ((R.prodMap S) x) = T (e x) := he _
    rw [← hx]
    simp only [k, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.coprod_apply, LinearMap.prodMap_apply, f.property _, g.property _, map_add]
  refine ⟨⟨k,hk⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · apply LinearMap.ext
    intro a
    change k (e (a,0)) = f.val a
    simp [k]
  · apply LinearMap.ext
    intro b
    change k (e (0,b)) = g.val b
    simp [k]

theorem hom_split [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K W]
    (he : e.toLinearMap ∈ intertwine (R.prodMap S) T) :
    finrank K (intertwine T U) = finrank K (intertwine R U) + finrank K (intertwine S U) := by
  have hi := LinearEquiv.ofBijective (splitHom U e he)
    ⟨split_injective U e he,split_surjective U e he⟩
  rw [hi.finrank_eq,finrank_prod]

end PersistentTrace.Counting.Jordan
