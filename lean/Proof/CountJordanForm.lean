module
public import Proof.CountJordanChain

@[expose] public section

/-! Construction of a Jordan decomposition over an algebraically closed
field. A finite list of blocks is witnessed recursively by actual linear
equivalences intertwining the operator with the direct sum. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem split_maps [FiniteDimensional K V] (T : Module.End K V) {a : K} (ha : T.HasEigenvalue a) :
    ∃ (n : ℕ) (f : V →ₗ[K] Block K n) (g : Block K n →ₗ[K] V),
      f ∈ intertwine T (block a n) ∧ g ∈ intertwine (block a n) T ∧
      Function.Bijective (f ∘ₗ g) := by
  let Y := T - a • 1
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have h : ∃ u, u ≠ 0 ∧ Y u = 0 := ⟨v,hv.2,by
    unfold Y
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,hv.apply_eq_smul,sub_self]⟩
  obtain ⟨n,x,r,hx,hr,hr'⟩ := longest Y h
  let f := projection Y r n
  let g := orbit Y n x
  have hf : f ∈ intertwine T (block a n) := by
    intro u
    have he : T u = Y u + a • u := by
      unfold Y
      rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_add_cancel]
    rw [he,map_add,map_smul,block,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self]
    exact congrArg (· + a • f u) (projection_shift Y r hr' u)
  have hg : g ∈ intertwine (block a n) T := orbit_intertwines T a hx
  have hc : f ∘ₗ g ∈ intertwine (shift K n) (shift K n) := by
    intro u
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    change f (orbit Y n x (shift K n u)) = _
    rw [orbit_shift _ hx]
    exact projection_shift Y r hr' _
  have h₀ : (f ∘ₗ g) (unitVec K 0) ≠ 0 := by
    intro hz
    have h₀ := congrFun hz 0
    rw [LinearMap.comp_apply] at h₀
    unfold f g at h₀
    rw [orbit_unit,projection_apply,Fin.val_zero,Nat.sub_zero,pow_zero,one_apply_eq_self,
      Pi.zero_apply] at h₀
    exact hr h₀
  have hi := chain_injective _ hc h₀
  exact ⟨n,f,g,hf,hg,hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem split_equiv (f : V →ₗ[K] W) (g : W →ₗ[K] V) (h : Function.Bijective (f ∘ₗ g)) :
    Function.Bijective (g.coprod (LinearMap.ker f).subtype) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ hv
    change g u + v.val = 0 at hv
    have hu : u = 0 := by
      apply h.1
      have he := congrArg f hv
      rw [map_add, LinearMap.mem_ker.mp v.property,add_zero] at he
      rw [LinearMap.comp_apply,he,map_zero,map_zero]
    subst u
    rw [map_zero,zero_add] at hv
    exact Prod.ext rfl (Subtype.ext hv)
  · intro x
    obtain ⟨u,hu⟩ := h.2 (f x)
    have hm : x - g u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub, ← LinearMap.comp_apply,hu,sub_self]
    exact ⟨(u,⟨x-g u,hm⟩),add_sub_cancel _ _⟩

/-- One invariant summand and its invariant complement. -/
theorem split_block [FiniteDimensional K V] (T : Module.End K V) {a : K} (ha : T.HasEigenvalue a) :
    ∃ (n : ℕ) (W : Submodule K V) (S : Module.End K W) (e : (Block K n × W) ≃ₗ[K] V),
      e.toLinearMap ∈ intertwine ((block a n).prodMap S) T := by
  obtain ⟨n,f,g,hf,hg,h⟩ := split_maps T ha
  let W := LinearMap.ker f
  have hw (x : V) (hx : x ∈ W) : T x ∈ W := by
    rw [show W = LinearMap.ker f by rfl,LinearMap.mem_ker,hf _,LinearMap.mem_ker.mp hx,map_zero]
  let S := T.restrict hw
  let e : (Block K n × W) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (g.coprod W.subtype) (split_equiv f g h)
  refine ⟨n,W,S,e,?_⟩
  intro x
  change g (block a n x.1) + T x.2.val = T (g x.1 + x.2.val)
  rw [hg _,map_add]

/-- A list entry (a,n) represents a block of size n+1 at eigenvalue a. -/
inductive Form (K : Type) [Field K] :
    {V : Type} → [AddCommGroup V] → [Module K V] → Module.End K V → List (K × ℕ) → Prop
  | empty {V : Type} [AddCommGroup V] [Module K V] (T : Module.End K V)
      (h : Subsingleton V) : Form K T []
  | extend {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {a : K} {n : ℕ}
      (W : Submodule K V) (S : Module.End K W) (e : (Block K n × W) ≃ₗ[K] V)
      (he : e.toLinearMap ∈ intertwine ((block a n).prodMap S) T)
      {l : List (K × ℕ)} (h : Form K S l) : Form K T ((a,n)::l)

theorem form_exists [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) :
    ∃ l, Form K T l := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨[], .empty T h⟩
  | inr h =>
    obtain ⟨a,ha⟩ := T.exists_eigenvalue
    obtain ⟨n,W,S,e,he⟩ := split_block T ha
    obtain ⟨l,hl⟩ := form_exists S
    exact ⟨_, .extend W S e he hl⟩
termination_by finrank K V
decreasing_by
  have he := e.finrank_eq
  simp only [finrank_prod,Block,finrank_pi,Fintype.card_fin] at he
  omega

end PersistentTrace.Counting.Jordan
