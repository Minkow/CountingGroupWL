module
public import Proof.GroupExtension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# The single-table dimension test

The recovered quotient is represented by its dual. Thus vectors are
additive scalar-valued functions on the input group, vanishing on a
fixed full-space direction. This describes the test with equations
indexed by the elements and ordered pairs of the input table.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Module
open scoped commutatorElement
variable {K I X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]

section Dimensions
variable (U : I → Submodule K X) (S : Submodule K X) (q t : I)

/-- All endomorphisms respecting the recovered subspaces and killing Q. -/
def large : Submodule K (Module.End K X) where
  carrier := {g | (∀ i, ∀ x ∈ U i, g x ∈ U i) ∧ (∀ x ∈ S, g x ∈ S) ∧
    (∀ x ∈ U q, g x = 0)}
  zero_mem' := ⟨fun i _ _ => (U i).zero_mem, fun _ _ => S.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun i x hx => (U i).add_mem (hf.1 i x hx) (hg.1 i x hx),
      fun x hx => S.add_mem (hf.2.1 x hx) (hg.2.1 x hx),
      fun x hx => by rw [LinearMap.add_apply, hf.2.2 _ hx, hg.2.2 _ hx, zero_add]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨fun i x hx => (U i).smul_mem a (hf.1 i x hx),
      fun x hx => S.smul_mem a (hf.2.1 x hx),
      fun x hx => by rw [LinearMap.smul_apply, hf.2.2 _ hx, smul_zero]⟩

/-- The additional constraint sends T into Q. -/
def small : Submodule K (Module.End K X) where
  carrier := {g | g ∈ large U S q ∧ ∀ x ∈ U t, g x ∈ U q}
  zero_mem' := ⟨(large U S q).zero_mem, fun _ _ => (U q).zero_mem⟩
  add_mem' := fun hf hg =>
    ⟨(large U S q).add_mem hf.1 hg.1, fun x hx => (U q).add_mem (hf.2 x hx) (hg.2 x hx)⟩
  smul_mem' := fun a _ hf =>
    ⟨(large U S q).smul_mem a hf.1, fun x hx => (U q).smul_mem a (hf.2 x hx)⟩

def gap : Prop := finrank K (small U S q t) < finrank K (large U S q)

theorem gap_iff [FiniteDimensional K X] :
    gap U S q t ↔ ∃ g : Module.End K X, g ∈ large U S q ∧ ∃ x ∈ U t, g x ∉ U q := by
  have hle : small U S q t ≤ large U S q := fun _ h => h.1
  constructor
  · intro h
    have hne : small U S q t ≠ large U S q := by
      intro e
      unfold gap at h
      rw [e] at h
      exact lt_irrefl _ h
    obtain ⟨g,hg,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
    refine ⟨g,hg,?_⟩
    by_contra! he
    exact hn ⟨hg,he⟩
  · rintro ⟨g,hg,x,hx,he⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge hle fun e => he ((e hg).2 x hx))

variable {U S} {U' : I → Submodule K Y} {S' : Submodule K Y}
    (e : X ≃ₗ[K] Y) (hu : ∀ i x, e x ∈ U' i ↔ x ∈ U i)
    (hs : ∀ x, e x ∈ S' ↔ x ∈ S)

include hu hs in
theorem carry_gap [FiniteDimensional K X] [FiniteDimensional K Y] :
    gap U S q t → gap U' S' q t := by
  rw [gap_iff, gap_iff]
  rintro ⟨g,⟨hg,hgS,hgQ⟩,x,hx,he⟩
  have h (w : X) : e.conj g (e w) = e (g w) := by simp
  refine ⟨e.conj g,⟨?_,?_,?_⟩, e x, (hu _ _).mpr hx, ?_⟩
  · intro i y hy
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [h, hu]; exact hg i _ ((hu _ _).mp hy)
  · intro y hy
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [h, hs]; exact hgS _ ((hs _).mp hy)
  · intro y hy
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [h, hgQ _ ((hu _ _).mp hy), map_zero]
  · rw [h, hu]; exact he

include hu hs in
theorem gap_equiv [FiniteDimensional K X] [FiniteDimensional K Y] :
    gap U S q t ↔ gap U' S' q t := by
  refine ⟨carry_gap q t e hu hs, carry_gap q t e.symm ?_ ?_⟩
  · intro i y
    rw [← hu, e.apply_symm_apply]
  · intro y
    rw [← hs, e.apply_symm_apply]
end Dimensions

section Table
variable (K : Type) [Field K] {G : Type} [Group G]

def coeff (D : G → Prop) : Submodule K (G → K) where
  carrier := {v | (∀ a b, v (a*b) = v a + v b) ∧ ∀ a, D a → v a = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    constructor
    · intro a b
      rw [Pi.add_apply, hv.1, hw.1, Pi.add_apply, Pi.add_apply]
      abel
    · intro a ha
      rw [Pi.add_apply, hv.2 _ ha, hw.2 _ ha, zero_add]
  smul_mem' := by
    intro r v hv
    constructor
    · intro a b
      rw [Pi.smul_apply, hv.1, smul_add, Pi.smul_apply, Pi.smul_apply]
    · intro a ha
      rw [Pi.smul_apply, hv.2 _ ha, smul_zero]

def restricted (D E : G → Prop) : Submodule K (coeff K D) :=
  (coeff K E).comap (coeff K D).subtype

theorem mem_restricted (D E : G → Prop) (x : coeff K D) :
    x ∈ restricted K D E ↔ ∀ a, E a → x.val a = 0 :=
  ⟨fun h => h.2, fun h => ⟨x.property.1,h⟩⟩

def labelDir (c : I → G) (a : G) : Prop :=
  ∀ b : G, ⁅a,b⁆ ∈ Subgroup.closure (Set.range c)

def candidate (p j : ℕ) (c : G) : Prop :=
  c ∈ Subgroup.center G ∧ c ≠ 1 ∧ rowCount c = p ^ (2*j)

def valid (p : ℕ) (tag : I → ℕ) (f : I) (c : I → G) : Prop :=
  (∀ i, candidate p (tag i) (c i)) ∧
  (∀ i d, candidate p (tag i) d → ∃ m : ℕ, c i ^ m = d) ∧
  ∀ a, direction (c f) a → (∀ i, direction (c i) a) ∧ labelDir c a

def accepts (tag : I → ℕ) (f q t : I) (G : Type) [Group G] : Prop :=
  ∃ c : I → G, valid (Nat.card K) tag f c ∧
    gap (fun i => restricted K (direction (c f)) (direction (c i)))
      (restricted K (direction (c f)) (labelDir c)) q t

/-- The ambient space uses one variable per table element, and the
endomorphism calculation at most one per ordered pair. -/
theorem coefficient_bounds [Fintype G] (D : G → Prop) :
    finrank K (coeff K D) ≤ Fintype.card G ∧
    finrank K (Module.End K (coeff K D)) ≤ Fintype.card G ^ 2 := by
  have h := (coeff K D).finrank_le
  rw [finrank_pi] at h
  refine ⟨h,?_⟩
  rw [Module.finrank_linearMap, pow_two]
  exact Nat.mul_le_mul h h
end Table
end PersistentTrace.Encoding.Recognition
