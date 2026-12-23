module
public import Proof.GroupSeparator

@[expose] public section

/-! # Invariance of the dimension test under arbitrary table isomorphisms -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Module
open scoped commutatorElement
variable {G H I : Type} [Group G] [Group H]
    (e : G ≃* H)

theorem candidate_map (p r : ℕ) (a : G) :
    candidate p r (e a) ↔ candidate p r a := by
  have hc : e a ∈ Subgroup.center H ↔ a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro h g
      exact e.injective (by rw [map_mul, map_mul, h])
    · intro h z
      obtain ⟨g,rfl⟩ := e.surjective z
      rw [← map_mul, ← map_mul, h]
  have hz : e a ≠ 1 ↔ a ≠ 1 := by rw [← map_one e, Ne, Ne, e.injective.eq_iff]
  rw [candidate, candidate, hc, hz, rowCount_map]

theorem dir_map (c a : G) : direction (e c) (e a) ↔ direction c a :=
  ⟨fun h => by simpa using direction_map e.symm h, direction_map e⟩

theorem label_map (c : I → G) (a : G) : labelDir (e ∘ c) (e a) ↔ labelDir c a := by
  have h (z : G) :
      e z ∈ Subgroup.closure (Set.range (e ∘ c)) ↔ z ∈ Subgroup.closure (Set.range c) := by
    rw [Set.range_comp]
    change e.toMonoidHom z ∈ Subgroup.closure (e.toMonoidHom '' Set.range c) ↔ _
    rw [← MonoidHom.map_closure]
    exact ⟨fun ⟨x,hx,he⟩ => (e.injective he) ▸ hx, fun hz => ⟨z,hz,rfl⟩⟩
  constructor
  · intro hy b
    exact (h _).mp (by rw [map_commutatorElement]; exact hy _)
  · intro hx d
    obtain ⟨b,rfl⟩ := e.surjective d
    rw [← map_commutatorElement]
    exact (h _).mpr (hx b)

theorem valid_map {p : ℕ} {tag : I → ℕ} {f : I} {c : I → G}
    (hc : valid p tag f c) : valid p tag f (e ∘ c) := by
  refine ⟨fun i => (candidate_map e _ _ _).mpr (hc.1 i), ?_, ?_⟩
  · intro i d hd
    obtain ⟨a,rfl⟩ := e.surjective d
    obtain ⟨n,hn⟩ := hc.2.1 i a ((candidate_map e _ _ _).mp hd)
    exact ⟨n, by rw [Function.comp_apply, ← map_pow, hn]⟩
  · intro a ha
    obtain ⟨z,rfl⟩ := e.surjective a
    obtain ⟨h,h'⟩ := hc.2.2 z ((dir_map e _ _).mp ha)
    exact ⟨fun i => direction_map e (h i), (label_map e c _).mpr h'⟩

variable (K : Type) [Field K]

def coeffMap (D : G → Prop) (D' : H → Prop) (h : ∀ a, D' (e a) ↔ D a) :
    coeff K D ≃ₗ[K] coeff K D' where
  toFun x := ⟨fun b => x.val (e.symm b), by
    constructor
    · intro a b
      dsimp only
      rw [map_mul]; exact x.property.1 _ _
    · intro a ha
      exact x.property.2 _ ((h _).mp (by simpa using ha))⟩
  invFun x := ⟨fun b => x.val (e b), by
    constructor
    · intro a b
      dsimp only
      rw [map_mul]; exact x.property.1 _ _
    · intro a ha
      exact x.property.2 _ ((h _).mpr ha)⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    exact congrArg x.val (e.symm_apply_apply a)
  right_inv x := by
    apply Subtype.ext
    funext a
    exact congrArg x.val (e.apply_symm_apply a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restricted_map {D E : G → Prop} {D' E' : H → Prop}
    (hd : ∀ a, D' (e a) ↔ D a) (he : ∀ a, E' (e a) ↔ E a) (x : coeff K D) :
    coeffMap e K D D' hd x ∈ restricted K D' E' ↔ x ∈ restricted K D E := by
  rw [mem_restricted, mem_restricted]
  constructor
  · intro h a ha
    have hh : x.val (e.symm (e a)) = 0 := h _ ((he _).mpr ha)
    simpa using hh
  · intro h b hb
    exact h (e.symm b) ((he _).mp (by simpa using hb))

variable [Fintype G] [Fintype H] (tag : I → ℕ) (f q t : I)

include e
theorem accept_map (h : accepts K tag f q t G) : accepts K tag f q t H := by
  obtain ⟨c,hc,hg⟩ := h
  refine ⟨e ∘ c, valid_map e hc, ?_⟩
  have he : ∀ a, direction ((e ∘ c) f) (e a) ↔ direction (c f) a := dir_map e _
  exact carry_gap q t (coeffMap e K _ _ he)
    (fun i => restricted_map e K he (dir_map e (c i)))
    (restricted_map e K he (label_map e c)) hg

theorem accept_iff : accepts K tag f q t G ↔ accepts K tag f q t H :=
  ⟨accept_map e K tag f q t, accept_map e.symm K tag f q t⟩

end PersistentTrace.Encoding.Recognition
