module
public import Proof.Commutator

@[expose] public section

/-! Additive extension of a guarded assignment. The separating row has
at most one functional per source element and one per ordered pair.
Nothing in this argument enumerates all dual vectors. -/
noncomputable section
namespace PersistentTrace.Extension
set_option autoImplicit false
open Submodule
open scoped Classical

variable (K : Type) {A B L : Type} [Field K] [AddCommGroup L] [Module K L]
variable (ok : A → B → Prop) (π : B → L)

def Allowed (a : A) : Submodule K L := span K (π '' {b | ok a b})

theorem mem_allowed {a : A} {b : B} (h : ok a b) : π b ∈ Allowed K ok π a :=
  subset_span ⟨b, h, rfl⟩

variable [Mul A]

def Solution (t : A → L) : Prop :=
  (∀ a, t a ∈ Allowed K ok π a) ∧ ∀ a c, t (a*c) = t a + t c

abbrev Defect := (∀ x : A, L ⧸ Allowed K ok π x) × (A × A → L)

def test : (A → L) →ₗ[K] Defect K ok π where
  toFun t := (fun x => (Allowed K ok π x).mkQ (t x),
    fun z => t (z.1 * z.2) - t z.1 - t z.2)
  map_add' t u := by
    apply Prod.ext
    · funext x; exact map_add _ _ _
    · funext z; simp [add_sub_add_comm]
  map_smul' a t := by
    apply Prod.ext
    · funext x; exact map_smul _ _ _
    · funext z; simp [smul_sub]

theorem solution_iff (t : A → L) : Solution K ok π t ↔ t ∈ LinearMap.ker (test K ok π) := by
  change _ ↔ ((fun x => (Allowed K ok π x).mkQ (t x)),
    (fun z : A × A => t (z.1 * z.2) - t z.1 - t z.2)) = (0, 0)
  simp only [Solution, Prod.mk.injEq, funext_iff, Pi.zero_apply, mkQ_apply,
    Quotient.mk_eq_zero, Prod.forall, sub_eq_iff_eq_add, add_zero, add_comm]

def atRow (a : A) : Submodule K L :=
  (LinearMap.ker (test K ok π)).map (LinearMap.proj a)

theorem atRow_iff (a : A) (y : L) :
    y ∈ atRow K ok π a ↔ ∃ t, Solution K ok π t ∧ t a = y := by
  simp only [atRow, Submodule.mem_map, solution_iff, LinearMap.proj_apply]

/-- Factor a separating functional through the complete test map. -/
theorem separate (a : A) (b : B) (h : ¬ ∃ t, Solution K ok π t ∧ t a = π b) :
    ∃ (l₀ : Module.Dual K L) (F : Module.Dual K (Defect K ok π)),
      l₀ (π b) ≠ 0 ∧ ∀ t : A → L, l₀ (t a) = F (test K ok π t) := by
  let H := atRow K ok π a
  have hn : H.mkQ (π b) ≠ 0 :=
    fun e => h ((atRow_iff K ok π a _).mp ((Quotient.mk_eq_zero H).mp e))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hn
  let l := φ.comp H.mkQ
  have ker : LinearMap.ker (test K ok π) ≤ LinearMap.ker (l.comp (LinearMap.proj a)) := by
    intro t ht
    have he : H.mkQ (t a) = 0 := (Quotient.mk_eq_zero H).mpr ⟨t, ht, rfl⟩
    change φ (H.mkQ (t a)) = 0
    rw [he, map_zero]
  obtain ⟨F, hF⟩ := (factor_iff _ _).mpr ker
  exact ⟨l, F, hφ, fun t => (LinearMap.congr_fun hF t).symm⟩

theorem eliminate [Fintype A] (a : A) (b : B)
    (h : ¬ ∃ t, Solution K ok π t ∧ t a = π b) :
    ∃ (l₀ : Module.Dual K L) (f : A → Module.Dual K L) (g : A × A → Module.Dual K L),
      l₀ (π b) ≠ 0 ∧ (∀ x y, ok x y → f x (π y) = 0) ∧
      ∀ t : A → L, l₀ (t a) = (∑ x, f x (t x)) +
        ∑ z : A × A, g z (t (z.1 * z.2) - t z.1 - t z.2) := by
  obtain ⟨l, F, hl, he⟩ := separate K ok π a b h
  let Q := fun x => L ⧸ Allowed K ok π x
  let F₁ := F.comp (LinearMap.inl K (∀ i, Q i) (A × A → L))
  let F₂ := F.comp (LinearMap.inr K (∀ i, Q i) (A × A → L))
  let f := fun x => (F₁.comp (LinearMap.single K Q x)).comp (Allowed K ok π x).mkQ
  let g := fun z => F₂.comp (LinearMap.single K (fun _ => L) z)
  refine ⟨l, f, g, hl, ?_, ?_⟩
  · intro x y hy
    have hq : (Allowed K ok π x).mkQ (π y) = 0 :=
      (Quotient.mk_eq_zero _).mpr (mem_allowed K ok π hy)
    rw [show f x (π y) = (F₁.comp (LinearMap.single K Q x)) ((Allowed K ok π x).mkQ (π y))
        from rfl, hq, map_zero]
  · intro t
    rw [he]
    let u := test K ok π t
    have splitF : F u = F₁ u.1 + F₂ u.2 := by
      change F u = F (u.1, 0) + F (0, u.2)
      rw [← map_add]
      simp
    rw [splitF]
    change _ = (∑ x, F₁ (Pi.single x (u.1 x))) + ∑ z, F₂ (Pi.single z (u.2 z))
    rw [← map_sum, ← map_sum, LinearMap.sum_single_apply, LinearMap.sum_single_apply]

end PersistentTrace.Extension
