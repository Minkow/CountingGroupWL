module
public import Proof.FourierCalculus
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
Two natural choices of forbidden assignment sets for a table. The stronger
choice tests the actual generated subgroups, including all repeated
assignment positions after their set of distinct bits is taken.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open scoped Classical
variable {A B : Type} [Group A] [Group B]

/-- The only requirement on extra assignment exclusions: a local subgroup
isomorphism realizing all of them rules out an exclusion. -/
def BadOnSubgroup (bad : Finset (A × B) → Prop) : Prop :=
  ∀ S, bad S → ∀ π : A ≃ B, (∀ i ∈ S, π i.1 = i.2) →
    ∀ H : Subgroup A, (∀ i ∈ S, i.1 ∈ H) →
      (∀ x ∈ H, ∀ y ∈ H, π (x*y) = π x * π y) → False

def TableBad (S : Finset (A × B)) : Prop :=
  ∃ x y z : A × B, S = {x,y,z} ∧ ¬ (x.1 * y.1 = z.1 ↔ x.2 * y.2 = z.2)

theorem table_sound : BadOnSubgroup (TableBad (A := A) (B := B)) := by
  rintro S ⟨x, y, z, rfl, h⟩ π hπ H hH hm
  have hx := hπ x (by simp)
  have hy := hπ y (by simp)
  have hz := hπ z (by simp)
  apply h
  rw [← π.injective.eq_iff, hm x.1 (hH x (by simp)) y.1 (hH y (by simp)), hx, hy, hz]

def sourceGroup (S : Finset (A × B)) : Subgroup A := Subgroup.closure (Prod.fst '' (S : Set (A × B)))
def targetGroup (S : Finset (A × B)) : Subgroup B := Subgroup.closure (Prod.snd '' (S : Set (A × B)))

omit [Group B] in
lemma source_mem {S : Finset (A × B)} {x : A × B} (hx : x ∈ S) : x.1 ∈ sourceGroup S :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

omit [Group A] in
lemma target_mem {S : Finset (A × B)} {x : A × B} (hx : x ∈ S) : x.2 ∈ targetGroup S :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

def MarkedBad (S : Finset (A × B)) : Prop :=
  ¬ ∃ e : sourceGroup S ≃* targetGroup S,
    ∀ x, ∀ hx : x ∈ S, (e ⟨x.1, source_mem hx⟩).val = x.2

/-- Restrict a local monoid homomorphism to the generated subgroup and
identify its exact image by closure of the assigned targets. -/
theorem marked_sound : BadOnSubgroup (MarkedBad (A := A) (B := B)) := by
  intro S h π hπ H hH hm
  let f : H →* B := MonoidHom.mk' (fun x : H => π x.val)
    (fun x y => hm x.val x.property y.val y.property)
  have he : sourceGroup S ≤ ((targetGroup S).comap f).map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x.1, hH x hx⟩, ?_, rfl⟩
    change π x.1 ∈ targetGroup S
    rw [hπ x hx]
    exact target_mem hx
  have hG : sourceGroup S ≤ H := he.trans (Subgroup.map_subtype_le _)
  have hT (x : sourceGroup S) : π x.val ∈ targetGroup S := by
    obtain ⟨y, hy, hyx⟩ := he x.property
    rw [← hyx]
    exact hy
  let g : sourceGroup S →* targetGroup S :=
    MonoidHom.mk' (fun x => ⟨π x.val, hT x⟩)
      (fun x y => Subtype.ext (hm x.val (hG x.property) y.val (hG y.property)))
  have hi : Function.Injective g := by
    intro x y e
    exact Subtype.ext (π.injective (congrArg Subtype.val e))
  have ht : targetGroup S ≤ g.range.map (targetGroup S).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g ⟨x.1, source_mem hx⟩, ⟨_, rfl⟩, hπ x hx⟩
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨z, ⟨x, rfl⟩, he⟩ := ht y.property
    exact ⟨x, Subtype.ext he⟩
  exact h ⟨MulEquiv.ofBijective g ⟨hi, hs⟩, fun x hx => hπ x hx⟩

open MvPolynomial

lemma PermAxiom.table {F : Type*} [Field F] [Fintype A] [Fintype B]
    (x y z : A × B) (h : ¬ (x.1 * y.1 = z.1 ↔ x.2 * y.2 = z.2)) :
    PermAxiom (F := F) TableBad (X x * X y * X z) := by
  rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  apply PermAxiom.forbidden
  refine ⟨x, y, z, ?_, h⟩
  rw [Finsupp.support_add_eq_union, Finsupp.support_add_eq_union, Finset.union_assoc]
  ext i
  simp [or_left_comm]

lemma PermAxiom.table_mismatch {F : Type*} [Field F] [Fintype A] [Fintype B]
    (a b : A) (u v w : B) (h : u*v ≠ w) :
    PermAxiom (F := F) TableBad (X (a,u) * X (b,v) * X (a*b,w)) :=
  PermAxiom.table _ _ _ fun he => h (he.mp rfl)

lemma PermAxiom.table_mismatch_rev {F : Type*} [Field F] [Fintype A] [Fintype B]
    (a b c : A) (u v : B) (h : a*b ≠ c) :
    PermAxiom (F := F) TableBad (X (a,u) * X (b,v) * X (c,u*v)) :=
  PermAxiom.table _ _ _ fun he => h (he.mpr rfl)

end PersistentTrace.Fourier
