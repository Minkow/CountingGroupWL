module
public import Proof.CountingGame
public import Proof.LocalMarking

@[expose] public section

/-! Marked generated subgroups and the orbit argument for the two
versions of counting group WL. -/
noncomputable section
namespace PersistentTrace.Game
set_option autoImplicit false
open scoped Classical
variable {G H : Type} [Group G] [Group H] {k m : ℕ}

def generated (x : Fin m → G) : Subgroup G := Subgroup.closure (Set.range x)
def gen (x : Fin m → G) (i : Fin m) : generated x := ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- Version II records the whole marked isomorphism type. -/
def Marked (x : Fin m → G) (y : Fin m → H) : Prop :=
  ∃ e : generated x ≃* generated y, ∀ i, e (gen x i) = gen y i

/-- Version I records equality and the ternary multiplication relation. -/
def Atomic (x : Fin m → G) (y : Fin m → H) : Prop :=
  (∀ i j, x i = x j ↔ y i = y j) ∧
  (∀ i j l, x i * x j = x l ↔ y i * y j = y l)

theorem Marked.atomic {x : Fin m → G} {y : Fin m → H} (h : Marked x y) : Atomic x y := by
  obtain ⟨e, he⟩ := h
  constructor
  · intro i j
    have hh := e.injective.eq_iff (a := gen x i) (b := gen x j)
    rw [he, he] at hh
    simpa only [Subtype.ext_iff, gen] using hh.symm
  · intro i j l
    have hh := e.injective.eq_iff (a := gen x i * gen x j) (b := gen x l)
    rw [map_mul, he, he, he] at hh
    exact ⟨fun hl => congrArg Subtype.val (hh.mpr (Subtype.ext hl)),
      fun hl => congrArg Subtype.val (hh.mp (Subtype.ext hl))⟩

def Realized (S : Position G H) : Prop :=
  ∃ (f : G ≃ H) (D : Subgroup G),
    (∀ p ∈ S, p.1 ∈ D ∧ f p.1 = p.2) ∧
    ∀ a ∈ D, ∀ b ∈ D, f (a * b) = f a * f b

/-- Restrict the local multiplication map to the generated subgroup and
prove that its image is precisely the target generated subgroup. -/
theorem Realized.marked {x : Fin m → G} {y : Fin m → H}
    (h : Realized (marks x y)) : Marked x y := by
  obtain ⟨f, D, hp, hm⟩ := h
  have hx : generated x ≤ D := by
    apply (Subgroup.closure_le D).mpr
    rintro _ ⟨i, rfl⟩
    exact (hp _ (Game.marked x y i)).1
  have hy (i) : f (x i) = y i := (hp _ (Game.marked x y i)).2
  have h1 : f 1 = 1 := by
    have he := hm _ D.one_mem _ D.one_mem
    rw [one_mul] at he
    exact mul_left_cancel ((he.symm).trans (mul_one _).symm)
  let g : generated x →* H :=
    { toFun := fun a => f a.val
      map_one' := h1
      map_mul' := fun a b => hm _ (hx a.property) _ (hx b.property) }
  have hinj : Function.Injective g := fun _ _ he => Subtype.ext (f.injective he)
  have heq : g.range = generated y := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have hgen (a : G) (ha : a ∈ generated x) : f a ∈ generated y := by
        induction ha using Subgroup.closure_induction with
        | mem a ha =>
          obtain ⟨i, rfl⟩ := ha
          rw [hy]
          exact (gen y i).property
        | one => rw [h1]; exact (generated y).one_mem
        | mul a b ha hb ia ib =>
          rw [hm _ (hx ha) _ (hx hb)]; exact (generated y).mul_mem ia ib
        | inv a ha ia =>
          have hi : f a⁻¹ = (f a)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← hm _ (D.inv_mem (hx ha)) _ (hx ha), inv_mul_cancel, h1]
          rw [hi]
          exact (generated y).inv_mem ia
      exact hgen u.val u.property
    · apply (Subgroup.closure_le g.range).mpr
      rintro _ ⟨j, rfl⟩
      exact ⟨gen x j, hy j⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr heq), fun i =>
    Subtype.ext (hy i)⟩

/-- A group strategy only needs to establish a multiplication-preserving
bijection on a subgroup containing the marked inputs. -/
structure GroupStrategy (G H : Type) [Group G] [Group H] (k : ℕ) extends Strategy G H k where
  realize : ∀ S, S.card ≤ k → good S → Realized S

theorem GroupStrategy.groupWL (R : GroupStrategy G H k) (hm : m + 1 ≤ k) :
    Indistinguishable (Marked (G := G) (H := H) (m := m)) ∧
    Indistinguishable (Atomic (G := G) (H := H) (m := m)) := by
  have h (x : Fin m → G) (y : Fin m → H) (hg : R.good (marks x y)) : Marked x y :=
    (R.realize _ ((marks_card x y).trans (by omega)) hg).marked
  exact ⟨R.wl hm Marked h, R.wl hm Atomic (fun x y hg => (h x y hg).atomic)⟩

end PersistentTrace.Game
