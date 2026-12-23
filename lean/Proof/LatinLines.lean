module
public import Proof.Latin

@[expose] public section

/-! A clique of size greater than four is contained in a line. Hence a
graph isomorphism preserves the parallel classes, up to a permutation. -/
noncomputable section
namespace PersistentTrace.Latin
set_option autoImplicit false
open SimpleGraph Role
open scoped Classical
variable {G H : Type} [Group G] [Group H]

private theorem two {X : Type} (S : Finset X) (i : Role) (P : X → Role → Prop)
    (exists_role : ∀ x ∈ S, ∃ j, j ≠ i ∧ P x j)
    (inj : ∀ x ∈ S, ∀ y ∈ S, ∀ j, j ≠ i → P x j → P y j → x = y) :
    S.card ≤ 2 := by
  have ex (x : S) := exists_role x x.property
  choose f good using ex
  let g : S → {r : Role // r ≠ i} := fun x => ⟨f x, (good x).1⟩
  have hinj : Function.Injective g := by
    intro x y h
    have e : f x = f y := congrArg Subtype.val h
    apply Subtype.ext
    exact inj x x.property y y.property _ (good x).1 (good x).2 (e.symm ▸ (good y).2)
  have hc : Fintype.card {r : Role // r ≠ i} = 2 := by cases i <;> decide
  simpa only [hc, Fintype.card_coe] using Fintype.card_le_of_injective g hinj

private theorem last_role {i j k l : Role} (ij : j ≠ i) (ik : k ≠ i)
    (il : l ≠ i) (jk : k ≠ j) (jl : l ≠ j) : k = l := by
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

def Clique (S : Finset (Cell G)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ i, label i x = label i y

private theorem on_line {S : Finset (Cell G)} (hc : Clique S) (i : Role) (a : G)
    {z : Cell G} (hz : z ∈ S) (hoff : label i z ≠ a) :
    (S.filter fun x => label i x = a).card ≤ 2 := by
  apply two _ i (fun x j => label j x = label j z)
  · intro x hx
    obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, hj⟩ := hc x hx z hz
    exact ⟨j, by rintro rfl; exact hoff (hj.symm.trans ha), hj⟩
  · intro x hx y hy j hj hxj hyj
    apply (coordinates G j i hj).injective
    exact Prod.ext (hxj.trans hyj.symm)
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

private theorem off_line {S : Finset (Cell G)} (hc : Clique S)
    {x y : Cell G} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) {i : Role}
    (he : label i x = label i y) :
    (S.filter fun z => ¬ label i z = label i x).card ≤ 2 := by
  apply two _ i (fun z j => label j z = label j x)
  · intro z hz
    obtain ⟨hz, hne'⟩ := Finset.mem_filter.mp hz
    obtain ⟨j, hj⟩ := hc z hz x hx
    exact ⟨j, fun h => hne' (h ▸ hj), hj⟩
  · intro z hz w hw j hj hzj hwj
    obtain ⟨hz, hnz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hw, hnw⟩ := Finset.mem_filter.mp hw
    obtain ⟨k, hk⟩ := hc z hz y hy
    obtain ⟨l, hl⟩ := hc w hw y hy
    have ki : k ≠ i := by rintro rfl; exact hnz (hk.trans he.symm)
    have li : l ≠ i := by rintro rfl; exact hnw (hl.trans he.symm)
    have kj : k ≠ j := by
      rintro rfl
      exact hj (unique_role hne (hzj.symm.trans hk) he)
    have lj : l ≠ j := by
      rintro rfl
      exact hj (unique_role hne (hwj.symm.trans hl) he)
    obtain rfl := last_role hj ki li kj lj
    exact (coordinates G k j kj).injective (Prod.ext (hk.trans hl.symm) (hzj.trans hwj.symm))

theorem big_clique {S : Finset (Cell G)} (hc : Clique S) (hb : 4 < S.card) :
    ∃ (i : Role) (a : G), ∀ z ∈ S, label i z = a := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨i, hi⟩ := hc x hx y hy
  refine ⟨i, label i x, fun z hz => ?_⟩
  by_contra hn
  have hon := on_line hc _ _ hz hn
  have hoff := off_line hc hx hy hne hi
  have ht := Finset.card_filter_add_card_filter_not (s := S) (fun z => label i z = label i x)
  omega

variable [Fintype G] [Fintype H]

theorem iso_line (f : graph G ≃g graph H) (he : Fintype.card G = Fintype.card H)
    (hn : 4 < Fintype.card G) (i : Role) (a : G) :
    ∃ (j : Role) (b : H), ∀ x, label i x = a ↔ label j (f x) = b := by
  let I := Finset.univ.filter (fun x : Cell G => label i x = a)
  let S := I.image f
  have hI : I.card = Fintype.card G := by
    unfold I
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (lineEquiv i a)
  have hS : S.card = Fintype.card G := (Finset.card_image_of_injective _ f.injective).trans hI
  have hc : Clique S := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_cases e : u = v
    · exact ⟨row, by rw [e]⟩
    exact (f.map_adj_iff.mpr ⟨e, i, (Finset.mem_filter.mp hu).2.trans
      (Finset.mem_filter.mp hv).2.symm⟩).2
  obtain ⟨j, b, h⟩ := big_clique hc (by omega)
  let T := Finset.univ.filter (fun y : Cell H => label j y = b)
  have ht : T.card = Fintype.card H := by
    unfold T
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (lineEquiv j b)
  have eqST : S = T := Finset.eq_of_subset_of_card_le
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z hz⟩) (by omega)
  refine ⟨j,b,fun x => ?_⟩
  have iff1 : f x ∈ S ↔ label i x = a := by simp [S, I, f.injective.eq_iff]
  rw [eqST] at iff1
  simpa [T] using iff1.symm

theorem iso_parallel (f : graph G ≃g graph H) (he : Fintype.card G = Fintype.card H)
    (hn : 4 < Fintype.card G) (i : Role) :
    ∃ j, ∀ x y, label i x = label i y ↔ label j (f x) = label j (f y) := by
  obtain ⟨j, b, first⟩ := iso_line f he hn i 1
  have h (a : G) : ∃ c, ∀ x, label i x = a ↔ label j (f x) = c := by
    by_cases ha : a = 1
    · exact ha.symm ▸ ⟨b, first⟩
    obtain ⟨k, c, hk⟩ := iso_line f he hn i a
    have eq : k = j := by
      by_contra ne
      obtain ⟨z, ⟨hz,hz'⟩, _⟩ := lines_meet ne c b
      obtain ⟨x,rfl⟩ := f.surjective z
      exact ha (((hk x).mpr hz).symm.trans ((first x).mpr hz'))
    exact ⟨c, eq ▸ hk⟩
  refine ⟨j,fun x y => ?_⟩
  obtain ⟨c,hc⟩ := h (label i y)
  rw [hc, (hc y).mp rfl]

end PersistentTrace.Latin
