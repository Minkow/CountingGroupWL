module
public import Proof.LogicTranslateTypes

@[expose] public section

/-! Agreement on counting formulas yields a strategy. Three extra object
registers recover the whole marked subgroup, so the fixed-point preservation
theorem applies directly, including to environments of nested binders. -/
noncomputable section
namespace PersistentTrace.Logic.Translation
open scoped Classical
open Game
set_option autoImplicit false

variable {k : ℕ} {G H : Type} [Group G] [Group H]
  {S T : Position G H}

/-- A partial matching contained in a pair of tuples of the same counting type. -/
def Supported (k : ℕ) (S : Position G H) : Prop :=
  ∃ (x : Fin k → G) (y : Fin k → H), profile x = profile y ∧ S ⊆ marks x y

theorem Supported.restrict (h : Supported k T) (hs : S ⊆ T) : Supported k S := by
  obtain ⟨x,y,e,t⟩ := h
  exact ⟨x,y,e,hs.trans t⟩

theorem Supported.unique (h : Supported k S) {a : G} {b c : H}
    (hb : (a,b) ∈ S) (hc : (a,c) ∈ S) : b = c := by
  obtain ⟨x,y,e,t⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (t hb)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (t hc)
  obtain ⟨xi,yi⟩ := Prod.mk.inj hi
  obtain ⟨xj,yj⟩ := Prod.mk.inj hj
  exact yi.symm.trans (((same_iff e (.eq i j)).mp (xi.trans xj.symm)).trans yj)

theorem Supported.product (h : Supported k S) {a b c : G} {u v w : H}
    (ha : (a,u) ∈ S) (hb : (b,v) ∈ S) (hc : (c,w) ∈ S) (he : a*b = c) :
    u*v = w := by
  obtain ⟨x,y,e,t⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (t ha)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (t hb)
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (t hc)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hl
  exact (same_iff e (.mul i j l)).mp he

theorem Supported.unit (h : Supported k S) {u : H} (hu : (1,u) ∈ S) : u = 1 :=
  mul_eq_left.mp (h.product hu hu hu (one_mul _))

omit [Group G] [Group H] in
/-- One coordinate is free after choosing just one occurrence for each pair. -/
theorem spare {x : Fin k → G} {y : Fin k → H} (h : S ⊆ marks x y) (hs : S.card < k) :
    ∃ i : Fin k, ∀ a b, S ⊆ marks (Function.update x i a) (Function.update y i b) := by
  have pick (p : S) : ∃ j : Fin k, (x j,y j) = p.val := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (h p.property)
    exact ⟨j,e⟩
  choose f hf using pick
  have hn : ¬ Function.Surjective f := by
    intro hu
    have ht := Fintype.card_le_of_surjective f hu
    rw [Fintype.card_fin,Fintype.card_coe] at ht
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  refine ⟨i,fun a b p hp => ?_⟩
  let z : S := ⟨p,hp⟩
  have ne : f z ≠ i := fun e => hi ⟨z,e⟩
  refine Finset.mem_image.mpr ⟨f z,Finset.mem_univ _,?_⟩
  rw [Function.update_of_ne ne,Function.update_of_ne ne]
  exact hf z

variable [Finite G] [Finite H]

theorem Supported.extend (h : Supported k S) (hs : S.card < k) :
    ∃ e : G ≃ H, ∀ a, Supported k (insert (a,e a) S) := by
  obtain ⟨x,y,he,hxy⟩ := h
  obtain ⟨i,hi⟩ := spare hxy hs
  obtain ⟨e,he'⟩ := rebind he i
  refine ⟨e,fun a => ⟨_,_,he' a,Finset.insert_subset ?_ (hi a (e a))⟩⟩
  simpa using marked (Function.update x i a) (Function.update y i (e a)) i

/-- Two auxiliary coordinates alongside the output being tested. -/
theorem Supported.two (h : Supported k S) (hs : S.card + 2 ≤ k) (a b : G) :
    ∃ (T : Position G H) (u v : H), Supported k T ∧ S ⊆ T ∧ (a,u) ∈ T ∧ (b,v) ∈ T := by
  obtain ⟨f,hf⟩ := h.extend (by omega)
  obtain ⟨g,hg⟩ := (hf a).extend (by have := Finset.card_insert_le (a,f a) S; omega)
  exact ⟨_, f a, g b, hg b, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩

/-- Each word in the paired generators has a forced value. The induction
only retains the original marks, the proposed output and two operands.
The number of variables therefore does not grow with the word length. -/
theorem forced (hs : S.card + 3 ≤ k) {p : G × H}
    (hp : p ∈ Subgroup.closure (S : Set (G × H))) :
    ∀ b : H, Supported k (insert (p.1,b) S) → b = p.2 := by
  induction hp using Subgroup.closure_induction with
  | mem p hp =>
    exact fun _ h => h.unique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hp)
  | one => exact fun _ h => h.unit (Finset.mem_insert_self _ _)
  | mul x y _ _ hx hy =>
    intro b h
    obtain ⟨T,u,v,a,t,hu,hv⟩ := h.two
      (by have := Finset.card_insert_le ((x*y).1,b) S; omega) x.1 y.1
    have st := (Finset.subset_insert _ _).trans t
    have eu := hx u (a.restrict (Finset.insert_subset hu st))
    have ev := hy v (a.restrict (Finset.insert_subset hv st))
    have e := a.product hu hv (t (Finset.mem_insert_self _ _)) rfl
    exact e.symm.trans (congrArg₂ (· * ·) eu ev)
  | inv x _ hx =>
    intro b h
    obtain ⟨T,u,v,a,t,hu,hv⟩ := h.two
      (by have := Finset.card_insert_le (x⁻¹.1,b) S; omega) x.1 1
    have st := (Finset.subset_insert _ _).trans t
    have eu := hx u (a.restrict (Finset.insert_subset hu st))
    have e := a.product hu (t (Finset.mem_insert_self _ _)) hv (mul_inv_cancel _)
    exact (eq_inv_of_mul_eq_one_right (e.trans (a.unit hv))).trans (congrArg Inv.inv eu)

/-- Project the subgroup of paired words. One bijection then agrees with
the second projection on every element of this subgroup. -/
theorem Supported.realize (h : Supported k S) (hs : S.card + 3 ≤ k) : Realized S := by
  obtain ⟨f,hf⟩ := h.extend (by omega)
  let D := Subgroup.closure (S : Set (G × H))
  have a (p : G × H) (hp : p ∈ D) : f p.1 = p.2 := forced hs hp _ (hf p.1)
  refine ⟨f,D.map (MonoidHom.fst G H),?_,?_⟩
  · intro p hp
    have d : p ∈ D := Subgroup.subset_closure hp
    exact ⟨Subgroup.mem_map.mpr ⟨p,d,rfl⟩,a p d⟩
  · intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Subgroup.mem_map.mp hy
    exact (a (p*q) (D.mul_mem hp hq)).trans (congrArg₂ (· * ·) (a p hp) (a q hq)).symm

def strategy {x : Fin (k+3) → G} {y : Fin (k+3) → H} (h : profile x = profile y) :
    GroupStrategy G H k where
  good := Supported (k+3)
  start := ⟨x,y,h,Finset.empty_subset _⟩
  shrink u a := a.restrict u
  extend _ s a := a.extend (by omega)
  realize _ s a := a.realize (by omega)

end PersistentTrace.Logic.Translation
