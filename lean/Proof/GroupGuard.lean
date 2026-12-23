module
public import Proof.GroupCyclic

@[expose] public section

/-!
# Identifying a factor with an extra central summand

The tests are `a ^ p = 1` and centrality, relative to that set, of
`y * a * y⁻¹ * (a ^ r)⁻¹`. They identify an eigenspace on the quotient
by the center. The value of y in the base is irrelevant.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct

section Abstract
variable {G H A B : Type} [Group G] [Group H] [Group A] [Group B]

def Guard (p r : ℕ) (y a : G) : Prop :=
  a ^ p = 1 ∧ ∀ d : G, d ^ p = 1 → d * (y * a * y⁻¹ * (a ^ r)⁻¹) =
    (y * a * y⁻¹ * (a ^ r)⁻¹) * d

theorem guard_map (f : G ≃* H) {p r : ℕ} {y a : G} (h : Guard p r y a) :
    Guard p r (f y) (f a) := by
  refine ⟨by rw [← map_pow, h.1, map_one], ?_⟩
  intro d hd
  obtain ⟨z,rfl⟩ := f.surjective d
  have e : z ^ p = 1 := f.injective (by rw [map_pow, hd, map_one])
  simpa only [map_mul, map_pow, map_inv] using congrArg f (h.2 z e)

theorem guard_iff (f : G ≃* H) (p r : ℕ) (y a : G) :
    Guard p r (f y) (f a) ↔ Guard p r y a := by
  refine ⟨fun h => ?_, guard_map f⟩
  simpa using guard_map f.symm h

/-- An isomorphic copy of a group inside the table with range given by
the two bounded word tests. -/
structure Chart (p r : ℕ) (y : G) (A : Type) [Group A] where
  emb : A →* G
  inj : Function.Injective emb
  range : ∀ a, Guard p r y a ↔ ∃ w, emb w = a

namespace Chart
variable {p r : ℕ} {y : G} {z : H}

def reparam (c : Chart p r y A) (e : B ≃* A) : Chart p r y B where
  emb := c.emb.comp e.toMonoidHom
  inj := c.inj.comp e.injective
  range a := by
    rw [c.range]
    exact ⟨fun ⟨v,hv⟩ => ⟨e.symm v, by simp [hv]⟩, fun ⟨u,hu⟩ => ⟨e u,hu⟩⟩

def transfer (c : Chart p r y A) (f : H ≃* G) (he : f z = y) : Chart p r z A where
  emb := f.symm.toMonoidHom.comp c.emb
  inj := f.symm.injective.comp c.inj
  range a := by
    rw [← guard_iff f, he, c.range]
    exact ⟨fun ⟨v,hv⟩ => ⟨v, (f.symm_apply_eq).mpr hv⟩,
      fun ⟨v,hv⟩ => ⟨v, (f.symm_apply_eq).mp hv⟩⟩

def same (c : Chart p r y A) (d : Chart p r y B) : A ≃* B :=
  (MonoidHom.ofInjective c.inj).trans
    ((MulEquiv.subgroupCongr (show c.emb.range = d.emb.range by
      ext a
      exact (c.range a).symm.trans (d.range a))).trans (MonoidHom.ofInjective d.inj).symm)

def induced (c : Chart p r y A) (d : Chart p r z B) (f : G ≃* H) (he : f y = z) :
    A ≃* B := c.same (d.transfer f he)

end Chart
end Abstract

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Group Z]

def Isolation (p : ℕ) (Z : Type) [Group Z] : Prop :=
  Nat.Coprime p 3 ∧ ∀ z : Z, z ^ p = 1 → z = 1

namespace Layer
variable (L : Layer K V W) (χ : C₃ →* Kˣ) (ψ : C₃ →* MulAut Z)

def embed : L.Base →* Stage L χ ψ where
  toFun x := inl (x,1)
  map_one' := map_one _
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg inl (Prod.ext rfl (one_mul (1 : Z)).symm)

theorem embed_injective : Function.Injective (L.embed χ ψ) :=
  fun _ _ h => congrArg (fun x => x.left.1) h

theorem conjugate (y : Stage L χ ψ) (w : L.Base) :
    y * L.embed χ ψ w * y⁻¹ = L.embed χ ψ (y.left.1 * L.act χ y.right w * y.left.1⁻¹) := by
  change y * inl (w,(1:Z)) * y⁻¹ = inl _
  apply SemidirectProduct.ext
  · simp only [mul_left, mul_right, right_inl, mul_one, left_inl, inv_left,
      ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      MulAut.one_apply]
    rw [parallel_apply]
    apply Prod.ext <;> simp
  · simp

variable {p : ℕ} [CharP K p] (hZ : Isolation p Z)

theorem embed_pow (w : L.Base) : L.embed χ ψ w ^ p = 1 := by
  rw [← map_pow, L.pow_char, map_one]

include hZ in
theorem power_iff (a : Stage L χ ψ) : a ^ p = 1 ↔ ∃ w, L.embed χ ψ w = a := by
  constructor
  · intro h
    have hr := right_of_pow h hZ.1
    have he : a = inl a.left := SemidirectProduct.ext rfl hr
    rw [he, ← map_pow] at h
    have he' : a.left ^ p = 1 := inl_injective (h.trans (map_one _).symm)
    have hz := hZ.2 a.left.2 (congrArg Prod.snd he')
    exact ⟨a.left.1, SemidirectProduct.ext (Prod.ext rfl hz.symm) hr.symm⟩
  · rintro ⟨w,rfl⟩
    exact L.embed_pow χ ψ w

include hZ in
theorem central_iff (hL : L.Reduced) (w : L.Base) :
    (∀ d : Stage L χ ψ, d ^ p = 1 → d * L.embed χ ψ w = L.embed χ ψ w * d) ↔
      (w.1.x = 0 ∧ w.2.x = 0) := by
  rw [← hL.1, ← hL.2, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h
    have hm (x : L.Base) : x*w = w*x := by
      apply L.embed_injective χ ψ
      rw [map_mul, map_mul]
      exact h _ (L.embed_pow χ ψ x)
    exact ⟨fun a => congrArg Prod.fst (hm (a,1)), fun d => congrArg Prod.snd (hm (1,d))⟩
  · rintro ⟨h₁,h₂⟩ d hd
    obtain ⟨x,rfl⟩ := (L.power_iff χ ψ hZ d).mp hd
    rw [← map_mul, ← map_mul]
    exact congrArg (L.embed χ ψ) (Prod.ext (h₁ x.1) (h₂ x.2))

omit [CharP K p] in
theorem eigen_test (b : Form K V W) (x y : b.Point) (r : ℕ) (s : Kˣ) :
    (y * b.dilation s x * y⁻¹ * (x ^ r)⁻¹).x = 0 ↔ (s : K) • x.x = (r : K) • x.x := by
  rw [Form.x_mul, Form.x_mul, Form.x_mul, Form.x_inv, Form.x_inv, Form.pow_formula]
  change y.x + ((s : K) • x.x) + -y.x + -((r : K) • x.x) = 0 ↔ _
  rw [add_comm y.x, add_assoc _ y.x, add_neg_cancel, add_zero, ← sub_eq_add_neg, sub_eq_zero]

include hZ in
theorem guard_embed (hL : L.Reduced) (r : ℕ) (y : Stage L χ ψ) (x : L.Base) :
    Guard p r y (L.embed χ ψ x) ↔
      ((χ y.right : K) • x.1.x = (r : K) • x.1.x ∧
       (↑((χ y.right)⁻¹) : K) • x.2.x = (r : K) • x.2.x) := by
  unfold Guard
  rw [and_iff_right (L.embed_pow χ ψ x), L.conjugate, ← map_pow, ← map_inv, ← map_mul,
    L.central_iff χ ψ hZ hL]
  exact and_congr (eigen_test L.lo x.1 _ r _) (eigen_test L.hi x.2 _ r _)

omit [CharP K p] in
theorem eigen_zero {a c : K} (h : a ≠ c) (x : V) :
    a • x = c • x ↔ x = 0 := by
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_right (sub_ne_zero.mpr h)]

def loIn : L.lo.Point × Multiplicative W →* L.Base where
  toFun a := (a.1, L.hi.central a.2.toAdd)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (L.hi.central_add _ _)
def hiIn : L.hi.Point × Multiplicative W →* L.Base where
  toFun a := (L.lo.central a.2.toAdd, a.1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (L.lo.central_add _ _) rfl

omit [CharP K p] in
theorem loIn_injective : Function.Injective L.loIn := by
  intro x y e
  have h := congrArg Prod.fst e
  exact Prod.ext h
    (Multiplicative.toAdd.injective (L.hi.central_injective (congrArg Prod.snd e)))
omit [CharP K p] in
theorem hiIn_injective : Function.Injective L.hiIn := by
  intro x y e
  exact Prod.ext (congrArg Prod.snd e)
    (Multiplicative.toAdd.injective (L.lo.central_injective (congrArg Prod.fst e)))

variable (hL : L.Reduced) (r : ℕ) (y : Stage L χ ψ)

def loChart (hZ : Isolation p Z) (hL : L.Reduced)
    (ha : (χ y.right : K) = r) (hb : (↑((χ y.right)⁻¹) : K) ≠ (r : K)) :
    Chart p r y (L.lo.Point × Multiplicative W) where
  emb := (L.embed χ ψ).comp L.loIn
  inj := (L.embed_injective χ ψ).comp L.loIn_injective
  range a := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (L.power_iff χ ψ hZ _).mp h.1
      have he := ((L.guard_embed χ ψ hZ hL r y x).mp h).2
      have hz := (eigen_zero hb x.2.x).mp he
      refine ⟨(x.1, Multiplicative.ofAdd x.2.c), ?_⟩
      exact congrArg (L.embed χ ψ) (Prod.ext rfl (Form.Point.ext hz.symm rfl))
    · rintro ⟨u,rfl⟩
      apply (L.guard_embed χ ψ hZ hL r y (L.loIn u)).mpr
      exact ⟨by rw [ha], (eigen_zero hb _).mpr rfl⟩

def hiChart (hZ : Isolation p Z) (hL : L.Reduced)
    (ha : (χ y.right : K) ≠ (r : K)) (hb : (↑((χ y.right)⁻¹) : K) = r) :
    Chart p r y (L.hi.Point × Multiplicative W) where
  emb := (L.embed χ ψ).comp L.hiIn
  inj := (L.embed_injective χ ψ).comp L.hiIn_injective
  range a := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (L.power_iff χ ψ hZ _).mp h.1
      have he := ((L.guard_embed χ ψ hZ hL r y x).mp h).1
      have hz := (eigen_zero ha x.1.x).mp he
      refine ⟨(x.2, Multiplicative.ofAdd x.1.c), ?_⟩
      exact congrArg (L.embed χ ψ) (Prod.ext (Form.Point.ext hz.symm rfl) rfl)
    · rintro ⟨u,rfl⟩
      apply (L.guard_embed χ ψ hZ hL r y (L.hiIn u)).mpr
      exact ⟨(eigen_zero ha _).mpr rfl, by rw [hb]⟩
end Layer
end PersistentTrace.Encoding.Synch
