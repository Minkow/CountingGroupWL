module
public import Proof.GroupNormal

@[expose] public section

/-! # Invertibility of the triangular normal form on the separated summands -/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Pattern.Normal
open Module
variable {K n t : Type} [Field K] [Fintype n] (g : Normal K n t)

abbrev Star (K n t : Type) := Vec K n × Blocks K n t × Blocks K n t

def onStar : End K (Star K n t) where
  toFun x := (g.act (0,x)).2
  map_add' x y := by simp [act_apply,smul_add]; abel
  map_smul' r x := by
    simp [act_apply,smul_add,smul_comm g.α r,smul_comm g.δ r]

theorem onStar_apply (x : Star K n t) :
    g.onStar x = (g.D x.1,g.α • x.2.1,g.δ • x.2.2 + R g.U x.2.1 + g.F x.1) := rfl

theorem acts_by_blocks (x : Ambient K n t) :
    g.act x = (g.ζ * x.1,g.onStar x.2) := rfl

/-- On the summand complementary to the distinguished line the free
off-diagonal maps do not affect invertibility. -/
theorem invertible_star (b : t) (i : n) :
    IsUnit g.onStar ↔ IsUnit g.D ∧ g.α * g.δ ≠ 0 := by
  rw [End.isUnit_iff,End.isUnit_iff, mul_ne_zero_iff]
  constructor
  · intro h
    have hs : Function.Surjective g.D := by
      intro v
      obtain ⟨x,hx⟩ := h.2 (v,0,0)
      exact ⟨x.1,congrArg Prod.fst hx⟩
    let oneBlock : Blocks K n t := fun _ _ => 1
    refine ⟨⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,?_,?_⟩
    · intro hz
      obtain ⟨x,hx⟩ := h.2 (0,oneBlock,0)
      have e := congrArg (fun w : Star K n t => w.2.1 (b,false) i) hx
      simp [onStar_apply,oneBlock,hz] at e
    · intro hz
      have e : g.onStar (0,0,oneBlock) = g.onStar 0 := by simp [onStar_apply,hz]
      have t := congrArg (fun w : Star K n t => w.2.2 (b,false) i) (h.1 e)
      exact one_ne_zero t
  · rintro ⟨h,hα,hδ⟩
    constructor
    · rintro ⟨x,p,q⟩ ⟨y,p',q'⟩ he
      simp only [onStar_apply,Prod.mk.injEq] at he
      have hx := h.1 he.1
      have hp := smul_right_injective _ hα he.2.1
      subst y p'
      have hq := smul_right_injective _ hδ
        (add_right_cancel (add_right_cancel he.2.2))
      rw [hq]
    · rintro ⟨y,p,q⟩
      obtain ⟨x,hx⟩ := h.2 y
      let u := g.α⁻¹ • p
      let v := g.δ⁻¹ • (q - g.F x - R g.U u)
      refine ⟨(x,u,v),?_⟩
      rw [onStar_apply]
      dsimp only [u,v]
      rw [hx,smul_inv_smul₀ hα,smul_inv_smul₀ hδ,sub_add_cancel,sub_add_cancel]

theorem invertible (b : t) (i : n) :
    IsUnit g.act ↔ g.ζ ≠ 0 ∧ IsUnit g.D ∧ g.α * g.δ ≠ 0 := by
  rw [← g.invertible_star b i,End.isUnit_iff,End.isUnit_iff]
  constructor
  · intro h
    constructor
    · intro hz
      have he : g.act (1,0) = g.act (0,0) := by simp [acts_by_blocks,hz]
      exact one_ne_zero (congrArg Prod.fst (h.1 he))
    · constructor
      · intro x y he
        exact congrArg Prod.snd (h.1 (show g.act (0,x) = g.act (0,y) by
          rw [acts_by_blocks,acts_by_blocks,he]))
      · intro y
        obtain ⟨x,hx⟩ := h.2 (0,y)
        exact ⟨x.2,congrArg Prod.snd hx⟩
  · rintro ⟨hz,h⟩
    have hu : Function.Bijective (fun a => g.ζ * a) :=
      ⟨mul_right_injective₀ hz,fun a => ⟨g.ζ⁻¹ * a,mul_inv_cancel_left₀ hz _⟩⟩
    exact hu.prodMap h
end PersistentTrace.Encoding.Pattern.Normal
