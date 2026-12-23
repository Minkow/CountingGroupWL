module
public import Proof.GroupBlocks

@[expose] public section

/-!
# Recovering the triangular normal form

All hypotheses are inclusions. In particular the argument applies to
singular maps as well as to the isomorphisms induced by group maps.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Matrix
variable {K n t : Type} [Field K] [DecidableEq t]
variable (g : Ambient K n t →ₗ[K] Ambient K n t)

def B (i : Block t) : Vec K n →ₗ[K] Vec K n :=
  LinearMap.proj i ∘ₗ takeP ∘ₗ g ∘ₗ p i
def C (i : Block t) : Vec K n →ₗ[K] Vec K n :=
  LinearMap.proj i ∘ₗ takeQ ∘ₗ g ∘ₗ q i
def shear (i : Block t) : Vec K n →ₗ[K] Vec K n :=
  LinearMap.proj i ∘ₗ takeQ ∘ₗ g ∘ₗ p i

variable {g} [Fintype n] [Fintype t] {A : t → Matrix n n K} {b : t}
namespace Conditions
variable (h : Conditions A b g)
include h

theorem on_p (i : Block t) (x : Vec K n) :
    g (p i x) = p i (B g i x) + q i (shear g i x) := by
  have hs := h.ts i _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,e⟩ := Submodule.mem_sup.mp hs
  change g (p i x) = p i ((g (p i x)).2.2.1 i) + q i ((g (p i x)).2.2.2 i)
  rw [← e]
  simp [p_apply, q_apply]

theorem on_q (i : Block t) (x : Vec K n) : g (q i x) = q i (C g i x) := by
  obtain ⟨u,e⟩ := h.qs i _ (LinearMap.mem_range_self _ x)
  change g (q i x) = q i ((g (q i x)).2.2.2 i)
  rw [← e]
  simp [q_apply]

theorem on_X (x : Vec K n) :
    g (putX x) = putX ((g (putX x)).2.1) + putQ ((g (putX x)).2.2.2) ∧
    read A ((g (putX x)).2.2.2) = 0 := by
  have hs := h.out _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,hv,rfl⟩,e⟩ := Submodule.mem_sup.mp hs
  change read A v = 0 at hv
  rw [← e]
  simp [hv]

theorem on_Z (z : K) : g (putZ z) = putZ ((g (putZ 1)).1 * z) := by
  obtain ⟨u,e⟩ := h.line _ (LinearMap.mem_range_self _ 1)
  have k : (putZ z : Ambient K n t) = z • putZ 1 := by simp
  rw [k, map_smul, ← e]
  simp [mul_comm]

theorem graph_B {i j : Block t} (hij : j ≠ i) {L : Vec K n →ₗ[K] Vec K n}
    (hp : Preserves g (graphP i j L)) (x : Vec K n) :
    B g j (L x) = L (B g i x) := by
  have e := graphP_rel hij (hp _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x)))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, h.on_p] at e
  simpa [p_apply, q_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] using e

theorem graph_C {i j : Block t} (hij : j ≠ i) {L : Vec K n →ₗ[K] Vec K n}
    (hq : Preserves g (graphQ i j L)) (x : Vec K n) :
    C g j (L x) = L (C g i x) := by
  have e := graphQ_rel hij (hq _ (LinearMap.mem_range_self _ x))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, h.on_q] at e
  simpa [q_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] using e

theorem all_B (i : Block t) : B g i = B g (b,false) := by
  by_cases hi : i = (b,false)
  · rw [hi]
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.id_apply] using h.graph_B hi (h.idP i hi) x

theorem all_C (i : Block t) : C g i = C g (b,false) := by
  by_cases hi : i = (b,false)
  · rw [hi]
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.id_apply] using h.graph_C hi (h.idQ i hi) x

theorem comm_B (i : t) (x : Vec K n) :
    B g (b,false) (A i *ᵥ x) = A i *ᵥ B g (b,false) x := by
  have e := h.graph_B (by simp) (h.matP i) x
  rw [h.all_B (b,true)] at e
  exact e
theorem comm_C (i : t) (x : Vec K n) :
    C g (b,false) (A i *ᵥ x) = A i *ᵥ C g (b,false) x := by
  have e := h.graph_C (by simp) (h.matQ i) x
  rw [h.all_C (b,true)] at e
  exact e

theorem paired (i : Block t) : shear g i = shear g (i.1,false) := by
  rcases i with ⟨i,_|_⟩
  · rfl
  apply LinearMap.ext
  intro x
  have e := diagonal_rel (h.diag i _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x)))
  simp only [LinearMap.add_apply, map_add, h.on_p] at e
  simpa [p_apply, q_apply] using e.symm
end Conditions

variable [DecidableEq n]
omit [DecidableEq t] in
theorem scalar_of_comm (hA : Data (delta A) cost) (f : Vec K n →ₗ[K] Vec K n)
    (hf : ∀ i x, f (A i *ᵥ x) = A i *ᵥ f x) : ∃ r : K, ∀ x, f x = r • x := by
  have e : delta A f.toMatrix' = 0 := by
    funext i
    change f.toMatrix' * A i - A i * f.toMatrix' = 0
    apply sub_eq_zero.mpr
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, hf]
  obtain ⟨r,hr⟩ := ker_scalar hA _ e
  exact ⟨r, fun x => by rw [← LinearMap.toMatrix'_mulVec f x, hr, smul_mulVec, one_mulVec]⟩

omit [DecidableEq n] [Fintype n] in
theorem basis_ext {f : Ambient K n t →ₗ[K] Ambient K n t}
    (hz : ∀ z, g (putZ z) = f (putZ z)) (hx : ∀ x, g (putX x) = f (putX x))
    (hp : ∀ i x, g (p i x) = f (p i x)) (hq : ∀ i x, g (q i x) = f (q i x)) :
    g = f := by
  apply LinearMap.ext
  intro w
  rw [decompose w]
  simp only [map_add, map_sum, hz, hx, hp, hq]

theorem normal_iff (hA : Data (delta A) cost) :
    (frame A b).Fixes g ↔
    ∃ r : Normal K n t, (∀ x, read A (r.F x) = 0) ∧ g = r.act := by
  constructor
  · intro h
    have hc := (fixes_iff A b g).mp h
    obtain ⟨α,hα⟩ := scalar_of_comm hA _ hc.comm_B
    obtain ⟨δ,hδ⟩ := scalar_of_comm hA _ hc.comm_C
    let r : Normal K n t :=
      { ζ := (g (putZ 1)).1
        D := takeX ∘ₗ g ∘ₗ putX
        α := α
        δ := δ
        U := fun i => (shear g (i,false)).toMatrix'
        F := takeQ ∘ₗ g ∘ₗ putX }
    refine ⟨r, fun x => (hc.on_X x).2, basis_ext ?_ ?_ ?_ ?_⟩
    · intro z
      rw [r.act_Z]
      exact hc.on_Z z
    · intro x
      rw [r.act_X]
      exact (hc.on_X x).1
    · intro i x
      rw [hc.on_p, r.act_p, hc.all_B, hα, hc.paired]
      simp only [r, LinearMap.toMatrix'_mulVec]
    · intro i x
      rw [hc.on_q, r.act_q, hc.all_C, hδ]
  · rintro ⟨r,hf,rfl⟩
    exact r.preserves A b hf

end PersistentTrace.Encoding.Pattern
