module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A finite group has a generating set of logarithmic size. -/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

/-- The subgroup and one translate inject disjointly into any proper
overgroup containing the translating element. -/
lemma double_subgroup {H K : Subgroup G} (hle : H ≤ K) {x : G} (hx : x ∈ K) (hn : x ∉ H) :
    2 * Fintype.card H ≤ Fintype.card K := by
  let f : Bool × H → K
    | (false,y) => ⟨y.val, hle y.property⟩
    | (true,y) => ⟨x*y.val, K.mul_mem hx (hle y.property)⟩
  have ne (y z : H) : x*y.val ≠ z.val := by
    intro e
    apply hn
    rw [← mul_div_cancel_right x y.val, e]
    exact H.div_mem z.property y.property
  have hi : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    have he := congrArg Subtype.val h
    cases a <;> cases b
    · exact Prod.ext rfl (Subtype.ext he)
    · exact (ne z y he.symm).elim
    · exact (ne y z he).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel (a := x) he))
  simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_injective f hi

/-- Maximize the number of chosen elements subject to the doubling bound.
If the closure were proper, adding an outside element would improve it. -/
theorem small_generators (G : Type) [Group G] [Fintype G] :
    ∃ s : Finset G, s.card ≤ Nat.clog 2 (Fintype.card G) ∧
      Subgroup.closure (s : Set G) = ⊤ := by
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  let good := Finset.univ.filter fun s : Finset G => 2^s.card ≤ Fintype.card (H s)
  have hg (s : Finset G) : s ∈ good ↔ 2^s.card ≤ Fintype.card (H s) := by simp [good]
  have h0 : ∅ ∈ good := by
    rw [hg, Finset.card_empty, pow_zero]
    exact Fintype.card_pos
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image good Finset.card ⟨_, h0⟩
  have hsize := (hg s).mp hs
  refine ⟨s, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_, ?_⟩
  · exact hsize.trans ((Fintype.card_le_of_injective _ (H s).subtype_injective).trans
      (Nat.le_pow_clog (by decide) _))
  · by_contra h
    obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    have hx' : x ∉ s := fun h => hx (Subgroup.subset_closure h)
    have hle : H s ≤ H (insert x s) := Subgroup.closure_mono (by
      intro y hy
      exact Finset.mem_insert_of_mem hy)
    have hk : x ∈ H (insert x s) := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    have hnew : insert x s ∈ good := by
      rw [hg, Finset.card_insert_of_notMem hx', pow_succ', Nat.mul_comm 2]
      exact (Nat.mul_le_mul_right 2 hsize).trans
        (by rw [Nat.mul_comm]; exact double_subgroup hle hk hx)
    have he := hmax _ hnew
    rw [Finset.card_insert_of_notMem hx'] at he
    omega

end PersistentTrace.Fourier
