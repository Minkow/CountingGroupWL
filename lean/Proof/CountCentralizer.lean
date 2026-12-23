module
public import PersistentTrace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! A centralizer estimate over the ground field, with no splitting-field
assumption. If a commuting family kills a vector, it also kills its image
under T. As long as the common kernel has dimension below the distance
from scalars, one such constraint gains two dimensions for the price of
one vector evaluation. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Submodule Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
                        [AddCommGroup W] [Module K W]

/-- Pointwise proportionality of two linear maps forces a common scalar. -/
private lemma common_scalar (f g : V →ₗ[K] W) (h : ∀ x, ∃ a : K, f x = a • g x) :
    ∃ a : K, ∀ x, f x = a • g x := by
  by_cases h0 : ∀ x, g x = 0
  · refine ⟨0, fun x => ?_⟩
    obtain ⟨a, ha⟩ := h x
    simp [ha, h0]
  obtain ⟨x, hx⟩ := not_forall.mp h0
  obtain ⟨a, ha⟩ := h x
  refine ⟨a, fun y => ?_⟩
  by_cases hy : ∃ b : K, g y = b • g x
  · obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := h (y - b • x)
    rw [map_sub, map_smul, map_sub, map_smul, hb, sub_self, smul_zero, sub_eq_zero] at hc
    rw [hc, ha, hb, smul_comm]
  obtain ⟨b, hb⟩ := h y
  obtain ⟨c, hc⟩ := h (x + y)
  rw [map_add, map_add, ha, hb, smul_add] at hc
  have eq : (a - c) • g x = (c - b) • g y := by
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    exact hc.trans (add_comm _ _)
  have hcb : c = b := by
    by_contra hne
    apply hy
    use (c-b)⁻¹ * (a-c)
    rw [mul_smul, eq, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  rw [hcb] at hc
  have hab := smul_left_injective K hx (add_right_cancel hc)
  rw [hb, hab]

/-- If every image is in S plus its own line, T is scalar modulo S. -/
private lemma scalar_modulo (T : V →ₗ[K] V) (S : Submodule K V)
    (h : ∀ x, T x ∈ S ⊔ K ∙ x) :
    ∃ a : K, LinearMap.range (T - a • LinearMap.id) ≤ S := by
  have hq : ∀ x, ∃ a : K, (S.mkQ ∘ₗ T) x = a • S.mkQ x := by
    intro x
    obtain ⟨y, hy, z, hz, he⟩ := mem_sup.mp (h x)
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    use a
    have hzero : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [LinearMap.comp_apply, ← he, map_add, map_smul, hzero, zero_add]
  obtain ⟨a, ha⟩ := common_scalar _ _ hq
  refine ⟨a, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← S.ker_mkQ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, sub_eq_zero]
  exact ha x

private def commonKer (C : Submodule K (V →ₗ[K] V)) : Submodule K V :=
  ⨅ B : C, LinearMap.ker B.val

private lemma mem_commonKer {C : Submodule K (V →ₗ[K] V)} {x : V} :
    x ∈ commonKer C ↔ ∀ B ∈ C, B x = 0 := by
  simp [commonKer, Submodule.mem_iInf, LinearMap.mem_ker]

variable [FiniteDimensional K V]

private lemma ann_bound (C : Submodule K (V →ₗ[K] V)) :
    finrank K C + finrank K V * finrank K (commonKer C) ≤ finrank K V * finrank K V := by
  let L := LinearMap.lcomp K V (commonKer C).subtype
  have hL : Function.Surjective L := fun f => LinearMap.exists_extend f
  have hk : C ≤ LinearMap.ker L := by
    intro B hB
    rw [LinearMap.mem_ker]
    ext x
    exact mem_commonKer.mp x.property B hB
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_linearMap, finrank_linearMap] at he
  rw [Nat.mul_comm (finrank K V) (finrank K (commonKer C))]
  have := Submodule.finrank_mono hk
  omega

/-- Charging a new evaluation to two independent common-kernel directions. -/
private lemma two_directions (T : V →ₗ[K] V) (C : Submodule K (V →ₗ[K] V))
    (hC : ∀ B ∈ C, ∀ y, B (T y) = T (B y))
    (x : V) (hx : T x ∉ commonKer C ⊔ K ∙ x) :
    ∃ C' : Submodule K (V →ₗ[K] V), C' ≤ C ∧
      finrank K C ≤ finrank K C' + finrank K V ∧
      finrank K (commonKer C) + 2 ≤ finrank K (commonKer C') := by
  let L : (V →ₗ[K] V) →ₗ[K] V := LinearMap.applyₗ x
  let C' := C ⊓ LinearMap.ker L
  have hTx : ∀ {B}, B ∈ C → B x = 0 → B (T x) = 0 := by
    intro B hB hBx
    rw [hC _ hB, hBx, map_zero]
  have hn : x ∉ commonKer C := by
    intro h
    apply hx
    apply (le_sup_left : commonKer C ≤ commonKer C ⊔ K ∙ x)
    exact mem_commonKer.mpr fun B hB => hTx hB (mem_commonKer.mp h B hB)
  have hmem : T x ∈ commonKer C' :=
    mem_commonKer.mpr fun _ hB => hTx hB.1 (LinearMap.mem_ker.mp hB.2)
  refine ⟨C', inf_le_left, ?_, ?_⟩
  · have ha := finrank_sup_add_finrank_inf_eq C (LinearMap.ker L)
    have hb := L.finrank_range_add_finrank_ker
    have hc := (C ⊔ LinearMap.ker L).finrank_le
    have hd := (LinearMap.range L).finrank_le
    unfold C'
    omega
  · have h1 : commonKer C < commonKer C ⊔ K ∙ x := by
      apply lt_of_le_not_ge le_sup_left
      intro h
      exact hn ((sup_le_iff.mp h).2 (mem_span_singleton_self x))
    have h2 : commonKer C ⊔ K ∙ x < commonKer C' := by
      apply lt_of_le_not_ge
      · apply sup_le
        · intro y hy
          exact mem_commonKer.mpr fun B hB => mem_commonKer.mp hy B hB.1
        · rw [span_singleton_le_iff_mem]
          exact mem_commonKer.mpr fun _ hB => LinearMap.mem_ker.mp hB.2
      · exact fun h => hx (h hmem)
    have := finrank_lt_finrank_of_lt h1
    have := finrank_lt_finrank_of_lt h2
    omega

private lemma centralizer_aux (T : V →ₗ[K] V) (j : ℕ)
    (hj : ∀ a : K, j ≤ finrank K (LinearMap.range (T - a • LinearMap.id)))
    (C : Submodule K (V →ₗ[K] V)) (hC : ∀ B ∈ C, ∀ y, B (T y) = T (B y)) :
    2 * finrank K C + finrank K V * (j + finrank K (commonKer C))
      ≤ 2 * (finrank K V * finrank K V) := by
  by_cases h : ∀ x, T x ∈ commonKer C ⊔ K ∙ x
  · obtain ⟨a, ha⟩ := scalar_modulo _ _ h
    have := Nat.mul_le_mul_left (finrank K V) ((hj a).trans (Submodule.finrank_mono ha))
    have := ann_bound C
    rw [Nat.mul_add]
    omega
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨C', hle, hb, hd⟩ := two_directions T C hC x hx
  have ih := centralizer_aux T j hj C' (fun B hB => hC _ (hle hB))
  have hm := Nat.mul_le_mul_left (finrank K V) hd
  rw [Nat.mul_add, Nat.mul_two] at hm
  rw [Nat.mul_add] at ih ⊢
  omega
termination_by finrank K V - finrank K (commonKer C)
decreasing_by
  have := (commonKer C').finrank_le
  omega

/-- For ground-field distance at least j the centralizer has codimension at
least dj/2. The argument works uniformly in the characteristic. -/
theorem centralizer_bound (T : V →ₗ[K] V) (j : ℕ)
    (hj : ∀ a : K, j ≤ finrank K (LinearMap.range (T - a • LinearMap.id)))
    (C : Submodule K (V →ₗ[K] V)) (hC : ∀ B ∈ C, ∀ y, B (T y) = T (B y)) :
    2 * finrank K C + finrank K V * j ≤ 2 * (finrank K V * finrank K V) := by
  have h := centralizer_aux T j hj C hC
  rw [Nat.mul_add] at h
  omega

end PersistentTrace.Counting
