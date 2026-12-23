module
public import Proof.GroupInvariant

@[expose] public section

/-!
# Finite linear systems for the one-table test

There are two stages. Each direction is recovered as the kernel of
at most m² + m scalar equations on m entries. Endomorphisms satisfy
one block of linear equations for each numbered space, one for the
label direction, and one or two further blocks. The final comparison
is an ordinary rank comparison with at most (a₀ + 3)m² rows.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Module
open scoped Classical
variable {K G I X : Type} [Field K] [Group G] [AddCommGroup X] [Module K X]

section Scalars
variable (K : Type) [Field K]
def coeffMatrix (D : G → Prop) : (G → K) →ₗ[K] ((G × G → K) × (G → K)) where
  toFun v := (fun a => v (a.1*a.2) - (v a.1 + v a.2), fun a => if D a then v a else 0)
  map_add' v w := by
    apply Prod.ext
    · funext a
      simp
      abel
    · funext a
      by_cases h : D a <;> simp [h]
  map_smul' r v := by
    apply Prod.ext
    · funext a
      simp [mul_add, mul_sub]
    · funext a
      by_cases h : D a <;> simp [h]

theorem ker_coeffMatrix (D : G → Prop) : (coeffMatrix K D).ker = coeff K D := by
  ext v
  rw [LinearMap.mem_ker, Prod.ext_iff]
  simp only [coeffMatrix, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.forall, sub_eq_zero]
  simp [coeff]

omit [Group G] in
theorem coeff_equation_count [Fintype G] :
    finrank K ((G × G → K) × (G → K)) = Fintype.card G ^ 2 + Fintype.card G := by
  rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_prod, pow_two]
end Scalars

abbrev Equations (U W : Submodule K X) := U →ₗ[K] (X ⧸ W)

def testMap (U W : Submodule K X) : End K X →ₗ[K] Equations U W where
  toFun g := W.mkQ ∘ₗ g ∘ₗ U.subtype
  map_add' g h := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' a g := by
    apply LinearMap.ext
    intro x
    simp

theorem testMap_zero (U W : Submodule K X) (g : End K X) :
    testMap U W g = 0 ↔ ∀ x ∈ U, g x ∈ W := by
  rw [LinearMap.ext_iff]
  simp only [testMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero, Subtype.forall]

variable (U : I → Submodule K X) (S : Submodule K X) (q t : I)
abbrev BaseRows :=
  (∀ i, Equations (U i) (U i)) × Equations S S × Equations (U q) ⊥

def base : End K X →ₗ[K] BaseRows U S q :=
  (LinearMap.pi fun i => testMap (U i) (U i)).prod
    ((testMap S S).prod (testMap (U q) ⊥))

def augmented := (base U S q).prod (testMap (U t) (U q))

theorem ker_base : (base U S q).ker = large U S q := by
  ext g
  change g ∈ (base U S q).ker ↔
    (∀ i, ∀ x ∈ U i, g x ∈ U i) ∧ (∀ x ∈ S, g x ∈ S) ∧ (∀ x ∈ U q, g x = 0)
  rw [LinearMap.mem_ker]
  simp only [base, LinearMap.prod_apply, Function.prod, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    funext_iff, LinearMap.pi_apply, Pi.zero_apply, testMap_zero, Submodule.mem_bot]

theorem ker_augmented : (augmented U S q t).ker = small U S q t := by
  rw [augmented, LinearMap.ker_prod, ker_base]
  ext g
  rw [Submodule.mem_inf, LinearMap.mem_ker, testMap_zero]
  rfl

section Finite
variable [FiniteDimensional K X]

def matrixOf {Y : Type} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) :
    Matrix (Fin (finrank K Y)) (Fin (finrank K X)) K :=
  LinearMap.toMatrix (finBasis K X) (finBasis K Y) f

theorem matrix_rank {Y : Type} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) : (matrixOf f).rank = finrank K f.range := by
  rw [matrixOf, Matrix.rank_eq_finrank_range_toLin _ (finBasis K Y) (finBasis K X),
    Matrix.toLin_toMatrix]

theorem block_bound (P Q : Submodule K X) : finrank K (Equations P Q) ≤ finrank K X ^ 2 := by
  unfold Equations
  rw [Module.finrank_linearMap, pow_two]
  exact Nat.mul_le_mul P.finrank_le Q.finrank_quotient_le

variable [Fintype I]
theorem gap_ranks : gap U S q t ↔
    (matrixOf (base U S q)).rank < (matrixOf (augmented U S q t)).rank := by
  have h₁ := (base U S q).finrank_range_add_finrank_ker
  have h₂ := (augmented U S q t).finrank_range_add_finrank_ker
  rw [ker_base] at h₁
  rw [ker_augmented] at h₂
  rw [gap, matrix_rank, matrix_rank]
  omega

theorem row_bounds :
    finrank K (BaseRows U S q) ≤ (Fintype.card I + 2) * finrank K X ^ 2 ∧
    finrank K (BaseRows U S q × Equations (U t) (U q)) ≤
      (Fintype.card I + 3) * finrank K X ^ 2 := by
  have h : finrank K (∀ i, Equations (U i) (U i)) ≤ Fintype.card I * finrank K X ^ 2 := by
    rw [finrank_pi_fintype]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => block_bound (U i) (U i))).trans
      (by rw [Finset.card_univ, smul_eq_mul])
  have a := block_bound S S
  have b := block_bound (U q) (⊥ : Submodule K X)
  have c := block_bound (U t) (U q)
  have e : finrank K (BaseRows U S q) ≤ (Fintype.card I + 2) * finrank K X ^ 2 := by
    unfold BaseRows
    rw [finrank_prod, finrank_prod, add_mul]
    omega
  refine ⟨e, ?_⟩
  rw [finrank_prod, add_mul]
  rw [add_mul] at e
  omega
end Finite
end PersistentTrace.Encoding.Recognition
