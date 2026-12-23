module
public import Proof.FourierCalculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
A direct verifier for the sparse version of the dynamic rules. The
zeta transform proves uniqueness of the squarefree expansion over an
arbitrary field. The check itself visits only the listed supports and
their pairwise unions.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier.Squarefree
open MvPolynomial
open scoped Classical
universe u
variable {σ : Type} [Fintype σ] {F : Type u} [Field F]

def active (b : σ → Bool) := Finset.univ.filter fun i => b i

theorem active_of (s : Finset σ) : active (fun i => decide (i ∈ s)) = s := by
  ext i
  simp [active]

def zeta : (Finset σ → F) →ₗ[F] ((σ → Bool) → F) where
  toFun f b := ∑ s ∈ (active b).powerset, f s
  map_add' f g := by ext; simp [Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [Finset.mul_sum]

theorem zeta_injective :
    Function.Injective (zeta (σ := σ) (F := F)) := by
  intro f g h
  ext t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have he : (∑ s ∈ t.powerset, f s) = ∑ s ∈ t.powerset, g s := by
      simpa only [zeta, LinearMap.coe_mk, AddHom.coe_mk, active_of]
        using congrFun h (fun i => decide (i ∈ t))
    have ht : t ∈ t.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have hp : (∑ s ∈ t.powerset.erase t, f s) = ∑ s ∈ t.powerset.erase t, g s := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hs
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm, hne⟩)
    rw [← Finset.sum_erase_add _ _ ht, ← Finset.sum_erase_add _ g ht, hp] at he
    exact add_left_cancel he

/-- Every Boolean function has exactly one squarefree expansion. -/
theorem zeta_bijective :
    Function.Bijective (zeta (σ := σ) (F := F)) := by
  refine ⟨zeta_injective, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp zeta_injective
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_bool]

def term (s : Finset σ) (c : F) : Finset σ → F := fun t => if s = t then c else 0

lemma zeta_term (s : Finset σ) (c : F) (b : σ → Bool) :
    zeta (term s c) b = if s ⊆ active b then c else 0 := by
  simp [zeta, term]

lemma eval_term (m : σ →₀ ℕ) (c : F) (b : σ → Bool) :
    eval (bit F b) (monomial m c) = zeta (term m.support c) b := by
  rw [eval_monomial, Finsupp.prod, zeta_term]
  split
  · next h =>
    rw [Finset.prod_eq_one (fun i hi => by
      have he : b i = true := (Finset.mem_filter.mp (h hi)).2
      simp [bit, he]), mul_one]
  · next h =>
    obtain ⟨i, hi, hx⟩ := Finset.not_subset.mp h
    have he : b i ≠ true := fun e => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
    rw [Finset.prod_eq_zero hi (by
      simp [bit, he, Finsupp.mem_support_iff.mp hi]), mul_zero]

omit [Fintype σ] in
def normalize (P : MvPolynomial σ F) :=
  ∑ m ∈ P.support, term m.support (P.coeff m)

theorem normalize_eval (P : MvPolynomial σ F) (b : σ → Bool) :
    zeta (normalize P) b = eval (bit F b) P := by
  unfold normalize
  rw [map_sum, Finset.sum_apply]
  conv_rhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => (eval_term _ _ _).symm

theorem cube_iff (P Q : MvPolynomial σ F) :
    CubeEq P Q ↔ normalize P = normalize Q := by
  constructor
  · intro h
    apply zeta_injective
    ext b
    rw [normalize_eval, normalize_eval, h b]
  · intro h b
    rw [← normalize_eval, ← normalize_eval, h]

variable (P Q R : MvPolynomial σ F)

def keys := P.support.image Finsupp.support

def compareOn (s : Finset (Finset σ)) (c : Finset σ → F) :=
  ∀ t ∈ s ∪ keys R, c t = normalize R t

omit [Fintype σ] in
theorem normalize_out {s : Finset σ} (h : s ∉ keys P) : normalize P s = 0 := by
  rw [normalize, Finset.sum_apply]
  exact Finset.sum_eq_zero fun m hm =>
    ite_eq_right fun e => h (Finset.mem_image.mpr ⟨_,hm,e⟩)

theorem compare_iff (s : Finset (Finset σ)) (c : Finset σ → F)
    (h : ∀ t ∉ s, c t = 0) (e : ∀ b, zeta c b = eval (bit F b) P) :
    compareOn R s c ↔ CubeEq P R := by
  constructor
  · intro h₀
    have he : c = normalize R := by
      funext t
      by_cases ht : t ∈ s ∪ keys R
      · exact h₀ t ht
      rw [h _ (fun hm => ht (Finset.mem_union_left _ hm)),
        normalize_out _ (fun hm => ht (Finset.mem_union_right _ hm))]
    intro b
    rw [← e, he, normalize_eval]
  · intro he
    have hc : c = normalize R := zeta_injective (funext fun b =>
      (e b).trans ((he b).trans (normalize_eval _ _).symm))
    exact fun _ _ => congrFun hc _

theorem replacement : compareOn R (keys P) (normalize P) ↔ CubeEq P R :=
  compare_iff P R _ _ (fun _ => normalize_out P) (normalize_eval P)

theorem combination (a b : F) :
    compareOn R (keys P ∪ keys Q) (a • normalize P + b • normalize Q) ↔
    CubeEq (C a * P + C b * Q) R := by
  apply compare_iff
  · intro t ht
    have hp := normalize_out P (show t ∉ keys P from fun h => ht (Finset.mem_union_left _ h))
    have hq := normalize_out Q (show t ∉ keys Q from fun h => ht (Finset.mem_union_right _ h))
    simp [hp,hq]
  · intro x
    simp [normalize_eval]

def unions :=
  (P.support ×ˢ Q.support).image fun t => t.1.support ∪ t.2.support

def pairs :=
  ∑ m ∈ P.support, ∑ n ∈ Q.support,
    term (m.support ∪ n.support) (P.coeff m * Q.coeff n)

omit [Fintype σ] in
theorem pairs_out {s : Finset σ} (hs : s ∉ unions P Q) : pairs P Q s = 0 := by
  rw [pairs, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro n hn
  exact ite_eq_right fun e => hs (Finset.mem_image.mpr
    ⟨(m,n), Finset.mem_product.mpr ⟨hm,hn⟩, e⟩)

theorem pairs_value (b : σ → Bool) : zeta (pairs P Q) b = eval (bit F b) (P*Q) := by
  rw [map_mul, ← normalize_eval P, ← normalize_eval Q]
  simp only [pairs, normalize, map_sum, Finset.sum_apply, Finset.sum_mul_sum, zeta_term]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  simp only [Finset.union_subset_iff]
  split_ifs <;> simp_all

theorem product : compareOn R (unions P Q) (pairs P Q) ↔ CubeEq (P*Q) R :=
  compare_iff _ _ _ _ (fun _ => pairs_out P Q) (pairs_value P Q)

omit [Fintype σ] in
theorem sizes :
    (keys P ∪ keys R).card ≤ P.support.card + R.support.card ∧
    ((keys P ∪ keys Q) ∪ keys R).card ≤ P.support.card + Q.support.card + R.support.card ∧
    (unions P Q ∪ keys R).card ≤ P.support.card * Q.support.card + R.support.card := by
  have keybound (U : MvPolynomial σ F) : (keys U).card ≤ U.support.card :=
    Finset.card_image_le
  have h (U V : MvPolynomial σ F) : (keys U ∪ keys V).card ≤ U.support.card + V.support.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (keybound U) (keybound V))
  refine ⟨h _ _, (Finset.card_union_le _ _).trans (Nat.add_le_add (h P Q) (keybound R)),
    (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (keybound R))⟩
  exact Finset.card_image_le.trans (by rw [Finset.card_product])

end PersistentTrace.Fourier.Squarefree
