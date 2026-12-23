module
public import Proof.PortDiffModel
public import Proof.PortPCForms

@[expose] public section

/-! Ordinary PC for two-row comparisons. A missing row is completed
before the coefficient is tested. Thus with a guard of degree t, the
degree is t+2 even when both queried rows are already present. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open MvPolynomial Fourier Tests Module
open scoped Classical
universe u

variable {K G H U V I : Type} {F : Type u} [Field K] [Field F]
    [Fintype U] [Fintype V] (σ : K →+* F)

/-- Realize residue rows over any extension of the coefficient field. -/
def poly : LinearRow K (U × V) →+ MvPolynomial (U × V) F where
  toFun r := form id fun i => σ (r (Pi.single i (1 : K)))
  map_zero' := by simp [form]
  map_add' r s := by simp [form, add_mul, Finset.sum_add_distrib]

theorem poly_scale (r : LinearRow K (U × V)) (a : K) :
    poly σ (a • r) = C (σ a) * poly σ r := by
  simp [poly, form, Finset.mul_sum, mul_assoc]

theorem poly_proj (x : U × V) :
    poly σ (LinearMap.proj x) = (X x : MvPolynomial (U × V) F) := by
  change form id _ = _
  rw [form, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]

theorem poly_linear [Fintype H] (idx : G × H → U × V) (a : G) (w : H → K) :
    poly σ (linear idx a w) = form (fun b => idx (a,b)) (σ ∘ w) := by
  rw [linear, map_sum]
  simp only [poly_scale, poly_proj, form, Function.comp_apply]

theorem poly_degree (r : LinearRow K (U × V)) : (poly σ r).totalDegree ≤ 1 :=
  degree_form id _

variable {D : ℕ} {bad : Finset (U × V) → Prop} {g : Finset (U × V)}

theorem pc_insert {x : U × V} (hd : g.card + 1 ≤ D)
    (h : Derive bad D (assignPoly F (insert x g))) :
    Derive bad D (assignPoly F g * X x) := by
  by_cases hx : x ∈ g
  · rw [Finset.insert_eq_of_mem hx] at h
    exact h.times_right _ ((Nat.succ_le_succ (assign_degree F g)).trans hd)
  · rwa [mul_comm, ← assign_insert F x g hx]

theorem pc_insert_two {x y : U × V} (hd : g.card + 2 ≤ D)
    (h : Derive bad D (assignPoly F (insert y (insert x g)))) :
    Derive bad D (assignPoly F g * X x * X y) := by
  have h₁ := pc_insert ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans hd) h
  by_cases hx : x ∈ g
  · rw [Finset.insert_eq_of_mem hx] at h₁
    rw [mul_right_comm]
    exact h₁.times_right _ ((Nat.succ_le_succ ((degree_times_X _ _).trans
      (Nat.succ_le_succ (assign_degree F g)))).trans hd)
  · rw [assign_insert F x g hx, mul_comm (X x)] at h₁
    exact h₁

variable [Fintype I]

theorem complete_row (q : I → U × V)
    (hr : Derive bad D ((∑ i, (X (q i) : MvPolynomial (U × V) F)) - 1))
    (hd : g.card + 2 ≤ D) {J : Type} [Fintype J] (q' : J → U × V) (c : J → F) :
    Derive bad D (assignPoly F g * form q' c * (∑ i, X (q i)) - assignPoly F g * form q' c) := by
  let T : MvPolynomial (U × V) F := (∑ i, X (q i)) - 1
  have ht : T.totalDegree ≤ 1 := degree_sum_sub_one _
  have h₁ := (totalDegree_mul (assignPoly F g) T).trans
    (Nat.add_le_add (assign_degree F g) ht)
  have h := (hr.times_assignment g ((Nat.add_le_add_left ht _).trans (by omega))).times_form
    q' c ((Nat.succ_le_succ h₁).trans hd)
  convert h using 1
  ring

omit [Fintype U] [Fintype V] in
private theorem expand_pair (P : MvPolynomial (U × V) F)
    (q t : I → U × V) (a b : I → F) :
    P * form q a * (∑ j, X (t j)) - P * (∑ i, X (q i)) * form t b =
    ∑ i, ∑ j, C (a i - b j) * (P * X (q i) * X (t j)) := by
  unfold form
  rw [Finset.mul_sum _ _ P, Finset.sum_mul_sum, Finset.mul_sum _ _ P, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub]
  ring

theorem pc_pair (q t : I → U × V) (a b : I → F)
    (hq : Derive bad D ((∑ i, (X (q i) : MvPolynomial (U × V) F)) - 1))
    (ht : Derive bad D ((∑ i, (X (t i) : MvPolynomial (U × V) F)) - 1))
    (hd : g.card + 2 ≤ D)
    (he : ∀ i j, a i ≠ b j → Derive bad D (assignPoly F (insert (t j) (insert (q i) g)))) :
    Derive bad D (assignPoly F g * (form q a - form t b)) := by
  have h : Derive bad D (assignPoly F g * form q a * (∑ j, X (t j)) -
      assignPoly F g * (∑ i, X (q i)) * form t b) := by
    rw [expand_pair]
    apply Derive.sum _ hq.zero
    intro i _
    apply Derive.sum _ ht.zero
    intro j _
    by_cases hij : a i = b j
    · rw [hij, sub_self, map_zero, zero_mul]
      exact ht.zero
    exact (pc_insert_two hd (he i j hij)).scale _
  convert (h.sub (complete_row t ht hd q a)).add (complete_row q hq hd t b) using 1
  ring

end PersistentTrace.Differences
