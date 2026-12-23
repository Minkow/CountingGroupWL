module
public import Proof.MomentCondition
public import Proof.FourierGenerators

@[expose] public section

/-! Conditioning and propagation for actual uncolored table axioms.
Generator images of positive weight are forced in the conditional
functional. Triple and collision tests propagate determinism. -/
noncomputable section
namespace PersistentTrace.Moments
open Native Tests Fourier MvPolynomial
set_option autoImplicit false
open scoped Classical

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {D : ℕ}
    (f : Pseudo (Tables G H ℝ) D) {S : Finset (G × H)}

theorem assignment_weight (hS : S.card ≤ D) : 0 ≤ f.E (assignPoly ℝ S) := by
  have h := assign_degree ℝ S
  rw [assign_monomial,bound_one] at h
  rw [assign_monomial]
  exact f.weight_nonneg Input.boolean _ (h.trans hS)

theorem split_row (a : G) (P : MvPolynomial (G × H) ℝ) (hP : P.totalDegree + 1 ≤ 2*D) :
    (∑ b : H, f.E (P * X (a,b))) = f.E P := by
  have e := f.vanishes P _ (.row a)
    ((Nat.add_le_add_left (degree_sum_sub_one _) _).trans hP)
  rwa [mul_sub,mul_one,Finset.mul_sum,map_sub,map_sum,sub_eq_zero] at e

/-- Successive row sums choose one positive-weight assignment. -/
theorem choose_images (T : Finset G) (ht : T.card ≤ D) :
    ∃ S : Finset (G × H), S.card ≤ T.card ∧ S.image Prod.fst = T ∧
      0 < f.E (assignPoly ℝ S) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [f.unit]⟩
  | @insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx] at ht ⊢
    obtain ⟨S,hs,hS,hp⟩ := ih (by omega)
    have ne (b : H) : (x,b) ∉ S := fun h => hx (hS ▸ Finset.mem_image_of_mem Prod.fst h)
    have hb : 0 < ∑ b, f.E (assignPoly ℝ S * X (x,b)) := by
      rw [split_row f x _ (by have := assign_degree ℝ S; omega)]
      exact hp
    have hbb : ∃ b : H, 0 < f.E (assignPoly ℝ S * X (x,b)) := by
      by_contra! h
      exact hb.not_ge (Finset.sum_nonpos (fun b _ => h b))
    obtain ⟨b,hba⟩ := hbb
    refine ⟨insert (x,b) S, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
    · rw [Finset.image_insert,hS]
    · rwa [assign_insert _ _ _ (ne b),mul_comm]

include f in
theorem conditional (T : Finset G) (ht : T.card+3 ≤ D) :
    ∃ g : Pseudo (Tables G H ℝ) 3, ∀ x ∈ T, ∃ y, g.E (X (x,y)) = 1 := by
  obtain ⟨S,hs,hS,hp⟩ := choose_images f T (by omega)
  have h := assign_degree ℝ S
  rw [assign_monomial,bound_one] at h
  rw [assign_monomial] at hp
  refine ⟨f.condition Input.boolean (exponent S) (by omega) hp, ?_⟩
  intro x hx
  rw [← hS] at hx
  obtain ⟨⟨x,y⟩,hi,rfl⟩ := Finset.mem_image.mp hx
  let i : G × H := (x,y)
  let M := assignPoly ℝ (S.erase i)
  have e : monomial (exponent S) (1 : ℝ) = M * X i := by
    rw [← assign_monomial,mul_comm,← assign_insert ℝ i _ (Finset.notMem_erase _ _),
      Finset.insert_erase hi]
  have hd : M.totalDegree + 2 ≤ 2*D := by
    have hl := (assign_degree ℝ (S.erase i)).trans Finset.card_erase_le
    unfold M; omega
  refine ⟨y,?_⟩
  change (f.E (monomial (exponent S) 1))⁻¹ * f.E (monomial (exponent S) 1 * X i) = 1
  rw [e, f.cancel Input.boolean _ hd, ← e, inv_mul_cancel₀ hp.ne']

section Propagate
variable (g : Pseudo (Tables G H ℝ) 3)

def Pin (a : G) (b : H) : Prop := g.E (X (a,b)) = 1

theorem row (a : G) (b : H) (h : ∀ w, w ≠ b → g.E (X (a,w)) = 0) : Pin g a b := by
  have u := split_row g a 1 (by simp)
  simp only [one_mul,g.unit] at u
  rw [Finset.sum_eq_single b (fun w _ hw => h w hw) (by simp)] at u
  exact u

theorem triple (i j k : G × H) (h : ¬ (i.1*j.1 = k.1 ↔ i.2*j.2 = k.2)) :
    g.E (X i * X j * X k) = 0 := by
  apply g.input (.forbidden ⟨i,j,k,h,rfl⟩)
  have hu := totalDegree_mul (X i : MvPolynomial (G × H) ℝ) (X j)
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_X] at hu ⊢
  omega

theorem drop_two (i j k : G × H) (hi : g.E (X i) = 1) (hj : g.E (X j) = 1) :
    g.E (X i * X j * X k) = g.E (X k) := by
  rw [mul_assoc,g.drop Input.boolean i hi (by decide)
    ((totalDegree_mul _ _).trans (by simp)),g.drop Input.boolean j hj (by decide) (by simp)]

theorem identity : Pin g 1 1 := by
  apply row
  intro w hw
  let i := ((1:G),w)
  have a := triple g i i i (fun h => hw (mul_left_cancel
    (show w*w=w*1 by rw [mul_one]; exact h.mp (one_mul _))))
  rw [g.cancel Input.boolean i (by simp)] at a
  have h := g.cancel Input.boolean (P := 1) i (by simp)
  simp only [one_mul] at h
  exact h.symm.trans a

theorem Pin.product {a b : G} {x y : H} (ha : Pin g a x) (hb : Pin g b y) :
    Pin g (a*b) (x*y) := by
  apply row
  intro z hz
  have h := triple g (a,x) (b,y) (a*b,z) (fun t => hz (t.mp rfl).symm)
  exact (drop_two g (a,x) (b,y) _ ha hb).symm.trans h

theorem Pin.inverse {a : G} {x : H} (ha : Pin g a x) : Pin g a⁻¹ x⁻¹ := by
  apply row
  intro y hy
  have u := triple g (a,x) (a⁻¹,y) (1,1)
    (fun t => hy (mul_left_cancel (show x*y=x*x⁻¹ by rw [mul_inv_cancel]; exact t.mp (mul_inv_cancel _))))
  rw [mul_right_comm] at u
  exact (drop_two g (a,x) (1,1) _ ha (identity g)).symm.trans u

theorem distinct (i j : G × H) (hi : g.E (X i) = 1) (hj : g.E (X j) = 1)
    (h : Tables G H ℝ (X i * X j)) : False := by
  have u := g.input h ((totalDegree_mul _ _).trans (by simp))
  rw [g.drop Input.boolean i hi (by decide) (by simp),hj] at u
  exact one_ne_zero u

theorem Pin.unique {a : G} {x y : H} (ha : Pin g a x) (hb : Pin g a y) : x = y :=
  by_contra fun h => distinct g (a,x) (a,y) ha hb (.rowConflict _ h)

theorem Pin.injective {a b : G} {x : H} (ha : Pin g a x) (hb : Pin g b x) : a = b :=
  by_contra fun h => distinct g (a,x) (b,x) ha hb (.columnConflict _ h)

theorem propagate (T : Finset G) (ht : Subgroup.closure (T : Set G) = ⊤)
    (h : ∀ x ∈ T, ∃ y, Pin g x y) (hc : Fintype.card G = Fintype.card H) :
    Nonempty (G ≃* H) := by
  have u (x : G) : ∃ y, Pin g x y := by
    have hm : x ∈ Subgroup.closure (T : Set G) := ht.symm ▸ Subgroup.mem_top _
    induction hm using Subgroup.closure_induction with
    | mem a ha => exact h a ha
    | one => exact ⟨1,identity g⟩
    | mul _ _ _ _ ia ib =>
      obtain ⟨a,h₁⟩ := ia
      obtain ⟨b,h₂⟩ := ib
      exact ⟨a*b, Pin.product g h₁ h₂⟩
    | inv _ _ ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨b⁻¹,Pin.inverse g hb⟩
  choose θ hθ using u
  have hi : Function.Injective θ := by
    intro a b hab
    exact Pin.injective g (hθ a) (hab.symm ▸ hθ b)
  let F : G →* H := MonoidHom.mk' θ (fun a b => Pin.unique g (hθ _) (Pin.product g (hθ a) (hθ b)))
  exact ⟨MulEquiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩)⟩
end Propagate

/-- Independent verification of the appendix upper bound through duality
and conditioning. The input is the literal product axiom set, including
the cases where some of the three factors coincide. -/
theorem real_upper (hc : Fintype.card G = Fintype.card H) (hn : IsEmpty (G ≃* H)) :
    let d := Nat.clog 2 (Fintype.card G) + 3
    ∃ c : SOS (Tables G H ℝ), c.DegreeLE (2*d) ∧
      c.Charges (monomials (G × H) (2*d)) := by
  let d := Nat.clog 2 (Fintype.card G) + 3
  suffices h : ∃ c : SOS (Tables G H ℝ), c.DegreeLE (2*d) by
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hc,SOS.monomial_bound hc⟩
  by_contra h
  obtain ⟨f⟩ := (duality Input.boolean).mp h
  obtain ⟨T,hT,ht⟩ := small_generators G
  obtain ⟨g,hg⟩ := conditional f T (Nat.add_le_add_right hT 3)
  obtain ⟨e⟩ := propagate g T ht hg hc
  exact hn.false e

end PersistentTrace.Moments
