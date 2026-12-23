module
public import Proof.NativeBounds

@[expose] public section

/-! No colors or auxiliary bits are implicit in the literal input.
Over every field the Boolean solutions of the inputs are precisely
isomorphisms. In particular the row- and column-conflict rules prevent
a modular row sum from accepting more than one partner. -/
noncomputable section
namespace PersistentTrace.Native
set_option autoImplicit false
open Fourier MvPolynomial
open scoped Classical
universe u

variable {A B σ : Type} [Fintype A] [Fintype B] {F : Type u} [Field F]
    {extra : MvPolynomial (A × B) F → Prop}
    {a : A} {b : B} {s : (A × B) → Bool}

def Satisfies (ax : MvPolynomial σ F → Prop) (v : σ → Bool) : Prop :=
  ∀ P, ax P → eval (bit F v) P = 0

def matrix (f : A ≃ B) : (A × B) → Bool :=
  fun x => decide (f x.1 = x.2)

omit [Fintype A] [Fintype B] in
theorem matrix_bit (f : A ≃ B) (x : A × B) :
    bit F (matrix f) x = if f x.1 = x.2 then 1 else 0 := by simp [bit,matrix]

omit [Fintype A] [Fintype B] in
theorem bit_value (x : A × B) : bit F s x = 1 ↔ s x = true := by
  cases e : s x <;> simp [bit,e]

theorem row_exists (h : Satisfies (Input extra) s) (a : A) : ∃ b, s (a,b) = true := by
  by_contra! hn
  have u := h _ (.row a)
  simp [bit,hn] at u

theorem column_exists (h : Satisfies (Input extra) s) (b : B) : ∃ a, s (a,b) = true := by
  by_contra! hn
  have u := h _ (.column b)
  simp [bit,hn] at u

theorem row_unique (h : Satisfies (Input extra) s) {b c : B}
    (hb : s (a,b) = true) (hc : s (a,c) = true) : b = c := by
  by_contra ne
  have u := h _ (.rowConflict a ne)
  simp [bit,hb,hc] at u

theorem column_unique (h : Satisfies (Input extra) s) {a c : A}
    (ha : s (a,b) = true) (hc : s (c,b) = true) : a = c := by
  by_contra ne
  have u := h _ (.columnConflict b ne)
  simp [bit,ha,hc] at u

theorem permutation_of (h : Satisfies (Input extra) s) : ∃ f : A ≃ B, s = matrix f := by
  choose f hf using row_exists h
  have hi : Function.Injective f := by
    intro a c he
    exact column_unique h (hf a) (he.symm ▸ hf c)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := column_exists h b
    exact ⟨a,row_unique h (hf a) ha⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩, ?_⟩
  funext x
  change s x = decide (f x.1 = x.2)
  rcases x with ⟨a,b⟩
  by_cases hb : f a = b
  · subst b
    simp [hf]
  · have he : s (a,b) ≠ true := fun u => hb (row_unique h (hf a) u)
    simp [hb,he]

theorem permutation_ok (f : A ≃ B)
    (hex : ∀ P, extra P → eval (bit F (matrix f)) P = 0) :
    Satisfies (Input extra) (matrix f) := by
  intro P h
  cases h with
  | boolean i =>
    cases e : matrix f i <;> simp [bit,e]
  | row a => simp [matrix_bit]
  | column b =>
    simp only [map_sub,map_sum,eval_X,matrix_bit,map_one,← f.eq_symm_apply]
    simp
  | @rowConflict a b c ne =>
    by_cases he : f a = b
    · simp [matrix_bit,he,ne]
    · simp [matrix_bit,he]
  | @columnConflict b a c ne =>
    by_cases he : f a = b
    · have hc : f c ≠ b := fun hc => ne (f.injective (he.trans hc.symm))
      simp [matrix_bit,hc]
    · simp [matrix_bit,he]
  | forbidden hp => exact hex _ hp

theorem table_solutions [Group A] [Group B] :
    Satisfies (Tables A B F) s ↔ ∃ f : A ≃* B, s = matrix f.toEquiv := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := permutation_of h
    have hm (a b : A) : f (a*b) = f a*f b := by
      by_contra hn
      have ha := h _ (.forbidden ⟨(a,f a),(b,f b),(a*b,f (a*b)),fun e => hn (e.mp rfl).symm,rfl⟩)
      simp [matrix_bit] at ha
    exact ⟨⟨f,hm⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    apply permutation_ok
    rintro _ ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,hne,rfl⟩
    simp only [map_mul,eval_X,matrix_bit]
    by_cases ha : f a = x
    · subst x
      by_cases hb : f b = y
      · subst y
        have hc : f c ≠ z := by
          rintro rfl
          exact hne (by rw [← f.injective.eq_iff, map_mul])
        simp [hc]
      · simp [hb]
    · simp [ha]

theorem graph_solutions (G : SimpleGraph A) (H : SimpleGraph B) :
    Satisfies (Graphs G H F) s ↔ ∃ f : G ≃g H, s = matrix f.toEquiv := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := permutation_of h
    have he {a b : A} : H.Adj (f a) (f b) ↔ G.Adj a b := by
      by_contra hn
      have ha := h _ (.forbidden ⟨(a,f a),(b,f b),fun e => hn e.symm,rfl⟩)
      simp [matrix_bit] at ha
    exact ⟨⟨f,he⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    apply permutation_ok
    rintro _ ⟨⟨a,x⟩,⟨b,y⟩,hne,rfl⟩
    simp only [map_mul,eval_X,matrix_bit]
    by_cases ha : f a = x
    · subst x
      have hb : f b ≠ y := by
        rintro rfl
        exact hne f.map_rel_iff.symm
      simp [hb]
    · simp [ha]

/-- The polynomial equations already force the Boolean cube over every
field; restricting the semantics to bits loses no solutions. -/
theorem boolean_iff (v : A × B → F) :
    (∀ P, Input extra P → eval v P = 0) ↔
      ∃ s, v = bit F s ∧ Satisfies (Input extra) s := by
  constructor
  · intro h
    let s : A × B → Bool := fun i => decide (v i = 1)
    have e : v = bit F s := by
      funext i
      have u := h _ (.boolean i)
      rw [map_sub,map_mul,eval_X,← mul_sub_one,mul_eq_zero,sub_eq_zero] at u
      rcases u with u|u <;> simp [bit,s,u]
    exact ⟨s,e,by unfold Satisfies; rw [← e]; exact h⟩
  · rintro ⟨s,rfl,hs⟩
    exact hs

variable {ax ok mult : MvPolynomial σ F → Prop} {v : σ → Bool}
    {P : MvPolynomial σ F}

theorem consequence (h : Calculus ax ok mult CubeEq P) (hs : Satisfies ax v) :
    eval (bit F v) P = 0 := by
  induction h with
  | ax ha _ => exact hs _ ha
  | lin _ _ _ _ he _ ih jh => rw [← he v]; simp [ih,jh]
  | replace _ he _ ih => rw [← he v]; exact ih
  | mul _ _ he _ ih => rw [← he v]; simp [ih]

theorem refutation (h : Calculus ax ok mult CubeEq 1) : ¬ ∃ v, Satisfies ax v := by
  rintro ⟨_,hs⟩
  exact one_ne_zero ((map_one _).symm.trans (consequence h hs))

theorem ordinary (h : PC ax ok 1) : ¬ ∃ v, Satisfies ax v := refutation h.toBoolean

theorem real_refutation {ax : MvPolynomial σ ℝ → Prop} (c : SOS ax) :
    ¬ ∃ v, Satisfies ax v := by
  rintro ⟨v,hv⟩
  let e := eval (bit ℝ v)
  have h : 0 ≤ ∑ i, e (c.base i * c.base i) := by
    apply Finset.sum_nonneg
    intro i _
    rw [map_mul]
    exact mul_self_nonneg _
  have he := congrArg e c.identity
  simp only [map_neg,map_one,map_add,map_sum,Finset.sum_eq_zero (fun j _ =>
    show e (c.mult j * c.used j) = 0 by rw [map_mul,show e (c.used j) = 0 from hv _ (c.ax j),mul_zero]),
    add_zero] at he
  rw [← he] at h
  exact (not_le.mpr (neg_neg_of_pos zero_lt_one)) h

section Programs
open RO
variable {K X : Type} [Field K] {C : RO.System X K} {t : X → Bool}
    {l : List (Fn X K)}

theorem script (hs : ∀ f, C.ax f → f t = 0) (h : C.Script l) :
    ∀ f ∈ l, f t = 0 := by
  induction h with
  | nil => simp
  | @cons l f _ _ r ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · cases r with
      | ax h _ => exact hs _ h
      | add a b _ => rw [Pi.add_apply, ih _ (List.mem_toFinset.mp a), ih _ (List.mem_toFinset.mp b), add_zero]
      | sub a b _ => rw [Pi.sub_apply, ih _ (List.mem_toFinset.mp a), ih _ (List.mem_toFinset.mp b), sub_zero]
      | mul a _ _ => rw [Pi.mul_apply, ih _ (List.mem_toFinset.mp a), zero_mul]
    · exact ih g hg

variable [Nonempty A] [Nonempty B] {E : MvPolynomial (A × B) K → Prop}
    {w : ℕ} {hw : 1 ≤ w} {o : RO.Order (A × B)}

theorem script_refutes {l : List (Fn (A × B) K)}
    (h : (program o w hw E).Script (1::l)) : ¬ ∃ s, Satisfies (Input E) s := by
  rintro ⟨s,hs⟩
  have ha : ∀ f, (program o w hw E).ax f → f s = 0 := by
    rintro _ ⟨P,hP,rfl⟩
    exact hs _ hP
  exact one_ne_zero (script ha h 1 List.mem_cons_self)
end Programs
end PersistentTrace.Native
