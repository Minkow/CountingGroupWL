module
public import Proof.PortPCScript

@[expose] public section

/-! Compression of arbitrary degree-bounded PC derivations.

The state consists of a script and an independent set of already derived
lines. If the requested conclusion is outside their span, a traversal of
the original derivation finds either a new axiom or one multiplication
whose premise is in the span and whose result is outside. The premise
is then reconstructed by binary linear combinations. -/

noncomputable section
namespace PersistentTrace.Fourier.PC
set_option autoImplicit false
open MvPolynomial Module
open scoped Classical
universe u
variable {F : Type u} [Field F] {σ : Type}
    {Ax : MvPolynomial σ F → Prop} {D : ℕ}
    {P Q : MvPolynomial σ F} {l : List (MvPolynomial σ F)}
    {s : Finset (MvPolynomial σ F)}

theorem start (h : PC Ax (Degree D) P) :
    ∃ A : MvPolynomial σ F, Script Ax D [A] := by
  induction h with
  | ax ha hd => exact ⟨_,.cons .nil (.ax ha hd)⟩
  | lin _ _ _ _ _ _ ih _ | replace _ _ _ ih | mul _ _ _ _ ih => exact ih

theorem progress (h : PC Ax (Degree D) P) (hl : Script Ax D l) (h₀ : Q ∈ l)
    (hs : ∀ x ∈ s, x ∈ l)
    (hn : P ∉ Submodule.span F (s : Set (MvPolynomial σ F))) :
    ∃ R, R ∉ Submodule.span F (s : Set (MvPolynomial σ F)) ∧
      Extend Ax D l (s.card+2) R := by
  let W := Submodule.span F (s : Set (MvPolynomial σ F))
  induction h with
  | ax ha hd =>
    exact ⟨_,hn,l,.cons hl (.ax ha hd),List.Subset.refl _,by rw [List.length_cons]; omega⟩
  | @lin A B R a b _ _ he _ ia ib =>
    by_cases ha : A ∈ W
    · by_cases hb : B ∈ W
      · exfalso
        apply hn
        rw [← he, ← smul_eq_C_mul, ← smul_eq_C_mul]
        exact W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)
      · exact ib hb
    exact ia ha
  | replace _ he _ ih => exact ih (he.symm ▸ hn)
  | @mul A B R _ hB he hd ih =>
    by_cases ha : A ∈ W
    · obtain ⟨x,rfl⟩ := hB
      subst R
      obtain ⟨t,ht,hsub,hk⟩ := extend_span hl h₀ hs ha
      refine ⟨_,hn,A::t,.cons ht (.mul x List.mem_cons_self hd),
        fun _ hi => List.mem_cons_of_mem _ (hsub hi), ?_⟩
      simpa [Nat.add_assoc] using Nat.succ_le_succ hk
    exact ih ha

theorem enlarge (hi : LinearIndepOn F id (s : Set (MvPolynomial σ F)))
    (hn : P ∉ Submodule.span F (s : Set (MvPolynomial σ F))) :
    LinearIndepOn F id (↑(insert P s) : Set (MvPolynomial σ F)) := by
  rw [Finset.coe_insert]
  exact hi.insert (by simpa)

variable [Fintype σ]

private def generators (σ : Type) [Fintype σ] (F : Type u) [Field F] (D : ℕ) :
    Finset (MvPolynomial σ F) :=
  (monomials σ D).image (fun m => monomial m 1)

private theorem mem_generators (hp : Degree D P) :
    P ∈ Submodule.span F (generators σ F D : Set (MvPolynomial σ F)) := by
  let W := Submodule.span F (generators σ F D : Set (MvPolynomial σ F))
  rw [as_sum P]
  apply W.sum_mem
  intro m hm
  have h₁ : monomial m 1 ∈ W := Submodule.subset_span
    (Finset.mem_image.mpr ⟨m,charged_of_degree hp hm,rfl⟩)
  simpa only [smul_monomial, smul_eq_mul, mul_one] using W.smul_mem (P.coeff m) h₁

theorem independent_bound (hl : Script Ax D l) (hs : ∀ x ∈ s, x ∈ l)
    (hi : LinearIndepOn F id (s : Set (MvPolynomial σ F))) :
    s.card ≤ (Fintype.card σ+1)^D := by
  let R := generators σ F D
  let W := Submodule.span F (R : Set (MvPolynomial σ F))
  let v : s → W := fun a => ⟨a.val,mem_generators (hl.degree (hs a.val a.property))⟩
  have ind : LinearIndependent F v := LinearIndependent.of_comp W.subtype hi
  have h₁ := ind.fintype_card_le_finrank
  rw [Fintype.card_coe] at h₁
  have h₂ : finrank F W ≤ R.card := by
    simpa [W] using (finrank_span_le_card (R := F) (R : Set (MvPolynomial σ F)))
  exact h₁.trans (h₂.trans (Finset.card_image_le.trans (monomials_card σ D)))

/-- A uniform quadratic bound in the number of padded monomial words. -/
def budget (n D : ℕ) : ℕ :=
  let N := (n+1)^D
  1 + N * (N + 2) + (N + 1)

/-- A derivation implies an actual, polynomial-length ordinary PC script
for fixed D. The requested polynomial is the last chronological line. -/
theorem compress (h : PC Ax (Degree D) P) :
    ∃ t, Script Ax D (P :: t) ∧ (P :: t).length ≤ budget (Fintype.card σ) D := by
  let N := (Fintype.card σ + 1)^D
  obtain ⟨A,hA⟩ := start h
  suffices aux : ∀ r : ℕ, ∀ s : Finset (MvPolynomial σ F), ∀ l : List (MvPolynomial σ F),
      Script Ax D l → A ∈ l → (∀ x ∈ s, x ∈ l) →
      LinearIndepOn F id (s : Set (MvPolynomial σ F)) →
      l.length ≤ 1 + s.card * (N + 2) → N < s.card + r →
      ∃ t, Script Ax D (P :: t) ∧ (P :: t).length ≤ budget (Fintype.card σ) D from
    aux (N+1) ∅ [A] hA List.mem_cons_self (by simp)
      (by simp)
      (by simp) (by simp)
  intro r
  induction r with
  | zero =>
    intro s l hl _ hs hi _ hn
    have hb : s.card ≤ N := independent_bound hl hs hi
    omega
  | succ r ih =>
    intro s l hl ha hs hi hk hn
    have hb : s.card ≤ N := independent_bound hl hs hi
    by_cases hp : P ∈ Submodule.span F (s : Set (MvPolynomial σ F))
    · obtain ⟨t,ht,_,htk⟩ := extend_span hl ha hs hp
      refine ⟨t,ht,htk.trans ?_⟩
      exact Nat.add_le_add
        (hk.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _))
        (Nat.succ_le_succ hb)
    obtain ⟨Q,hq,t,ht,hsub,htk⟩ := progress h hl ha hs hp
    have hm : Q ∉ s := fun hm => hq (Submodule.subset_span hm)
    refine ih (insert Q s) (Q::t) ht (List.mem_cons_of_mem _ (hsub ha)) ?_ (enlarge hi hq) ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub (hs _ hx'))
    · rw [Finset.card_insert_of_notMem hm, Nat.succ_mul]
      omega
    · rw [Finset.card_insert_of_notMem hm]
      omega

end PersistentTrace.Fourier.PC
