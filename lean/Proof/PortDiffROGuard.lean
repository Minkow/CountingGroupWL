module
public import Proof.PortDiffROFamily

@[expose] public section

/-! Lifting a local Boolean proof under a fixed mask. A conditional
input f stands for an actual bounded-cost derivation of M*f on the
same raw variables. The lifting theorem translates the whole script
in chronological order and reuses the images of earlier lines. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open RO RO.System
open scoped Classical

variable {X F : Type} [Field F] {C : RO.System X F} {S : Pool X F}
    {M f : Fn X F} {n : ℕ}

def condition (C : RO.System X F) (S : Pool X F) (M : Fn X F) (hn : 1 ≤ n) :
    RO.System X F where
  order := C.order
  width := C.width
  ax f := C.Cost S n (M * f)
  positive := C.positive
  boolean := by rw [mul_zero]; exact (Cost.zero C _).mono hn

theorem fits_mask {hn : 1 ≤ n} (hm : Width C.order 1 M)
    (hf : (condition C S M hn).Fits f) : C.Fits (M*f) :=
  (hm.mul hf).mono (by change 1 * C.width ≤ C.width; omega)

theorem lift_rule {hn : 1 ≤ n} (hm : Width C.order 1 M) {P : Pool X F}
    (T : Extension S) (h : (condition C S M hn).Rule P f)
    (prev : ∀ x ∈ P, C.Derived T.val (M*x)) : C.Cost T.val n (M*f) := by
  have hw := fits_mask hm h.fits
  cases h with
  | ax a _ => exact enlarge a T
  | add ha hb _ =>
    rw [mul_add] at hw ⊢
    exact ((prev _ ha).cost.add (prev _ hb).cost hw).mono hn
  | sub ha hb _ =>
    rw [mul_sub] at hw ⊢
    exact ((prev _ ha).cost.sub (prev _ hb).cost hw).mono hn
  | mul ha hw' _ =>
    rw [← mul_assoc] at hw ⊢
    exact ((prev _ ha).cost.mul hw' hw).mono hn

theorem lift_script {hn : 1 ≤ n} (hm : Width C.order 1 M) {s : List (Fn X F)}
    (h : (condition C S M hn).Script s) :
    ∃ T : Extension S, T.val.card ≤ S.card + s.length * n ∧
      ∀ x ∈ s, C.Derived T.val (M*x) := by
  induction h with
  | nil => exact ⟨⟨S,Finset.Subset.refl _⟩,by simp,by simp⟩
  | @cons l x _ _ step ih =>
    obtain ⟨T,hT,ht⟩ := ih
    obtain ⟨E,hE,he⟩ := lift_rule hm T step (fun y hy => ht _ (List.mem_toFinset.mp hy))
    refine ⟨⟨T.val ∪ E,T.property.trans Finset.subset_union_left⟩,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (by omega)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact he
      exact (ht _ hy).mono Finset.subset_union_left

theorem discharge {hn : 1 ≤ n} (hm : Width C.order 1 M) {P : Pool X F} {k : ℕ}
    (h : (condition C S M hn).Cost P k 1) : C.Cost S ((P.card+k)*n) M := by
  obtain ⟨s,hs,hl,hf⟩ := h.toScript
  obtain ⟨T,hT,ht⟩ := lift_script hm hs
  have he := ht _ hf
  rw [mul_one] at he
  simpa only [Nat.add_zero] using charge T
    (hT.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n hl) S.card)) he.cost

end PersistentTrace.Differences.Programs
