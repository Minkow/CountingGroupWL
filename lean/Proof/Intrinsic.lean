module
public import Proof.Radius

@[expose] public section

/-!
# Intrinsic statement including the endpoints of the filtration

Here every symbol is an element of the image, even in the conclusion.
The matrix lifts used in the proof do not index the presentation.
-/
noncomputable section
namespace PersistentTrace.Radius
open Counting
set_option autoImplicit false
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {c : V → ℕ} {d s v : ℕ}

/-- The ball is all of V, so the symbols themselves give the inverse
to evaluation. No assumption about the dimension of V is needed. -/
def full (K : Type) [Field K] [Module K V] (h : ∀ x, c x ≤ d) :
    Q K c d ≃ₗ[K] V :=
  let j : V →ₗ[K] Q K c d :=
    { toFun := fun x => gen K c d ⟨x,h x⟩
      map_add' := fun x y => add (x := ⟨x,h x⟩) (y := ⟨y,h y⟩) (z := ⟨x+y,h _⟩) K rfl
      map_smul' := fun a x => smul (a := a) (x := ⟨x,h x⟩) (y := ⟨a • x,h _⟩) rfl }
  LinearEquiv.ofLinearMap (eval K c d) j
    (LinearMap.ext fun _ => eval_gen K _) (ext fun x => by simp [j])

theorem full_kernel (K : Type) [Field K] [Module K V] (h : ∀ x, c x ≤ d) :
    LinearMap.ker (eval K c d) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (full K h).injective

theorem persistent_le (K : Type) [Field K] [Module K V] (c : V → ℕ) (h : s ≤ v) :
    persistent K c h ≤ LinearMap.ker (eval K c v) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [LinearMap.mem_ker, grow, ← LinearMap.comp_apply, eval_comp]
  exact LinearMap.mem_ker.mp hx

theorem vanishes (K : Type) [Field K] [Module K V] (h : ∀ x, c x ≤ d) (hd : s ≤ d) :
    persistent K c hd = ⊥ :=
  bot_unique ((persistent_le K c hd).trans_eq (full_kernel K h))

variable {A : Sample K d}

def diagonal (a : Data (delta A) cost) (hv : 2 ≤ v) :
    Q K (onRange (delta A) cost) v :=
  ∑ i, gen K (onRange (delta A) cost) v
    (image (delta A) cost v (Presentation.cell a hv i i))

theorem diagonal_eq (a : Data (delta A) cost) (hv : 2 ≤ v) :
    diagonal a hv = named (delta A) cost v (Presentation.traceClass a hv) := by
  rw [Presentation.traceClass, map_sum]
  exact Finset.sum_congr rfl fun i _ => (toQ_symbol _ _ _ _).symm

theorem diagonal_ne (a : Data (delta A) cost) (hv : 2 ≤ v) (hd : 48*v < d) :
    diagonal a hv ≠ 0 := by
  rw [diagonal_eq,ne_eq,map_eq_zero_iff _ (named _ _ _).injective]
  exact Presentation.traceClass_nonzero a hv (by simpa using hd)

theorem diagonal_moves (a : Data (delta A) cost) (hs : 2 ≤ s) (h : s ≤ v) :
    grow K (onRange (delta A) cost) h (diagonal a hs) = diagonal a (hs.trans h) := by
  rw [diagonal, diagonal, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [grow, map_gen]
  rfl

theorem all_points (A : Sample K d) (x : LinearMap.range (delta A)) :
    onRange (delta A) cost x ≤ d :=
  cost_le.mpr fun i => by simpa using (x.val i).rank_le_card_width

/-- The same nonzero diagonal sum generates all the indicated images.
The last two clauses state precisely what happens upon going to radius d. -/
def Conclusion (a : Data (delta A) cost) (hs : 2 ≤ s) (h : s ≤ v) (hd : v ≤ d) : Prop :=
  let c := onRange (delta A) cost
  Nonempty (LinearMap.range (grow K c h) ≃ₗ[K] Mat K d) ∧
  persistent K c h = K ∙ diagonal a (hs.trans h) ∧
  Module.finrank K (persistent K c h) = 1 ∧
  diagonal a (hs.trans h) ≠ 0 ∧
  grow K c h (diagonal a hs) = diagonal a (hs.trans h) ∧
  grow K c hd (diagonal a (hs.trans h)) = 0 ∧
  LinearMap.ker (eval K c d) = ⊥

theorem conclusion (a : Data (delta A) cost) (hs : 2 ≤ s)
    (h : 32*s ≤ v) (hd : 48*v < d) :
    Conclusion a hs (v := v) (by omega) (by omega) := by
  have sv : s ≤ v := by omega
  have vd : v ≤ d := by omega
  obtain ⟨r,b,f⟩ := intrinsic (delta A) cost a hs h (by simpa using hd) sv (hs.trans sv)
  rw [← diagonal_eq] at b
  refine ⟨r,b,f,diagonal_ne a _ hd,diagonal_moves a hs sv,?_,full_kernel K (all_points A)⟩
  have hm : diagonal a (hs.trans sv) ∈ persistent K (onRange (delta A) cost) sv :=
    b.symm ▸ Submodule.mem_span_singleton_self _
  have hzero : grow K (onRange (delta A) cost) vd (diagonal a (hs.trans sv)) ∈
      persistent K (onRange (delta A) cost) vd :=
    ⟨_,persistent_le K _ sv hm,rfl⟩
  rw [vanishes K (all_points A) vd] at hzero
  exact hzero

theorem eight (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) :
    ∃ (A : Sample K d) (a : Data (delta A) cost),
      LinearMap.range (boundary A) = LinearMap.ker (Matrix.traceLinearMap (Fin d) K K) ∧
      ∀ s v : ℕ, ∀ hs : 2 ≤ s, 32*s ≤ v → 48*v < d →
        ∃ (h : s ≤ v) (t : v ≤ d), Conclusion a hs h t := by
  obtain ⟨A,a⟩ := eight_data K d hd
  exact ⟨A,a,boundary_range a,fun _ _ hs h t => ⟨_,_,conclusion a hs h t⟩⟩

/-- The range of radii is inhabited for every s ≥ 2. In particular
s = 2, v = 64 works starting at d = 3073. -/
theorem examples (K : Type) [Field K] [Fintype K] (hs : 2 ≤ s)
    (hd : 1536*s < d) :
    ∃ (A : Sample K d) (a : Data (delta A) cost),
      Conclusion a hs (v := 32*s) (by omega) (by omega) := by
  obtain ⟨A,a⟩ := eight_data K d (by omega)
  exact ⟨A,a,conclusion a hs (v := 32*s) le_rfl (by omega)⟩

end PersistentTrace.Radius
