module
public import Proof.GroupRigid

@[expose] public section

/-!
# A common family of shears for both lower bounds

The free matrix `B₀` is the boundary of the tuple for the rank argument
and the fixed matrix E for the restriction argument. The output-check
block must always use the boundary internally.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Matrix Module
open scoped Classical
variable {K n t : Type} [Field K] [DecidableEq t] [Fintype n] [Fintype t]
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K
variable (A : t → Matrix n n K) (b : t)

abbrev V := (frame A b).Input
abbrev W (K n t : Type) [Field K] (b : t) (Y : Type) :=
  Frame.Output K (Name b) (Vec K n) Y
abbrev At (i : Name b) := (frame A b).U i

def outName (b : t) : Name b := .inl 2

def inc (U : P) (B₀ : M) : Ambient K n t →ₗ[K] Ambient K n t :=
  putQ ∘ₗ ((R U ∘ₗ (takeP - p₀ A ∘ₗ takeX)) + sigma b ∘ₗ B₀.mulVecLin ∘ₗ takeX)

section
omit [Fintype t]
theorem inc_apply (U : P) (B₀ : M) (w : Ambient K n t) :
    inc A b U B₀ w =
      putQ (R U (w.2.2.1 - p₀ A w.2.1) + sigma b (B₀ *ᵥ w.2.1)) := rfl

@[simp] theorem inc_z (U : P) (B₀ : M) (z : K) : inc A b U B₀ (putZ z) = 0 := by
  simp only [inc_apply]
  change putQ (R U (0 - p₀ A 0) + sigma b (B₀ *ᵥ 0)) = 0
  simp

@[simp] theorem inc_Q (U : P) (B₀ : M) (w : Blocks K n t) :
    inc A b U B₀ (putQ w) = 0 := by
  rw [inc_apply]
  change putQ (R U (0 - p₀ A 0) + sigma b (B₀ *ᵥ 0)) = 0
  simp

@[simp] theorem inc_inc (U U' : P) (B₀ B₁ : M) (w : Ambient K n t) :
    inc A b U B₀ (inc A b U' B₁ w) = 0 := by
  rw [inc_apply A b U', inc_Q]

@[simp] theorem inc_add (U U' : P) (B₀ B₁ : M) (w : Ambient K n t) :
    inc A b (U + U') (B₀ + B₁) w = inc A b U B₀ w + inc A b U' B₁ w := by
  have hr (v : Blocks K n t) : R (U + U') v = R U v + R U' v := by
    funext j
    simp [add_mulVec]
  rw [inc_apply, inc_apply, inc_apply, hr, add_mulVec, map_add (sigma b), ← map_add putQ]
  congr 1
  abel

@[simp] theorem inc_smul (a : K) (U : P) (B₀ : M) (w : Ambient K n t) :
    inc A b (a • U) (a • B₀) w = a • inc A b U B₀ w := by
  have hr (v : Blocks K n t) : R (a • U) v = a • R U v := by
    funext j
    simp [smul_mulVec]
  rw [inc_apply, inc_apply, hr, smul_mulVec, map_smul, ← smul_add, map_smul]

@[simp] theorem inc_zero (w : Ambient K n t) : inc A b 0 0 w = 0 := by
  have h := inc_smul A b 0 0 0 w
  simpa using h

def linearParts (U : P) (B₀ : M) : Normal K n t :=
  ⟨0,0,0,0,U,(sigma b ∘ₗ B₀.mulVecLin) - R U ∘ₗ p₀ A⟩

theorem inc_normal (U : P) (B₀ : M) : inc A b U B₀ = (linearParts A b U B₀).act := by
  apply LinearMap.ext
  intro w
  simp [inc_apply, Normal.act_apply, linearParts]
  abel

end

theorem inc_preserves (U : P) : (frame A b).Fixes (inc A b U (boundary A U)) := by
  rw [inc_normal]
  apply Normal.preserves
  intro x
  simp [linearParts, output]

theorem inc_other (U : P) (B₀ : M) (i : Name b) (hi : i ≠ outName b) :
    Preserves (inc A b U B₀) (At A b i) := by
  rw [inc_normal]
  let r := linearParts A b U B₀
  rcases i with i | ⟨i,_|_⟩ | ⟨i,_|_⟩ | ⟨i,_|_⟩ | i
  · fin_cases i
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, (r.act_Z z).symm⟩
    · intro x hx
      change x.1 = 0 at hx
      change r.ζ * x.1 = 0
      rw [hx, mul_zero]
    · exact False.elim (hi rfl)
    · exact fun _ _ => Submodule.mem_top
    · exact fun _ _ => Submodule.mem_top
  · exact r.fixes_T i
  · exact r.fixes_Q i
  · exact r.fixes_graphP _ _ _
  · exact r.fixes_graphQ _ _ _
  · exact r.fixes_graphP _ _ _
  · exact r.fixes_graphQ _ _ _
  · exact r.fixes_diag i

def blockMatrix (U : P) (B₀ : M) (i : Name b) : M :=
  if i = outName b then boundary A U else B₀

@[simp] theorem blockMatrix_out (U : P) (B₀ : M) :
    blockMatrix A b U B₀ (outName b) = boundary A U := by simp [blockMatrix]
@[simp] theorem blockMatrix_boundary (U : P) (i : Name b) :
    blockMatrix A b U (boundary A U) i = boundary A U := by simp [blockMatrix]

/-- The restriction to a private copy is always taken in that subspace,
including for the exceptional output block. -/
def privateInc (U : P) (B₀ : M) (i : Name b) : At A b i →ₗ[K] At A b i :=
  (inc A b U (blockMatrix A b U B₀ i)).restrict (by
    intro x hx
    by_cases hi : i = outName b
    · rw [blockMatrix, ite_eq_left hi]
      exact inc_preserves A b U i x hx
    · rw [blockMatrix, ite_eq_right hi]
      exact inc_other A b U B₀ i hi x hx)

theorem privateInc_val (U : P) (B₀ : M) (i : Name b) (u : At A b i) :
    (privateInc A b U B₀ i u).val = inc A b U (blockMatrix A b U B₀ i) u := rfl

@[simp] theorem privateInc_twice (U U' : P) (B₀ B₁ : M) (i : Name b) (u : At A b i) :
    privateInc A b U B₀ i (privateInc A b U' B₁ i u) = 0 := by
  apply Subtype.ext
  rw [privateInc_val, privateInc_val, inc_inc]
  rfl

/-- On private coordinates of the input space, the inverse action of
the common block contributes a minus sign in the increment. -/
def N (U : P) (B₀ : M) : V A b →ₗ[K] V A b where
  toFun x := (x.1.comp (inc A b U B₀), fun i => -privateInc A b U B₀ i (x.2.1 i), 0)
  map_add' x y := by
    apply Prod.ext
    · exact LinearMap.add_comp _ _ _
    · apply Prod.ext
      · funext i; simp; exact add_comm ..
      · simp
  map_smul' r x := by
    apply Prod.ext
    · exact LinearMap.smul_comp _ _ _
    · apply Prod.ext
      · funext i; simp
      · simp

theorem N_apply (U : P) (B₀ : M) (x : V A b) :
    N A b U B₀ x =
      (x.1.comp (inc A b U B₀), fun i => -privateInc A b U B₀ i (x.2.1 i), 0) := rfl

@[simp] theorem N_twice (U U' : P) (B₀ B₁ : M) (x : V A b) :
    N A b U B₀ (N A b U' B₁ x) = 0 := by
  apply Prod.ext
  · apply LinearMap.ext
    intro w
    simp [N_apply]
  · apply Prod.ext
    · funext i
      simp [N_apply]
    · rfl

def shift (U : P) (B₀ : M) : V A b ≃ₗ[K] V A b :=
  LinearEquiv.ofLinearMap (LinearMap.id - N A b U B₀) (LinearMap.id + N A b U B₀)
    (by apply LinearMap.ext; intro x; simp)
    (by apply LinearMap.ext; intro x; simp)

theorem shift_apply (U : P) (B₀ : M) (x : V A b) :
    shift A b U B₀ x = x - N A b U B₀ x := rfl

theorem shift_X (U : P) (B₀ : M) (x : V A b) (w : Ambient K n t) :
    (shift A b U B₀ x).1 w = x.1 w - x.1 (inc A b U B₀ w) := rfl

theorem shift_F (U : P) (B₀ : M) (x : V A b) (i : Name b) :
    ((shift A b U B₀ x).2.1 i).val = (x.2.1 i).val +
      inc A b U (blockMatrix A b U B₀ i) (x.2.1 i).val := by
  simp [shift_apply, N_apply, privateInc_val]

theorem shift_H (U : P) (B₀ : M) (x : V A b) :
    (shift A b U B₀ x).2.2 = x.2.2 := by simp [shift_apply, N_apply]

/-- Linear dependence of the orbit increment on U, at the boundary
specialization used in the counting game. -/
def orbitInc (x : V A b) : (t → M) →ₗ[K] V A b where
  toFun U := N A b U (boundary A U) x
  map_add' U U' := by
    apply Prod.ext
    · apply LinearMap.ext
      intro w
      simp [N_apply]
    · apply Prod.ext
      · funext i
        apply Subtype.ext
        simp only [N_apply, Prod.snd_add, Prod.fst_add, Pi.add_apply, Submodule.coe_neg,
          Submodule.coe_add, privateInc_val, blockMatrix_boundary]
        rw [map_add, inc_add]
        abel
      · simp [N_apply]
  map_smul' a U := by
    apply Prod.ext
    · apply LinearMap.ext
      intro w
      simp [N_apply]
    · apply Prod.ext
      · funext i
        apply Subtype.ext
        simp only [N_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Submodule.coe_neg,
          Submodule.coe_smul_of_tower, privateInc_val, blockMatrix_boundary,
          RingHom.id_apply, smul_neg]
        rw [map_smul, inc_smul]
      · simp [N_apply]

def orbit (U : P) : V A b ≃ₗ[K] V A b := shift A b U (boundary A U)

theorem orbit_apply (U : P) (x : V A b) : orbit A b U x = x - orbitInc A b x U := rfl

@[simp] theorem orbitInc_invariant (U : P) (x : V A b) :
    orbitInc A b (orbit A b U x) = orbitInc A b x := by
  apply LinearMap.ext
  intro U'
  change N A b U' (boundary A U') (x - N A b U (boundary A U) x) =
    N A b U' (boundary A U') x
  rw [map_sub, N_twice, sub_zero]

@[simp] theorem orbit_zero (x : V A b) : orbit A b 0 x = x := by
  rw [orbit_apply, map_zero, sub_zero]

theorem orbit_add (U U' : P) (x : V A b) :
    orbit A b (U + U') x = orbit A b U (orbit A b U' x) := by
  rw [orbit_apply A b U, orbitInc_invariant, orbit_apply, orbit_apply, map_add]
  abel

def channel : Vec K n →ₗ[K] Ambient K n t := putQ ∘ₗ sigma b

def ell : V A b →ₗ[K] Dual K (Vec K n) where
  toFun x := x.1.comp (channel b)
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

theorem ell_apply (x : V A b) (v : Vec K n) :
    ell A b x v = x.1 (putQ (sigma b v)) := rfl

@[simp] theorem ell_invariant (U : P) (B₀ : M) (x : V A b) :
    ell A b (shift A b U B₀ x) = ell A b x := by
  apply LinearMap.ext
  intro v
  rw [ell_apply, shift_X, inc_Q, map_zero, sub_zero, ell_apply]

/-- The single column attached to an input is the X₀ component of the
private coordinate corresponding to the output check. -/
def column : V A b →ₗ[K] Vec K n where
  toFun x := ((x.2.1 (outName b)).val).2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem column_invariant (U : P) (B₀ : M) (x : V A b) :
    column A b (shift A b U B₀ x) = column A b x := by
  change ((shift A b U B₀ x).2.1 (outName b)).val.2.1 = _
  rw [shift_F, inc_apply]
  simp only [Prod.snd_add, Prod.fst_add, putQ_apply, add_zero]
  rfl

theorem shift_F_eval (U : P) (B₀ : M) (x y : V A b) (i : Name b) :
    (shift A b U B₀ x).1 ((shift A b U B₀ y).2.1 i).val =
      x.1 (y.2.1 i).val + ell A b x
      ((blockMatrix A b U B₀ i - B₀) *ᵥ ((y.2.1 i).val).2.1) := by
  rw [shift_X, shift_F, map_add (inc A b U B₀), inc_inc, add_zero,
    map_add, add_sub_assoc, ← map_sub, inc_apply, inc_apply, ← map_sub putQ,
    add_sub_add_left_eq_sub, ← map_sub, ← sub_mulVec]
  rfl

theorem shift_private (U : P) (B₀ : M) (x y : V A b)
    (hx : (boundary A U - B₀) *ᵥ column A b x = 0)
    (hy : (boundary A U - B₀) *ᵥ column A b y = 0) :
    (frame A b).priv (shift A b U B₀ x) (shift A b U B₀ y) = (frame A b).priv x y := by
  funext i
  rw [Frame.priv, shift_F_eval, shift_F_eval, shift_H, shift_H]
  by_cases hi : i = outName b
  · subst i
    rw [blockMatrix_out]
    change _ + ell A b x ((boundary A U - B₀) *ᵥ column A b y) -
      (_ + ell A b y ((boundary A U - B₀) *ᵥ column A b x)) + _ = _
    rw [hx,hy,map_zero,map_zero,add_zero,add_zero]
    rfl
  · rw [blockMatrix, ite_eq_right hi, sub_self, zero_mulVec, zero_mulVec, map_zero,
      map_zero, add_zero,add_zero]
    rfl

theorem shift_label (U : P) (B₀ E : M) (x : V A b) (w : Vec K n) :
    (shift A b U B₀ x).1 ((label A b E 1).v w) =
      x.1 ((label A b E 0).v w) + ell A b x ((E - B₀) *ᵥ w) := by
  have h : (label A b E 1).v w = (label A b E 0).v w + putQ (sigma b (E *ᵥ w)) := by
    simp [label_v]
  have a : inc A b U B₀ ((label A b E 1).v w) = putQ (sigma b (B₀ *ᵥ w)) := by
    rw [inc_apply, label_v]
    simp
  rw [shift_X, a, h, map_add, sub_mulVec, map_sub, ell_apply, ell_apply, add_sub_assoc]

theorem label_agrees (U : P) (B₀ E : M) (x y : V A b)
    (hx : (ell A b x).comp B₀.mulVecLin = (ell A b x).comp E.mulVecLin)
    (hy : (ell A b y).comp B₀.mulVecLin = (ell A b y).comp E.mulVecLin) :
    (label A b E 1).wedge (shift A b U B₀ x).1 (shift A b U B₀ y).1 =
      (label A b E 0).wedge x.1 y.1 := by
  apply LinearMap.ext
  intro w
  have ex : ell A b x ((E-B₀) *ᵥ w) = 0 := by
    rw [sub_mulVec, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hx w).symm
  have ey : ell A b y ((E-B₀) *ᵥ w) = 0 := by
    rw [sub_mulVec, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hy w).symm
  rw [Label.wedge_apply, Label.wedge_apply, shift_label, shift_label, ex, ey, add_zero, add_zero]
  have hz (x : V A b) : (shift A b U B₀ x).1 (putZ 1) = x.1 (putZ 1) := by
    rw [shift_X, inc_z, map_zero, sub_zero]
  change (shift A b U B₀ y).1 (putZ 1) * _ - (shift A b U B₀ x).1 (putZ 1) * _ = _
  rw [hz, hz]
  rfl

variable (Y : Type) [AddCommGroup Y] [Module K Y]

abbrev form (E : M) (η : K) := (frame A b).form Y (label A b E η)

theorem orbit_agrees (U : P) (E : M) (x y : V A b)
    (hx : (ell A b x).comp (boundary A U).mulVecLin = (ell A b x).comp E.mulVecLin)
    (hy : (ell A b y).comp (boundary A U).mulVecLin = (ell A b y).comp E.mulVecLin) :
    (form A b Y E 1).pair (orbit A b U x) (orbit A b U y) = (form A b Y E 0).pair x y := by
  rw [Frame.pair_eq, Frame.pair_eq]
  unfold orbit
  rw [label_agrees A b U _ _ _ _ hx hy, shift_private A b U _ _ _ (by simp) (by simp)]

theorem column_agrees (U : P) (E : M) (x y : V A b)
    (hx : (boundary A U - E) *ᵥ column A b x = 0)
    (hy : (boundary A U - E) *ᵥ column A b y = 0) :
    (form A b Y E 1).pair (shift A b U E x) (shift A b U E y) =
      (form A b Y E 0).pair x y := by
  rw [Frame.pair_eq, Frame.pair_eq, shift_private A b U _ _ _ hx hy,
    label_agrees A b U _ _ _ _ rfl rfl]

end PersistentTrace.Encoding.Pattern
