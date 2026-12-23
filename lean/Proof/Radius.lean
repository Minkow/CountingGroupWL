module
public import Proof.Persistence

@[expose] public section

/-! The presentation intrinsic to a costed vector space. Symbols now
range over the points themselves, without choosing names in a matrix
space. We give the functorial maps and identify this presentation with
the matrix presentation used to prove the persistence theorem. -/
noncomputable section
namespace PersistentTrace.Radius
set_option autoImplicit false
open Submodule
variable {V W Y : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Y]
variable (K : Type) [Field K] [Module K V] [Module K W] [Module K Y]
variable (c : V → ℕ) (s : ℕ)

abbrev Ball := {x : V // c x ≤ s}
abbrev Free := Ball c s →₀ K
def unit (x : Ball c s) : Free K c s := Finsupp.single x 1

inductive Rel : Free K c s → Prop
  | zero (x : Ball c s) (h : x.val = 0) : Rel (unit K c s x)
  | add (x y z : Ball c s) (h : z.val = x.val + y.val) :
      Rel (unit K c s z - (unit K c s x + unit K c s y))
  | smul (a : K) (x y : Ball c s) (h : y.val = a • x.val) :
      Rel (unit K c s y - a • unit K c s x)

def relations : Submodule K (Free K c s) := span K {r | Rel K c s r}
abbrev Q := Free K c s ⧸ relations K c s
def gen (x : Ball c s) : Q K c s := (relations K c s).mkQ (unit K c s x)

variable {K c s} {d : W → ℕ} {v : ℕ}

theorem zero (K : Type) [Field K] [Module K V] {x : Ball c s} (h : x.val = 0) :
    gen K c s x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (subset_span (Rel.zero x h))

theorem add (K : Type) [Field K] [Module K V] {x y z : Ball c s} (h : z.val = x.val + y.val) :
    gen K c s z = gen K c s x + gen K c s y := by
  unfold gen
  rw [← map_add]
  exact (Submodule.Quotient.eq _).mpr (subset_span (Rel.add x y z h))

theorem smul {a : K} {x y : Ball c s} (h : y.val = a • x.val) :
    gen K c s y = a • gen K c s x := by
  unfold gen
  rw [← map_smul]
  exact (Submodule.Quotient.eq _).mpr (subset_span (Rel.smul a x y h))

structure Legal (K : Type) [Field K] [Module K V] [Module K Y] (f : Ball c s → Y) : Prop where
  zero : ∀ x, x.val = 0 → f x = 0
  add : ∀ x y z, z.val = x.val + y.val → f z = f x + f y
  smul : ∀ (a : K) x y, y.val = a • x.val → f y = a • f x

def lift (f : Ball c s → Y) (h : Legal K f) : Q K c s →ₗ[K] Y :=
  (relations K c s).liftQ (Finsupp.linearCombination K f) (by
    apply Submodule.span_le.mpr
    intro w hw
    change Finsupp.linearCombination K f w = 0
    change Rel K c s w at hw
    cases hw with
    | zero x e => simp [unit, h.zero x e]
    | add x y z e => simp [unit, h.add x y z e]
    | smul a x y e => simp [unit, h.smul a x y e])

@[simp] theorem lift_gen (f : Ball c s → Y) (h : Legal K f) (x : Ball c s) :
    lift f h (gen K c s x) = f x := by
  change Finsupp.linearCombination K f (Finsupp.single x 1) = f x
  rw [Finsupp.linearCombination_single, one_smul]

theorem ext {f g : Q K c s →ₗ[K] Y}
    (h : ∀ x, f (gen K c s x) = g (gen K c s x)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨u, rfl⟩ := (relations K c s).mkQ_surjective z
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | single x a =>
    have e : Finsupp.single x a = a • unit K c s x := by simp [unit, Finsupp.smul_single]
    rw [e, map_smul, map_smul, map_smul]
    exact congrArg (a • ·) (h x)

def eval (K : Type) [Field K] [Module K V] (c : V → ℕ) (s : ℕ) : Q K c s →ₗ[K] V :=
  lift Subtype.val ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

@[simp] theorem eval_gen (K : Type) [Field K] [Module K V] (x : Ball c s) :
    eval K c s (gen K c s x) = x.val := lift_gen _ _ _

theorem extends_iff (f : Ball c s → K) (hf : Legal K f) :
    (∃ g : Module.Dual K V, ∀ x : Ball c s, g x.val = f x) ↔
    LinearMap.ker (eval K c s) ≤ LinearMap.ker (lift f hf) := by
  rw [← factor_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, ext fun x => by simp [h]⟩
  · rintro ⟨g, h⟩
    exact ⟨g, fun x => by simpa using LinearMap.congr_fun h (gen K c s x)⟩

/-- On symbols, a nonexpansive map is simply applied to the named vector. -/
def onBall (f : V →ₗ[K] W) (h : ∀ x, d (f x) ≤ c x) (sv : s ≤ v) (x : Ball c s) :
    Ball d v := ⟨f x, (h x).trans (x.property.trans sv)⟩

def map (f : V →ₗ[K] W) (h : ∀ x, d (f x) ≤ c x) (sv : s ≤ v) :
    Q K c s →ₗ[K] Q K d v :=
  lift (fun x : Ball c s => gen K d v (onBall f h sv x)) (by
    constructor
    · intro x e
      apply zero
      simp [onBall,e]
    · intro x y z e
      apply add
      simp [onBall,e]
    · intro a x y e
      apply smul
      simp [onBall,e])

@[simp] theorem map_gen (f : V →ₗ[K] W) (h : ∀ x, d (f x) ≤ c x) (sv : s ≤ v)
    (x : Ball c s) : map f h sv (gen K c s x) = gen K d v (onBall f h sv x) :=
  lift_gen _ _ _

def grow (K : Type) [Field K] [Module K V] (c : V → ℕ) (h : s ≤ v) :
    Q K c s →ₗ[K] Q K c v :=
  map LinearMap.id (fun _ => le_rfl) h

theorem eval_comp (f : V →ₗ[K] W) (h : ∀ x, d (f x) ≤ c x) (sv : s ≤ v) :
    (eval K d v).comp (map f h sv) = f.comp (eval K c s) := by
  apply ext
  intro x
  simp [onBall]

theorem grow_trans {t : ℕ} (K : Type) [Field K] [Module K V] (c : V → ℕ)
    (hs : s ≤ t) (ht : t ≤ v) :
    (grow K c ht).comp (grow K c hs) = grow K c (hs.trans ht) := by
  apply ext
  intro x
  simp [grow,onBall]

def equiv (e : V ≃ₗ[K] W) (h : ∀ x, d (e x) = c x) (s : ℕ) :
    Q K c s ≃ₗ[K] Q K d s :=
  LinearEquiv.ofLinearMap
    (map e.toLinearMap (fun x => (h x).le) le_rfl)
    (map e.symm.toLinearMap (fun x => by simp [← h]) le_rfl)
    (ext fun x => by simp [onBall])
    (ext fun x => by simp [onBall])

theorem natural (e : V ≃ₗ[K] W) (h : ∀ x, d (e x) = c x) (sv : s ≤ v) :
    (equiv e h v).toLinearMap.comp (grow K c sv) =
    (grow K d sv).comp (equiv e h s).toLinearMap := by
  apply ext
  intro x
  change map e.toLinearMap (fun x => (h x).le) le_rfl (grow K c sv (gen K c s x)) =
    grow K d sv (map e.toLinearMap (fun x => (h x).le) le_rfl (gen K c s x))
  simp [grow,onBall]

theorem transport_ker (e : V ≃ₗ[K] W) (h : ∀ x, d (e x) = c x) (s : ℕ) :
    (LinearMap.ker (eval K c s)).map (equiv e h s).toLinearMap = LinearMap.ker (eval K d s) := by
  have aux (z : Q K c s) : eval K d s (equiv e h s z) = e (eval K c s z) :=
    LinearMap.congr_fun (eval_comp e.toLinearMap (fun x => (h x).le) le_rfl) z
  ext y
  obtain ⟨x,rfl⟩ := (equiv e h s).surjective y
  rw [LinearMap.mem_ker, aux, map_eq_zero_iff _ e.injective]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (equiv e h s).injective he ▸ LinearMap.mem_ker.mp ha
  · exact fun hx => ⟨x,hx,rfl⟩

def persistent (K : Type) [Field K] [Module K V] (c : V → ℕ) (sv : s ≤ v) :=
  (LinearMap.ker (eval K c s)).map (grow K c sv)

theorem transport (e : V ≃ₗ[K] W) (h : ∀ x, d (e x) = c x) (sv : s ≤ v) :
    (persistent K c sv).map (equiv e h v).toLinearMap = persistent K d sv := by
  rw [persistent, persistent, ← Submodule.map_comp, natural, Submodule.map_comp, transport_ker]

section Names
variable {n : Type} (D : Matrix n n K →ₗ[K] W) (d : W → ℕ) (s : ℕ)

def onRange (x : LinearMap.range D) : ℕ := d x.val
def image (x : Presentation.Small D d s) : Ball (onRange D d) s :=
  ⟨D.rangeRestrict x.val,x.property⟩

def toQ : Presentation.Q D d s →ₗ[K] Q K (onRange D d) s :=
  Presentation.lift (fun x => gen K (onRange D d) s (image D d s x)) (by
    constructor
    · intro x y h
      exact congrArg (gen _ _ _) (Subtype.ext (Subtype.ext h))
    · intro x y z h
      apply add
      exact Subtype.ext (by simp [image,h])
    · intro a x y h
      apply smul
      exact Subtype.ext (by simp [image,h]))

def preimage (x : Ball (onRange D d) s) : Presentation.Small D d s :=
  ⟨Classical.choose x.val.property, by
    rw [Classical.choose_spec x.val.property]
    exact x.property⟩

@[simp] theorem pre_val (x : Ball (onRange D d) s) :
    D (preimage D d s x).val = x.val.val := Classical.choose_spec x.val.property

theorem add_image (x y z : Presentation.Small D d s)
    (h : D z.val = D x.val + D y.val) :
    Presentation.symbol D d s z = Presentation.symbol D d s x + Presentation.symbol D d s y := by
  let w : Presentation.Small D d s := ⟨x.val+y.val, by rw [map_add, ← h]; exact z.property⟩
  have hw : D z.val = D w.val := by rw [h]; exact (map_add _ _ _).symm
  exact (Presentation.same (x := z) (y := w) hw).trans (Presentation.add rfl)

theorem scale_image (a : K) (x y : Presentation.Small D d s)
    (h : D y.val = a • D x.val) :
    Presentation.symbol D d s y = a • Presentation.symbol D d s x := by
  let w : Presentation.Small D d s := ⟨a • x.val, by rw [map_smul, ← h]; exact y.property⟩
  have hw : D y.val = D w.val := by rw [h]; exact (map_smul _ _ _).symm
  exact (Presentation.same (x := y) (y := w) hw).trans (Presentation.smul rfl)

def fromQ : Q K (onRange D d) s →ₗ[K] Presentation.Q D d s :=
  lift (fun x => Presentation.symbol D d s (preimage D d s x)) (by
    constructor
    · intro x h
      apply Presentation.zero
      rw [pre_val,h]; rfl
    · intro x y z h
      apply add_image
      rw [pre_val,pre_val,pre_val,h]; rfl
    · intro a x y h
      apply scale_image
      rw [pre_val,pre_val,h]; rfl)

@[simp] theorem toQ_symbol (x : Presentation.Small D d s) :
    toQ D d s (Presentation.symbol D d s x) = gen K (onRange D d) s (image D d s x) :=
  Presentation.lift_symbol _ _ _

@[simp] theorem fromQ_gen (x : Ball (onRange D d) s) :
    fromQ D d s (gen K (onRange D d) s x) =
      Presentation.symbol D d s (preimage D d s x) :=
  lift_gen _ _ _

def named : Presentation.Q D d s ≃ₗ[K] Q K (onRange D d) s :=
  LinearEquiv.ofLinearMap (toQ D d s) (fromQ D d s) (by
    apply ext
    intro x
    rw [LinearMap.comp_apply, fromQ_gen, toQ_symbol, LinearMap.id_apply]
    exact congrArg (gen _ _ _) (Subtype.ext (Subtype.ext (pre_val D d s x)))) (by
    apply Presentation.on_symbols
    intro x
    rw [LinearMap.comp_apply, toQ_symbol, fromQ_gen, LinearMap.id_apply]
    exact Presentation.same (pre_val D d s (image D d s x)))

end Names

variable {n : Type} (D : Matrix n n K →ₗ[K] W) (d : W → ℕ)

theorem named_natural (h : s ≤ v) :
    (named D d v).toLinearMap.comp (Presentation.changeRadius D d h) =
    (grow K (onRange D d) h).comp (named D d s).toLinearMap := by
  change (toQ D d v).comp _ = (grow K (onRange D d) h).comp (toQ D d s)
  apply Presentation.on_symbols
  intro x
  simp [grow]
  rfl

theorem named_forget (s : ℕ) :
    (LinearMap.range D).subtype.comp ((eval K (onRange D d) s).comp (toQ D d s)) =
    Presentation.forget D d s := by
  apply Presentation.on_symbols
  intro x
  simp [image]

theorem named_ker (s : ℕ) :
    (LinearMap.ker (Presentation.forget D d s)).map (named D d s).toLinearMap =
    LinearMap.ker (eval K (onRange D d) s) := by
  have h (x : Presentation.Q D d s) : eval K (onRange D d) s (named D d s x) = 0 ↔
      Presentation.forget D d s x = 0 := by
    rw [← named_forget, ← (LinearMap.range D).subtype_injective.eq_iff]
    rfl
  ext z
  obtain ⟨x,rfl⟩ := (named D d s).surjective z
  rw [LinearMap.mem_ker,h]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (named D d s).injective he ▸ LinearMap.mem_ker.mp ha
  · exact fun hx => ⟨x,hx,rfl⟩

theorem named_persistent (h : s ≤ v) :
    (Presentation.kernelImage D d h).map (named D d v).toLinearMap =
    persistent K (onRange D d) h := by
  rw [Presentation.kernelImage, persistent, ← Submodule.map_comp, named_natural,
    Submodule.map_comp, named_ker]

theorem named_range (h : s ≤ v) :
    (LinearMap.range (Presentation.changeRadius D d h)).map (named D d v).toLinearMap =
    LinearMap.range (grow K (onRange D d) h) := by
  rw [← LinearMap.range_comp, named_natural, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (named D d s).surjective, Submodule.map_top]

variable [Fintype n] [DecidableEq n]
open Presentation

theorem intrinsic (a : Data D d) (hs : 2 ≤ s) (hsv : 32*s ≤ v)
    (hv : 48*v < Fintype.card n) (h : s ≤ v) (hv' : 2 ≤ v) :
    Nonempty (LinearMap.range (grow K (onRange D d) h) ≃ₗ[K] Matrix n n K) ∧
    persistent K (onRange D d) h = K ∙ named D d v (traceClass a hv') ∧
    Module.finrank K (persistent K (onRange D d) h) = 1 := by
  rw [← named_range D d h, ← named_persistent D d h]
  refine ⟨⟨((named D d v).submoduleMap _).symm.trans (presentationEquiv a hs hsv hv)⟩,
    ?_, ((named D d v).submoduleMap _).finrank_eq.symm.trans (quotient_dimension a hs hsv hv)⟩
  rw [kernelImage_eq a hs hsv hv, Submodule.map_span, Set.image_singleton]
  rfl

end PersistentTrace.Radius
