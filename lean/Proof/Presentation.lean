module
public import PersistentTrace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! The presented space from Section 2. A small matrix names the symbol
of its image. The first family of relations identifies names for the same
symbol. No relation adds two symbols when their sum leaves the ball. -/
noncomputable section
namespace PersistentTrace.Presentation
set_option autoImplicit false
open Submodule
variable {K W n : Type} [Field K] [AddCommGroup W] [Module K W]
local notation "M" => Matrix n n K
variable (D : Matrix n n K →ₗ[K] W) (c : W → ℕ) (v : ℕ)

abbrev Small := {X : M // c (D X) ≤ v}
abbrev Free := Small D c v →₀ K
def unit (x : Small D c v) : Free D c v := Finsupp.single x 1

inductive Law : Free D c v → Prop
  | same (x y : Small D c v) (h : D x = D y) :
      Law (unit D c v x - unit D c v y)
  | add (x y z : Small D c v) (h : (z : M) = x.val + y.val) :
      Law (unit D c v z - (unit D c v x + unit D c v y))
  | smul (a : K) (x y : Small D c v) (h : (y : M) = a • x.val) :
      Law (unit D c v y - a • unit D c v x)

def relations : Submodule K (Free D c v) := span K {x | Law D c v x}
abbrev Q := Free D c v ⧸ relations D c v
def symbol (x : Small D c v) : Q D c v := (relations D c v).mkQ (unit D c v x)

variable {D c v} {s : ℕ}
theorem same {x y : Small D c v} (h : D x = D y) : symbol D c v x = symbol D c v y :=
  (Submodule.Quotient.eq _).mpr (subset_span (Law.same x y h))

theorem add {x y z : Small D c v} (h : z.val = x.val + y.val) :
    symbol D c v z = symbol D c v x + symbol D c v y := by
  unfold symbol
  rw [← map_add]
  exact (Submodule.Quotient.eq _).mpr (subset_span (Law.add x y z h))

theorem smul {a : K} {x y : Small D c v} (h : y.val = a • x.val) :
    symbol D c v y = a • symbol D c v x := by
  unfold symbol
  rw [← map_smul]
  exact (Submodule.Quotient.eq _).mpr (subset_span (Law.smul a x y h))

theorem zero {x : Small D c v} (h : D x = 0) : symbol D c v x = 0 := by
  let z : Small D c v := ⟨0, by simpa only [map_zero, ← h] using x.property⟩
  have hz : z.val = (0 : K) • x.val := (zero_smul _ _).symm
  rw [same (x := x) (y := z) (h.trans (map_zero D).symm), smul hz, zero_smul]

variable {Y : Type} [AddCommGroup Y] [Module K Y]
structure Respects (f : Small D c v → Y) : Prop where
  same : ∀ x y, D x.val = D y.val → f x = f y
  add : ∀ x y z, z.val = x.val + y.val → f z = f x + f y
  smul : ∀ (a : K) x y, y.val = a • x.val → f y = a • f x

def lift (f : Small D c v → Y) (hf : Respects f) : Q D c v →ₗ[K] Y :=
  (relations D c v).liftQ (Finsupp.linearCombination K f) (by
    apply Submodule.span_le.mpr
    intro u hu
    change Finsupp.linearCombination K f u = 0
    change Law D c v u at hu
    cases hu with
    | same x y h => simp [unit, hf.same x y h]
    | add x y z h => simp [unit, hf.add x y z h]
    | smul a x y h => simp [unit, hf.smul a x y h])

@[simp] theorem lift_symbol (f : Small D c v → Y) (hf : Respects f) (x : Small D c v) :
    lift f hf (symbol D c v x) = f x := by
  change Finsupp.linearCombination K f (Finsupp.single x 1) = f x
  rw [Finsupp.linearCombination_single, one_smul]

theorem on_symbols {f g : Q D c v →ₗ[K] Y}
    (h : ∀ x, f (symbol D c v x) = g (symbol D c v x)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨u, rfl⟩ := (relations D c v).mkQ_surjective z
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single x a =>
    have e : Finsupp.single x a = a • unit D c v x := by simp [unit, Finsupp.smul_single]
    rw [e, map_smul, map_smul, map_smul]
    exact congrArg (a • ·) (h x)

def forget (D : M →ₗ[K] W) (c : W → ℕ) (v : ℕ) : Q D c v →ₗ[K] W :=
  lift (fun x : Small D c v => D x.val) ⟨fun _ _ h => h,
    fun _ _ _ h => by rw [h, map_add], fun _ _ _ h => by rw [h, map_smul]⟩

def grow (h : s ≤ v) (x : Small D c s) : Small D c v := ⟨x.val, x.property.trans h⟩

def changeRadius (D : M →ₗ[K] W) (c : W → ℕ) (h : s ≤ v) : Q D c s →ₗ[K] Q D c v :=
  lift (fun x : Small D c s => symbol D c v (grow h x))
    ⟨fun _ _ e => same e, fun _ _ _ e => add e, fun _ _ _ e => smul e⟩

@[simp] theorem forget_symbol (x : Small D c v) : forget D c v (symbol D c v x) = D x.val :=
  lift_symbol _ _ _

@[simp] theorem change_symbol (h : s ≤ v) (x : Small D c s) :
    changeRadius D c h (symbol D c s x) = symbol D c v (grow h x) := lift_symbol _ _ _

theorem commute (h : s ≤ v) :
    (forget D c v).comp (changeRadius D c h) = forget D c s := by
  apply on_symbols
  intro x
  simp [grow]

def evaluate (D : M →ₗ[K] W) (c : W → ℕ) (v : ℕ) :
    Q D c v →ₗ[K] (Test D c v → K) :=
  lift (fun (x : Small D c v) (f : Test D c v) => f.f x.val) (by
    constructor
    · intro x y e; exact funext fun f => f.same _ _ e
    · intro x y z e
      have hz := z.property
      rw [e] at hz
      ext f
      rw [e]
      exact f.add _ _ x.property y.property hz
    · intro a x y e
      have hy := y.property
      rw [e] at hy
      ext f
      rw [e]
      exact f.smul _ _ x.property hy)

@[simp] theorem eval_symbol (x : Small D c v) :
    evaluate D c v (symbol D c v x) = fun f => f.f x.val :=
  lift_symbol _ _ _


/-- Every functional on the quotient is represented by a local test.
The extension by zero outside the ball only fixes a choice of representative. -/
def testOf (p : Q D c v →ₗ[K] K) : Test D c v where
  f X := if h : c (D X) ≤ v then p (symbol D c v ⟨X, h⟩) else 0
  same X Y e := by
    split <;> split
    · exact congrArg p (same e)
    · grind
    · grind
    · rfl
  add X Y hx hy hxy := by
    simp only [hx, hy, hxy, ↓reduceDIte]
    rw [add (x := ⟨X, hx⟩) (y := ⟨Y, hy⟩) (z := ⟨X + Y, hxy⟩) rfl, map_add]
  smul a X hx ha := by
    simp only [hx, ha, ↓reduceDIte]
    rw [smul (a := a) (x := ⟨X, hx⟩) (y := ⟨a • X, ha⟩) rfl, map_smul, smul_eq_mul]

def coordinate (t : Test D c v) : Q D c v →ₗ[K] K :=
  (LinearMap.proj t).comp (evaluate D c v)

@[simp] theorem coordinate_testOf (p : Q D c v →ₗ[K] K) : coordinate (testOf p) = p := by
  apply on_symbols
  intro x
  simp [coordinate, testOf, x.property]

theorem evaluate_injective : Function.Injective (evaluate D c v) := by
  intro x y h
  by_contra hn
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hn)
  apply hp
  rw [← coordinate_testOf p, map_sub]
  exact sub_eq_zero.mpr (congrFun h (testOf p))

/-- The graph span in the dual description is exactly the range of the pair
of maps on the quotient presentation. -/
theorem graph_range (h : s ≤ v) :
    LinearMap.range ((forget D c s).prod ((evaluate D c v).comp (changeRadius D c h))) =
      G D c s v := by
  let f := (forget D c s).prod ((evaluate D c v).comp (changeRadius D c h))
  have gens (x : Small D c s) :
      f (symbol D c s x) = (D x.val, fun t : Test D c v => t.f x.val) := by
    simp [f, LinearMap.prod_apply, grow]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change f z ∈ _
    obtain ⟨u, rfl⟩ := (relations D c s).mkQ_surjective z
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | single x a =>
      have e : Finsupp.single x a = a • unit D c s x := by simp [unit, Finsupp.smul_single]
      rw [e, map_smul, map_smul]
      exact smul_mem _ _ (subset_span ⟨_, x.property, gens x⟩)
  · apply span_le.mpr
    rintro _ ⟨T, ht, rfl⟩
    exact ⟨symbol D c s ⟨T, ht⟩, gens ⟨T, ht⟩⟩

def kernelImage (D : M →ₗ[K] W) (c : W → ℕ) (h : s ≤ v) :=
  (LinearMap.ker (forget D c s)).map (changeRadius D c h)

theorem kernelImage_le (h : s ≤ v) : kernelImage D c h ≤ LinearMap.ker (forget D c v) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (LinearMap.congr_fun (commute h) x).trans (LinearMap.mem_ker.mp hx)

theorem bridge (h : s ≤ v) :
    (kernelImage D c h).map (evaluate D c v) = persistent D c s v := by
  ext y
  rw [persistent, ← graph_range h, mem_comap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, Prod.ext (LinearMap.mem_ker.mp hx) rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, ⟨x, LinearMap.mem_ker.mpr (congrArg Prod.fst hx), rfl⟩, congrArg Prod.snd hx⟩

variable [Fintype n] [DecidableEq n]
theorem quotient_dimension (h : Data D c) (hs : 2 ≤ s) (hsv : 32 * s ≤ v)
    (hv : 48 * v < Fintype.card n) :
    Module.finrank K (kernelImage D c (show s ≤ v by omega)) = 1 := by
  have l : s ≤ v := by omega
  rw [(Submodule.equivMapOfInjective (evaluate D c v) evaluate_injective
    (kernelImage D c l)).finrank_eq, bridge]
  exact dimension h hs hsv hv

end PersistentTrace.Presentation
