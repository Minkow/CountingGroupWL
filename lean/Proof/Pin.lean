module
public import Proof.PermPrograms

@[expose] public section

/-! Substitution without a Boolean restriction rule. A pinned transition
is a new program. The proof uses differences of two such programs as
explicit multipliers, with equality checked on the entire cube. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open PersistentTrace.RO.System
variable {X F : Type} [Field F]

def force (s : Finset X) (c b : X → Bool) : X → Bool :=
  fun x => if x ∈ s then c x else b x

def fixed (f : Fn X F) (s : Finset X) (c : X → Bool) : Fn X F :=
  fun b => f (force s c b)

def pin (f : Fn X F) (x : X) (u : Bool) : Fn X F := fixed f {x} (fun _ => u)

def Machine.fixed {T : Type} (P : Machine X F T) (s : Finset X) (c : X → Bool) : Machine X F T :=
  { P with
    step := fun x b => P.step x (if x ∈ s then c x else b)
    step_ok := fun x _ i j => P.step_ok x _ i j }

theorem Width.fixed {o : Order X} {n : ℕ} {f : Fn X F} (h : Width o n f)
    (s : Finset X) (c : X → Bool) : Width o n (RO.fixed f s c) := by
  obtain ⟨T, hT, P, hp, rfl⟩ := h
  refine ⟨T, hT, P.fixed s c, hp, ?_⟩
  ext b
  have e (l : List X) (i : T) :
      (P.fixed s c).walk b l i = P.walk (force s c b) l i := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih => simp only [Machine.walk, ih]; rfl
  simp only [Machine.eval, RO.fixed, e]
  rfl

theorem Width.pin {o : Order X} {n : ℕ} {f : Fn X F} (h : Width o n f)
    (x : X) (u : Bool) : Width o n (RO.pin f x u) := h.fixed _ _

omit [Field F] in
@[simp] theorem fixed_empty (f : Fn X F) (c : X → Bool) : fixed f ∅ c = f := by
  ext b; apply congrArg f; ext i; simp [force]

omit [Field F] in
theorem fixed_insert [DecidableEq X] (f : Fn X F) (s : Finset X) (c : X → Bool)
    (x : X) (h : x ∉ s) : fixed f (insert x s) c = pin (fixed f s c) x (c x) := by
  ext b
  apply congrArg f
  ext i
  by_cases hi : i = x <;> simp [force, hi, h]

def constBit (F : Type) [Field F] (v : Bool) : Fn X F := if v then 1 else 0

omit [Field F] in
theorem pin_eq (f : Fn X F) (x : X) (b : X → Bool) : pin f x (b x) b = f b := by
  apply congrArg f
  ext i
  by_cases hi : i = x <;> simp [force, hi]

theorem difference (f : Fn X F) (x : X) (c : Bool) :
    (lit F x - constBit F c) * (pin f x true - pin f x false) = f - pin f x c := by
  ext b
  have h := pin_eq f x b
  cases c <;> cases hx : b x <;>
    simp only [hx, Pi.mul_apply, Pi.sub_apply, lit, Fourier.bit, constBit] at h ⊢ <;>
    simp [h]

variable {C : System X F} {S : Pool X F} {n v : ℕ} {f M : Fn X F}

/-- The telescoping sum stores just the original and the current test. -/
theorem substitute (hw : Width C.order v f) (hm : Width C.order 1 M)
    (hv : 2*v ≤ C.width) (s : Finset X) (c : X → Bool)
    (hc : ∀ x ∈ s, C.Cost S n (M * (lit F x - constBit F (c x)))) :
    C.Cost S (1 + s.card * (n+2)) (M * (f - fixed f s c)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cost.zero C S
  | @insert x s hx ih =>
    have h₀ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    let g := fixed f s c
    have hg : Width C.order v g := hw.fixed _ _
    have dh := (hg.pin x true).sub (hg.pin x false)
    have h₁ := (hc x (Finset.mem_insert_self _ _)).mul (dh.mono (by omega))
      (by rw [mul_assoc, difference]; exact (hm.mul (hg.sub (hg.pin x (c x)))).mono (by omega))
    rw [mul_assoc, difference] at h₁
    have e : M * (f - fixed f s c) + M * (g - pin g x (c x)) =
        M * (f - fixed f (insert x s) c) := by
      rw [fixed_insert f s c x hx, ← mul_add, sub_add_sub_cancel]
    have h₂ := h₀.add h₁ (by rw [e]; exact (hm.mul (hw.sub (hw.fixed _ _))).mono (by omega))
    rw [e] at h₂
    rw [Finset.card_insert_of_notMem hx, Nat.add_mul, one_mul]
    exact h₂.mono (by omega)

theorem substitute_zero (hw : Width C.order v f) (hm : Width C.order 1 M)
    (hv : 2*v ≤ C.width) (s : Finset X) (c : X → Bool)
    (hc : ∀ x ∈ s, C.Cost S n (M * (lit F x - constBit F (c x))))
    (hz : ∀ b, (∀ x ∈ s, b x = c x) → f b = 0) :
    C.Cost S (1 + s.card * (n+2)) (M * f) := by
  have he : fixed f s c = 0 := funext fun b => hz _ (by intro x hx; simp [force, hx])
  simpa only [he, sub_zero] using substitute hw hm hv s c hc

end PersistentTrace.RO
