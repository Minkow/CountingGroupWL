module
public import Proof.GroupTransport
public import Proof.Commutator

@[expose] public section

/-!
# The common block and the input/output pattern

A block index `(j,false)` denotes the first occurrence of the j-th
parameter and `(j,true)` its second occurrence.  This encoding works for
any positive tuple length, with a distinguished first index `b`.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Matrix

abbrev Block (t : Type) := t × Bool
abbrev Vec (K n : Type) := n → K
abbrev Blocks (K n t : Type) := Block t → Vec K n
abbrev Ambient (K n t : Type) := K × Vec K n × Blocks K n t × Blocks K n t

variable {K n t : Type} [Field K]
def putZ : K →ₗ[K] Ambient K n t :=
  LinearMap.inl K _ _
def putX : Vec K n →ₗ[K] Ambient K n t :=
  (LinearMap.inr K K _) ∘ₗ LinearMap.inl K _ _
def putP : Blocks K n t →ₗ[K] Ambient K n t :=
  (LinearMap.inr K K _) ∘ₗ (LinearMap.inr K (Vec K n) _) ∘ₗ LinearMap.inl K _ _
def putQ : Blocks K n t →ₗ[K] Ambient K n t :=
  (LinearMap.inr K K _) ∘ₗ (LinearMap.inr K (Vec K n) _) ∘ₗ LinearMap.inr K _ _
def takeZ : Ambient K n t →ₗ[K] K := LinearMap.fst K _ _
def takeX : Ambient K n t →ₗ[K] Vec K n :=
  (LinearMap.fst K _ _) ∘ₗ (LinearMap.snd K _ _)
def takeP : Ambient K n t →ₗ[K] Blocks K n t :=
  (LinearMap.fst K _ _) ∘ₗ (LinearMap.snd K _ _) ∘ₗ (LinearMap.snd K _ _)
def takeQ : Ambient K n t →ₗ[K] Blocks K n t :=
  (LinearMap.snd K _ _) ∘ₗ (LinearMap.snd K _ _) ∘ₗ (LinearMap.snd K _ _)

@[simp] theorem putZ_apply (z : K) : putZ (n := n) (t := t) z = (z,0,0,0) := rfl
@[simp] theorem putX_apply (x : Vec K n) : putX (t := t) x = (0,x,0,0) := rfl
@[simp] theorem putP_apply (p : Blocks K n t) : putP p = (0,0,p,0) := rfl
@[simp] theorem putQ_apply (q : Blocks K n t) : putQ q = (0,0,0,q) := rfl
@[simp] theorem takeZ_apply (w : Ambient K n t) : takeZ w = w.1 := rfl
@[simp] theorem takeX_apply (w : Ambient K n t) : takeX w = w.2.1 := rfl
@[simp] theorem takeP_apply (w : Ambient K n t) : takeP w = w.2.2.1 := rfl
@[simp] theorem takeQ_apply (w : Ambient K n t) : takeQ w = w.2.2.2 := rfl

variable [DecidableEq t]
def p (i : Block t) : Vec K n →ₗ[K] Ambient K n t :=
  putP ∘ₗ LinearMap.single K (fun _ => Vec K n) i
def q (i : Block t) : Vec K n →ₗ[K] Ambient K n t :=
  putQ ∘ₗ LinearMap.single K (fun _ => Vec K n) i

theorem p_apply (i : Block t) (x : Vec K n) : p i x = (0,0,Pi.single i x,0) := rfl
theorem q_apply (i : Block t) (x : Vec K n) : q i x = (0,0,0,Pi.single i x) := rfl

def sigma (b : t) : Vec K n →ₗ[K] Blocks K n t :=
  -LinearMap.single K (fun _ => Vec K n) (b,true)

variable [Fintype n]
local notation "M" => Matrix n n K
variable (A : t → Matrix n n K)
def p₀ : Vec K n →ₗ[K] Blocks K n t :=
  LinearMap.pi fun i => if i.2 then (A i.1).mulVecLin else LinearMap.id

omit [DecidableEq t] in
@[simp] theorem p₀_left (x : Vec K n) (i : t) : p₀ A x (i,false) = x := rfl
omit [DecidableEq t] in
@[simp] theorem p₀_right (x : Vec K n) (i : t) :
    p₀ A x (i,true) = A i *ᵥ x := rfl

def R (U : t → M) : Blocks K n t →ₗ[K] Blocks K n t :=
  LinearMap.pi fun i => (U i.1).mulVecLin ∘ₗ LinearMap.proj i
omit [DecidableEq t] in
@[simp] theorem R_apply (U : t → M) (w : Blocks K n t) (i : Block t) :
    R U w i = U i.1 *ᵥ w i := rfl

@[simp] theorem R_single (U : t → M) (i : Block t) (x : Vec K n) :
    R U (Pi.single i x) = Pi.single i (U i.1 *ᵥ x) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

variable [Fintype t]

omit [Fintype n] in
theorem decompose (w : Ambient K n t) :
    w = putZ w.1 + putX w.2.1 + (∑ i, p i (w.2.2.1 i)) + ∑ i, q i (w.2.2.2 i) := by
  have a (f : Blocks K n t) : ∑ i, p i (f i) = putP f := by
    change ∑ i, putP (Pi.single i (f i)) = putP f
    rw [← map_sum, Finset.univ_sum_single]
  have d (f : Blocks K n t) : ∑ i, q i (f i) = putQ f := by
    change ∑ i, putQ (Pi.single i (f i)) = putQ f
    rw [← map_sum, Finset.univ_sum_single]
  rw [a,d]
  simp

def read : Blocks K n t →ₗ[K] Vec K n :=
  ∑ i, ((A i).mulVecLin ∘ₗ LinearMap.proj (φ := fun _ : Block t => Vec K n) (i,false) - LinearMap.proj (φ := fun _ : Block t => Vec K n) (i,true))

omit [DecidableEq t] in
theorem read_apply (w : Blocks K n t) :
    read A w = ∑ i, (A i *ᵥ w (i,false) - w (i,true)) := by
  simp [read, LinearMap.sum_apply]

@[simp] theorem read_sigma (b : t) (x : Vec K n) : read A (sigma b x) = x := by
  rw [read_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp [sigma]
  · intro j _ h
    simp [sigma, h]

omit [DecidableEq t] in
theorem output (U : t → M) (x : Vec K n) :
    read A (R U (p₀ A x)) = boundary A U *ᵥ x := by
  rw [read_apply]
  change _ = (∑ i, (A i * U i - U i * A i)) *ᵥ x
  simp [sum_mulVec, sub_mulVec, mulVec_mulVec]

def label (b : t) (E : M) (η : K) : Label K (Ambient K n t) (Vec K n) where
  z := putZ 1
  v := putX + (putP ∘ₗ p₀ A) + (putQ ∘ₗ sigma b ∘ₗ (η • E.mulVecLin))
  zz := takeZ
  proj := takeX
  zz_z := rfl
  zz_v x := by simp
  proj_z := rfl
  proj_v x := by simp

omit [Fintype t] in
theorem label_v (b : t) (E : M) (η : K) (x : Vec K n) :
    (label A b E η).v x = (0,x,p₀ A x, sigma b (η • (E *ᵥ x))) := by
  simp [label]

/-- Data for the triangular normal form. The constraint `read A ∘ F = 0`
is independent of the scalars and will be imposed separately. -/
structure Normal (K n t : Type) [Field K] where
  ζ : K
  D : Vec K n →ₗ[K] Vec K n
  α : K
  δ : K
  U : t → Matrix n n K
  F : Vec K n →ₗ[K] Blocks K n t

namespace Normal
variable (g : Normal K n t)
def act : Ambient K n t →ₗ[K] Ambient K n t where
  toFun x := (g.ζ * x.1, g.D x.2.1, g.α • x.2.2.1,
    g.δ • x.2.2.2 + R g.U x.2.2.1 + g.F x.2.1)
  map_add' u v := by simp [mul_add, smul_add]; abel
  map_smul' a u := by
    simp [smul_add, smul_comm g.α a, smul_comm g.δ a, mul_left_comm g.ζ a]

omit [DecidableEq t] [Fintype t] in
theorem act_apply (x : Ambient K n t) :
    g.act x = (g.ζ * x.1, g.D x.2.1, g.α • x.2.2.1,
      g.δ • x.2.2.2 + R g.U x.2.2.1 + g.F x.2.1) := rfl

omit [DecidableEq t] [Fintype t] in
theorem act_Z (x : K) : g.act (putZ x) = putZ (g.ζ * x) := by simp [act_apply]
omit [DecidableEq t] [Fintype t] in
theorem act_X (x : Vec K n) : g.act (putX x) = putX (g.D x) + putQ (g.F x) := by
  simp [act_apply]
omit [DecidableEq t] [Fintype t] in
theorem act_Q (x : Blocks K n t) : g.act (putQ x) = putQ (g.δ • x) := by
  simp [act_apply]
omit [Fintype t] in
theorem act_p (i : Block t) (x : Vec K n) :
    g.act (p i x) = p i (g.α • x) + q i (g.U i.1 *ᵥ x) := by
  rw [map_smul]
  simp [act_apply, p_apply, q_apply]
omit [Fintype t] in
theorem act_q (i : Block t) (x : Vec K n) :
    g.act (q i x) = q i (g.δ • x) := by
  rw [map_smul]
  simp [act_apply, q_apply]

end Normal
end PersistentTrace.Encoding.Pattern
