module
public import Proof.PortDiffRank

@[expose] public section

/-! Linear actions on the source row indices. Products in the source
group are ordered. Only after passage to the additive quotient do we
use commutation of differences. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Module
open scoped Classical

variable {A K V R : Type} [Mul A] [Field K] [AddCommGroup V] [AddCommGroup R] [Module K R]

def step (h : A) : Module.End K (A → R) where
  toFun f x := f (x*h) - f x
  map_add' f g := by
    funext x
    simp [add_sub_add_comm]
  map_smul' c f := by funext x; simp [smul_sub]

def onRows : List A → Module.End K (A → R)
  | [] => 1
  | h::l => onRows l * step h

@[simp] theorem step_apply (h : A) (f : A → R) (x : A) :
    step (K := K) h f x = f (x*h) - f x := rfl

@[simp] theorem onRows_nil (f : A → R) : onRows (K := K) [] f = f := rfl

@[simp] theorem onRows_cons (h : A) (l : List A) (f : A → R) :
    onRows (K := K) (h::l) f = onRows (K := K) l (step (K := K) h f) := rfl

theorem onRows_smul (l : List A) (f : A → K) (u : R) (x : A) :
    onRows (K := K) l (fun y => f y • u) x = onRows (K := K) l f x • u := by
  induction l generalizing f with
  | nil => rfl
  | cons h l ih =>
    have he : step (K := K) h (fun y => f y • u) =
        fun y => step (K := K) h f y • u := by
      funext y
      rw [step_apply, step_apply, sub_smul]
    rw [onRows_cons, onRows_cons, he, ih]

/-- A whole string of differences is applied with at most one linear
coefficient per source index, even for a nonabelian source. -/
theorem onRows_sum [Fintype A] (l : List A) (f : A → R) (x : A) :
    onRows (K := K) l f x =
      ∑ y : A, onRows (K := K) l (Pi.single y (1 : K)) x • f y := by
  let g := fun y z : A => ((Pi.single y (1 : K) : A → K) z) • f y
  have h : f = ∑ y, g y := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [g]
    · intro y _ hy
      simp [g, Pi.single_eq_of_ne (Ne.symm hy)]
  calc
    _ = onRows (K := K) l (∑ y, g y) x := congrArg (fun k => onRows (K := K) l k x) h
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun y _ => onRows_smul _ _ _ _

theorem onRows_quotient (q : A → V) (hq : ∀ a b, q (a*b) = q a + q b)
    (l : List A) (f : V → K) :
    onRows (K := K) l (f ∘ q) = iterate (l.map q) f ∘ q := by
  induction l generalizing f with
  | nil => rfl
  | cons h l ih =>
    have he : step (K := K) h (f ∘ q) = diff (q h) f ∘ q := by
      funext x
      simp [hq]
    rw [onRows_cons, he, ih, List.map_cons, iterate_cons]

theorem source_lifts {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (q : A → V) (hq : ∀ a b, q (a*b) = q a + q b)
    (ho : Function.Surjective q) :
    ∃ l : List A, l.length = (p-1) * finrank (ZMod p) V ∧
      onRows (K := ZMod p) l (deltaZero (ZMod p) V ∘ q) = 1 := by
  obtain ⟨t,ht,he⟩ := source_string (p := p) (V := V)
  choose r hr using ho
  refine ⟨t.map r, by rw [List.length_map, ht], ?_⟩
  rw [onRows_quotient q hq, List.map_map, show q ∘ r = id from funext hr, List.map_id, he]
  rfl

/-- A convenient filtration. At a stage with k differences left, use
the entire subspace killed by every k-fold difference. It contains all
differences needed from the paper's forward-generated subspace. -/
def killed (K V : Type) [Field K] [AddCommGroup V] (k : ℕ) : Submodule K (V → K) where
  carrier := {f | ∀ l : List V, l.length = k → iterate l f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro f g hf hg l hl
    rw [map_add, hf _ hl, hg _ hl, add_zero]
  smul_mem' := by
    intro a f hf l hl
    rw [map_smul, hf _ hl, smul_zero]

theorem killed_zero {f : V → K} (hf : f ∈ killed K V 0) : f = 0 := hf [] rfl

theorem killed_step {k : ℕ} {f : V → K} (hf : f ∈ killed K V (k+1)) (v : V) :
    diff v f ∈ killed K V k :=
  fun l hl => hf (v::l) (by simp [hl])

theorem killed_dimension [Fintype V] (k : ℕ) (K : Type) [Field K] :
    finrank K (killed K V k) ≤ Fintype.card V :=
  (killed K V k).finrank_le.trans_eq (finrank_pi _)

end PersistentTrace.Differences
