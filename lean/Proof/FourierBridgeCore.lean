module
public import Proof.FourierVerifyNative

@[expose] public section

/-!
Changing the representation of a Boolean proof. A line may be assigned
any polynomial with the same values on the entire Boolean cube. A used
input still incurs its literal polynomial support before replacement.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.RO.Bridge
open Fourier MvPolynomial

variable {X F : Type} [Field F]
  {Ax : MvPolynomial X F → Prop} {S : Finset (X →₀ ℕ)}
  {P Q : MvPolynomial X F} {f g t : Fn X F}

def Models (P : MvPolynomial X F) (f : Fn X F) : Prop :=
  ∀ b, eval (bit F b) P = f b

def Covered (S : Finset (X →₀ ℕ)) (f : Fn X F) : Prop :=
  ∃ P : MvPolynomial X F, Charged S P ∧ Models P f

def Literal (Ax : MvPolynomial X F → Prop) (S : Finset (X →₀ ℕ)) (f : Fn X F) : Prop :=
  ∃ P : MvPolynomial X F, Ax P ∧ Charged S P ∧ Models P f

def Derived (Ax : MvPolynomial X F → Prop) (S : Finset (X →₀ ℕ)) (f : Fn X F) : Prop :=
  ∃ P : MvPolynomial X F, Sparse Ax S P ∧ Models P f

theorem Models.cube (hp : Models P f) (hq : Models Q f) : CubeEq P Q :=
  fun b => (hp b).trans (hq b).symm

theorem output_charge (h : Sparse Ax S P) : Charged S P := by
  cases h <;> assumption

theorem Derived.any (h : Derived Ax S f) (hc : Charged S P) (hp : Models P f) :
    Sparse Ax S P := by
  obtain ⟨Q, hQ, hq⟩ := h
  exact .replace hQ (hq.cube hp) hc

theorem Literal.start (h : Literal Ax S f) (c : Covered S f) : Derived Ax S f := by
  obtain ⟨P, ha, hc, hp⟩ := h
  obtain ⟨Q, hd, hq⟩ := c
  exact ⟨Q, .replace (.ax ha hc) (hp.cube hq) hd, hq⟩

theorem Derived.add (hf : Derived Ax S f) (hg : Derived Ax S g)
    (ht : Covered S t) (e : f + g = t) : Derived Ax S t := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  obtain ⟨R,hR,hr⟩ := ht
  refine ⟨R, .lin 1 1 hP hQ ?_ hR, hr⟩
  intro b
  rw [hr, ← e, map_add, map_mul, map_mul, hp, hq]
  simp

theorem Derived.sub (hf : Derived Ax S f) (hg : Derived Ax S g)
    (ht : Covered S t) (e : f - g = t) : Derived Ax S t := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  obtain ⟨R,hR,hr⟩ := ht
  refine ⟨R, .lin 1 (-1) hP hQ ?_ hR, hr⟩
  intro b
  rw [hr, ← e, map_add, map_mul, map_mul, hp, hq]
  simp [sub_eq_add_neg]

theorem Derived.mul (hf : Derived Ax S f) (hg : Covered S g)
    (ht : Covered S t) (e : f * g = t) : Derived Ax S t := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  obtain ⟨R,hR,hr⟩ := ht
  refine ⟨R, .mul hP hQ ?_ hR, hr⟩
  intro b
  rw [hr, ← e, map_mul, hp, hq, mul_comm, Pi.mul_apply]

/-- The all-false input extracts the constant term. This input need
not satisfy any permutation constraints. -/
theorem Models.coeff_one (h : Models P 1) : P.coeff 0 = 1 := by
  have he := h (fun _ => false)
  rw [show bit F (fun _ : X => false) = (fun _ => 0) by ext; simp [bit],
    eval_zero', constantCoeff_eq] at he
  exact he

theorem Covered.one (h : Covered S (1 : Fn X F)) : Charged S (1 : MvPolynomial X F) := by
  obtain ⟨P, hc, hp⟩ := h
  rw [Charged, support_one, Finset.singleton_subset_iff]
  exact hc (mem_support_iff.mpr (by rw [hp.coeff_one]; exact one_ne_zero))

theorem Derived.finish (h : Derived Ax S 1) : Sparse Ax S 1 := by
  have c : Covered S (1 : Fn X F) := by
    obtain ⟨P,hP,hp⟩ := h
    exact ⟨P, output_charge hP, hp⟩
  exact h.any c.one (fun _ => map_one _)

end PersistentTrace.RO.Bridge
