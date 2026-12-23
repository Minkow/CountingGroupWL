module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
The common permutation axioms, the ordinary and Boolean rules, and
explicit equality SOS certificates. The resource predicates refer to
actual multivariate polynomials. One finite set of exponent vectors
accounts for the distinct monomials of the entire proof.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial
open scoped Classical
universe u
variable {F : Type u} [Field F] {σ A B : Type}

/-- A Boolean valuation of the original bits. -/
def bit (F : Type u) [Field F] (b : σ → Bool) (i : σ) : F :=
  if b i then 1 else 0

/-- Equivalence on the full Boolean cube, independent of the axioms. -/
def CubeEq (P Q : MvPolynomial σ F) : Prop :=
  ∀ b : σ → Bool, eval (bit F b) P = eval (bit F b) Q

def Degree (D : ℕ) (P : MvPolynomial σ F) : Prop := P.totalDegree ≤ D

def Charged (S : Finset (σ →₀ ℕ)) (P : MvPolynomial σ F) : Prop := P.support ⊆ S

/-- Multiplication is charged through the predicate on explicitly supplied
multipliers. Replacements are written separately from products, allowing
a Boolean-reduced output to be charged directly by the last constructor. -/
inductive Calculus (Ax OK Mult : MvPolynomial σ F → Prop)
    (Repl : MvPolynomial σ F → MvPolynomial σ F → Prop) : MvPolynomial σ F → Prop
  | ax {P} (hP : Ax P) (ok : OK P) : Calculus Ax OK Mult Repl P
  | lin {P Q R} (a b : F) (hP : Calculus Ax OK Mult Repl P) (hQ : Calculus Ax OK Mult Repl Q)
      (he : Repl (C a * P + C b * Q) R) (ok : OK R) : Calculus Ax OK Mult Repl R
  | replace {P Q} (hP : Calculus Ax OK Mult Repl P) (he : Repl P Q) (ok : OK Q) :
      Calculus Ax OK Mult Repl Q
  | mul {P Q R} (hP : Calculus Ax OK Mult Repl P) (hQ : Mult Q)
      (he : Repl (Q * P) R) (ok : OK R) : Calculus Ax OK Mult Repl R

/-- Ordinary polynomial calculus, before Boolean reduction. -/
abbrev PC (Ax OK : MvPolynomial σ F → Prop) :=
  Calculus Ax OK (fun Q => ∃ i, Q = X i) Eq

/-- A strengthening of PC allowing equivalence on all Boolean inputs,
in particular Boolean multilinearization, even within a rule. -/
abbrev BooleanPC (Ax OK : MvPolynomial σ F → Prop) :=
  Calculus Ax OK (fun Q => ∃ i, Q = X i) CubeEq

/-- The sparse dynamic rules charge every line, used axiom and multiplier. -/
abbrev Sparse (Ax : MvPolynomial σ F → Prop) (S : Finset (σ →₀ ℕ)) :=
  Calculus Ax (Charged S) (Charged S) CubeEq

lemma PC.toBoolean {Ax OK : MvPolynomial σ F → Prop} {P : MvPolynomial σ F}
    (h : PC Ax OK P) : BooleanPC Ax OK P := by
  induction h with
  | ax hP ok => exact .ax hP ok
  | lin a b _ _ he ok i j => exact .lin a b i j (fun _ => by rw [he]) ok
  | replace _ he ok i => exact .replace i (fun _ => by rw [he]) ok
  | mul _ hQ he ok i => exact .mul i hQ (fun _ => by rw [he]) ok

/-- The proof system's assignment monomials test the indicated set of
bits. Multiplicities may be retained, and are charged by their true
exponent vector. A graph or a table supplies the forbidden sets. -/
inductive PermAxiom [Fintype A] [Fintype B] (bad : Finset (A × B) → Prop) :
    MvPolynomial (A × B) F → Prop
  | boolean (i : A × B) : PermAxiom bad (X i * X i - X i)
  | row (a : A) : PermAxiom bad ((∑ b : B, X (a,b)) - 1)
  | column (b : B) : PermAxiom bad ((∑ a : A, X (a,b)) - 1)
  | rowConflict (a : A) {b c : B} (h : b ≠ c) : PermAxiom bad (X (a,b) * X (a,c))
  | columnConflict (b : B) {a c : A} (h : a ≠ c) : PermAxiom bad (X (a,b) * X (c,b))
  | forbidden (m : (A × B) →₀ ℕ) (h : bad m.support) : PermAxiom bad (monomial m 1)

/-- Explicit equality SOS, with separate lists of bases and of axiom
multiples. No expansion of the squares is used in the size measure. -/
structure SOS (Ax : MvPolynomial σ F → Prop) where
  n : ℕ
  m : ℕ
  base : Fin n → MvPolynomial σ F
  mult : Fin m → MvPolynomial σ F
  used : Fin m → MvPolynomial σ F
  ax : ∀ j, Ax (used j)
  identity : -1 = (∑ i, base i * base i) + ∑ j, mult j * used j

variable {Ax : MvPolynomial σ F → Prop}

def SOS.Charges (C : SOS Ax) (S : Finset (σ →₀ ℕ)) : Prop :=
  (∀ i, Charged S (C.base i)) ∧
    (∀ j, Charged S (C.mult j)) ∧ (∀ j, Charged S (C.used j))

/-- Degree before cancellation, measured separately for every product. -/
def SOS.DegreeLE (C : SOS Ax) (D : ℕ) : Prop :=
  (∀ i, 2 * (C.base i).totalDegree ≤ D) ∧
    (∀ j, (C.mult j).totalDegree + (C.used j).totalDegree ≤ D)

end PersistentTrace.Fourier
