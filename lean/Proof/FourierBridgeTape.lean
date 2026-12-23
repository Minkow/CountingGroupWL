module
public import Proof.FourierBridgeCore

@[expose] public section

/-!
The conversion follows the references in the actual command stream.
In particular it uses precisely the multiplier recorded in a product.
There is no charge for a multiplier that occurs only in some other
derivation of the same Boolean function.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.RO.Bridge
open Fourier MvPolynomial Tape

variable {X F : Type} [Field F] {w L : ℕ}
    {Ax : MvPolynomial X F → Prop} {S : Finset (X →₀ ℕ)}

def Charge (Ax : MvPolynomial X F → Prop) (S : Finset (X →₀ ℕ))
    (o : Order X) (p : Line X w L) : Prop :=
  Covered S (value F o p.1) ∧
  match p.2 with
  | none => Literal Ax S (value F o p.1)
  | some (_, .inl _) => True
  | some (_, .inr m) => Covered S (value F o m)

def Charges (Ax : MvPolynomial X F → Prop) (S : Finset (X →₀ ℕ))
    (o : Order X) (s : List (Line X w L)) : Prop :=
  ∀ p ∈ s, Charge Ax S o p

variable [DecidableEq F] {C : System X F} {book : List (Word X C.width)}
    {s : List (Line X C.width L)}

theorem run_derived {p : Line X C.width L}
    (verified : run C book s p.1 p.2 = true)
    (charge : Charge Ax S C.order p)
    (prev : ∀ u ∈ s, Derived Ax S (value F C.order u.1)) :
    Derived Ax S (value F C.order p.1) := by
  rcases p with ⟨z, _ | ⟨i, ⟨_|_,j⟩ | m⟩⟩
  · exact Literal.start charge.2 charge.1
  · simp only [run, Option.any_eq_true, addOK_iff] at verified
    obtain ⟨u, hu, v, hv, e⟩ := verified
    exact (prev u (List.mem_of_getElem? hu)).add (prev v (List.mem_of_getElem? hv)) charge.1 e
  · simp only [run, Option.any_eq_true, subOK_iff] at verified
    obtain ⟨u, hu, v, hv, e⟩ := verified
    exact (prev u (List.mem_of_getElem? hu)).sub (prev v (List.mem_of_getElem? hv)) charge.1 e
  · simp only [run, Option.any_eq_true, mulOK_iff] at verified
    obtain ⟨u, hu, e⟩ := verified
    exact (prev u (List.mem_of_getElem? hu)).mul (g := value F C.order m) charge.2 charge.1 e

/-- Every stored line has a sparse derivation using the same set S. -/
theorem verify_derived (h : verify C book s = true) (hc : Charges Ax S C.order s) :
    ∀ p ∈ s, Derived Ax S (value F C.order p.1) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [verify, Bool.and_eq_true] at h
    have prev := ih h.1.1 (fun u hu => hc _ (List.mem_cons_of_mem _ hu))
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact run_derived h.2 (hc _ List.mem_cons_self) prev
    · exact prev u hu

theorem line_sparse (h : verify C book s = true) (hc : Charges Ax S C.order s)
    {p : Line X C.width L} (hp : p ∈ s) {P : MvPolynomial X F}
    (hs : Charged S P) (he : Models P (value F C.order p.1)) :
    Sparse Ax S P :=
  (verify_derived h hc _ hp).any hs he

variable [DecidableEq X]

/-- A certificate with a common charged representation refutes the
same literal axioms in the sparse calculus on the very same variables. -/
theorem refute_sparse (h : (refute C book s).ok = true) (hc : Charges Ax S C.order s) :
    Sparse Ax S 1 := by
  rw [refute, Meter.both] at h
  obtain ⟨hv, he⟩ := (Bool.and_eq_true _ _).mp h
  rw [verifyM_ok] at hv
  obtain ⟨l, hl⟩ := (terminal_iff C s).mp he
  have h₁ : (1 : Fn X F) ∈ lines C s := hl.symm ▸ List.mem_cons_self
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h₁
  have hp' := verify_derived hv hc p hp
  rw [e] at hp'
  exact hp'.finish

theorem binary_sparse {u : Bits (proofBits C.order.vars.length C.width L)}
    (h : (binary C book L u).ok = true)
    (hc : Charges Ax S C.order ((deserialize C.order C.width L).run u).val) :
    Sparse Ax S 1 := by
  obtain ⟨s,rfl,hv⟩ := (binary_iff _ _ _ _).mp h
  rw [roundTrip] at hc
  exact refute_sparse hv hc

end PersistentTrace.RO.Bridge
