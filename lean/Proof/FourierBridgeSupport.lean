module
public import Proof.FourierBridgeExpand
public import Proof.FourierBridgeTape

@[expose] public section

/-!
Compute the charged set of a concrete command list. For each input,
include one original axiom giving the indicated Boolean function.
For every line and multiplier, use the supplied polynomial map. The
machine expansion is one valid choice of this map.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.RO.Bridge
open Fourier MvPolynomial Tape
open scoped Classical

variable {X F : Type} [Field F] {w L : ℕ}

def localSupport (poly raw : Word X w → MvPolynomial X F) (p : Line X w L) :
    Finset (X →₀ ℕ) :=
  (poly p.1).support ∪
    match p.2 with
    | none => (raw p.1).support
    | some (_, .inl _) => ∅
    | some (_, .inr m) => (poly m).support

def supportSet (poly raw : Word X w → MvPolynomial X F) (s : List (Line X w L)) :
    Finset (X →₀ ℕ) :=
  s.toFinset.biUnion (localSupport poly raw)

theorem mem_supportSet (poly raw : Word X w → MvPolynomial X F)
    {p : Line X w L} {s : List (Line X w L)} (hp : p ∈ s) :
    localSupport poly raw p ⊆ supportSet poly raw s :=
  fun _ h => Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,h⟩

variable {C : System X F} {Ax : MvPolynomial X F → Prop}
    {book : List (Word X C.width)} {s : List (Line X C.width L)}

def FromInputs (C : System X F) (Ax : MvPolynomial X F → Prop) :=
  ∀ f, C.ax f → ∃ P, Ax P ∧ Models P f

def original (src : FromInputs C Ax) (u : Word X C.width) : MvPolynomial X F :=
  if h : C.ax (value F C.order u) then (src _ h).choose else 0

theorem original_spec (src : FromInputs C Ax) (u : Word X C.width)
    (h : C.ax (value F C.order u)) :
    Ax (original src u) ∧ Models (original src u) (value F C.order u) := by
  rw [original, dite_eq_left h]
  exact (src _ h).choose_spec

/-- Union of the literal inputs and the squarefree expansions of all
stored lines and all explicitly supplied product programs. -/
def footprint (src : FromInputs C Ax) (s : List (Line X C.width L)) :=
  supportSet (program F C.order) (original src) s

variable [DecidableEq F]
theorem inputs_used (hb : Inputs C book) (hv : verify C book s = true) :
    ∀ p ∈ s, p.2 = none → C.ax (value F C.order p.1) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [verify, Bool.and_eq_true] at hv
    intro u hu e
    rcases List.mem_cons.mp hu with rfl | hu
    · have ht := hv.2
      rw [e] at ht
      simp only [run, List.any_eq_true, equal_iff] at ht
      exact (hb _).mpr ht
    · exact ih hv.1.1 _ hu e

theorem support_charges {poly raw : Word X C.width → MvPolynomial X F}
    (hb : Inputs C book) (hv : verify C book s = true)
    (hp : ∀ u, Models (poly u) (value F C.order u))
    (hr : ∀ u, C.ax (value F C.order u) → Ax (raw u) ∧ Models (raw u) (value F C.order u)) :
    Charges Ax (supportSet poly raw s) C.order s := by
  intro p hm
  have hs := mem_supportSet poly raw hm
  refine ⟨⟨poly p.1, ?_, hp _⟩, ?_⟩
  · exact fun _ h => hs (Finset.mem_union_left _ h)
  · rcases p with ⟨u, _ | ⟨i, _ | m⟩⟩
    · obtain ⟨ha,he⟩ := hr u (inputs_used hb hv _ hm rfl)
      exact ⟨raw u,ha,fun _ h => hs (Finset.mem_union_right _ h),he⟩
    · trivial
    · exact ⟨poly m,fun _ h => hs (Finset.mem_union_right _ h),hp _⟩

theorem footprint_charges (src : FromInputs C Ax) (hb : Inputs C book)
    (hv : verify C book s = true) :
    Charges Ax (footprint src s) C.order s :=
  support_charges hb hv (program_models F C.order) (original_spec src)

variable [DecidableEq X]

theorem footprint_sparse (src : FromInputs C Ax) (hb : Inputs C book)
    (h : (refute C book s).ok = true) : Sparse Ax (footprint src s) 1 := by
  apply refute_sparse h
  apply footprint_charges src hb
  rw [← verifyM_ok]
  exact ((Bool.and_eq_true _ _).mp h).1

end PersistentTrace.RO.Bridge
