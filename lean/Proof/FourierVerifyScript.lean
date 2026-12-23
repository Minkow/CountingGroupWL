module
public import Proof.FourierVerifyChecks

@[expose] public section

/-!
Concrete proof objects. Every line stores a program and either an
input marker, two earlier addresses and a sign, or one earlier address
and a full multiplier. The input programs are a public finite list.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
open scoped Classical

abbrev Address (L : ℕ) := Fin (L+1)
abbrev Action (X : Type) (w L : ℕ) :=
  Option (Address L × ((Bool × Address L) ⊕ Word X w))
abbrev Line (X : Type) (w L : ℕ) := Word X w × Action X w L

variable {X F : Type} [Field F] {L : ℕ} (C : System X F)
variable (book : List (Word X C.width))

def Inputs : Prop :=
  ∀ c : Word X C.width, C.ax (value F C.order c) ↔ ∃ u ∈ book, value F C.order u = value F C.order c

noncomputable def lines (s : List (Line X C.width L)) : List (Fn X F) :=
  s.map fun p => value F C.order p.1

variable [DecidableEq F]

def run (s : List (Line X C.width L)) (z : Word X C.width) : Action X C.width L → Bool
  | none => book.any fun u => equal F C.order u z
  | some (i,.inl (false,j)) =>
    s[i.val]?.any fun u => s[j.val]?.any fun v => addOK F C.order u.1 v.1 z
  | some (i,.inl (true,j)) =>
    s[i.val]?.any fun u => s[j.val]?.any fun v => subOK F C.order u.1 v.1 z
  | some (i,.inr m) => s[i.val]?.any fun u => mulOK F C.order u.1 m z

def verify : List (Line X C.width L) → Bool
  | [] => true
  | p::s => verify s && (s.all fun u => !(equal F C.order u.1 p.1)) && run C book s p.1 p.2

variable {C book}

omit [DecidableEq F] in
theorem premise {s : List (Line X C.width L)} {i : ℕ} {u : Line X C.width L}
    (h : s[i]? = some u) : value F C.order u.1 ∈ (lines C s).toFinset :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, List.mem_of_getElem? h, rfl⟩)

theorem run_sound (hb : Inputs C book) {s : List (Line X C.width L)}
    {z : Word X C.width} {a : Action X C.width L} (h : run C book s z a = true) :
    C.Rule (lines C s).toFinset (value F C.order z) := by
  have hw := realizes (F := F) C.order z
  rcases a with _ | ⟨i, ⟨_|_,j⟩ | m⟩
  · simp only [run, List.any_eq_true, equal_iff] at h
    exact .ax ((hb z).mpr h) hw
  · simp only [run, Option.any_eq_true, addOK_iff] at h
    obtain ⟨u, hu, v, hv, e⟩ := h
    rw [← e] at hw ⊢
    exact .add (premise hu) (premise hv) hw
  · simp only [run, Option.any_eq_true, subOK_iff] at h
    obtain ⟨u, hu, v, hv, e⟩ := h
    rw [← e] at hw ⊢
    exact .sub (premise hu) (premise hv) hw
  · simp only [run, Option.any_eq_true, mulOK_iff] at h
    obtain ⟨u, hu, e⟩ := h
    rw [← e] at hw ⊢
    exact .mul (premise hu) (realizes _ m) hw

theorem fresh_iff {s : List (Line X C.width L)} {z : Word X C.width} :
    (s.all fun u => !(equal F C.order u.1 z)) = true ↔ value F C.order z ∉ lines C s := by
  simp [List.all_eq_true, ← Bool.not_eq_true, equal_iff, lines]

theorem verify_sound (hb : Inputs C book) {s : List (Line X C.width L)}
    (h : verify C book s = true) : C.Script (lines C s) := by
  induction s with
  | nil => exact .nil
  | cons p s ih =>
    simp only [verify, Bool.and_eq_true, fresh_iff] at h
    exact .cons (ih h.1.1) h.1.2 (run_sound hb h.2)

omit [DecidableEq F] in
theorem locate {s : List (Line X C.width L)} (hs : s.length ≤ L) {f : Fn X F}
    (hf : f ∈ (lines C s).toFinset) :
    ∃ i : Address L, ∃ u, s[i.val]? = some u ∧ value F C.order u.1 = f := by
  obtain ⟨u, hu, e⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  exact ⟨⟨i, by omega⟩, _, List.getElem?_eq_getElem hi, e⟩

theorem run_complete (hb : Inputs C book) {s : List (Line X C.width L)}
    (hs : s.length ≤ L) {f : Fn X F} (h : C.Rule (lines C s).toFinset f)
    {z : Word X C.width} (hz : value F C.order z = f) :
    ∃ a, run C book s z a = true := by
  cases h with
  | ax ha _ =>
    refine ⟨none, ?_⟩
    simp only [run, List.any_eq_true, equal_iff]
    exact (hb z).mp (hz.symm ▸ ha)
  | add l r _ =>
    obtain ⟨i, u, hu, eu⟩ := locate hs l
    obtain ⟨j, v, hv, ev⟩ := locate hs r
    refine ⟨some (i,.inl (false,j)), ?_⟩
    simp only [run, Option.any_eq_true, addOK_iff]
    exact ⟨u, hu, v, hv, by rw [eu, ev, hz]⟩
  | sub l r _ =>
    obtain ⟨i, u, hu, eu⟩ := locate hs l
    obtain ⟨j, v, hv, ev⟩ := locate hs r
    refine ⟨some (i,.inl (true,j)), ?_⟩
    simp only [run, Option.any_eq_true, subOK_iff]
    exact ⟨u, hu, v, hv, by rw [eu, ev, hz]⟩
  | mul l m _ =>
    obtain ⟨i, u, hu, eu⟩ := locate hs l
    obtain ⟨p, ep⟩ := represent m
    refine ⟨some (i,.inr p), ?_⟩
    simp only [run, Option.any_eq_true, mulOK_iff]
    exact ⟨u, hu, by rw [eu, ep, hz]⟩

theorem verify_complete (hb : Inputs C book) {l : List (Fn X F)}
    (h : C.Script l) (hl : l.length ≤ L) :
    ∃ s : List (Line X C.width L), verify C book s = true ∧ lines C s = l := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons l f prev fresh step ih =>
    rw [List.length_cons] at hl
    obtain ⟨s, hv, e⟩ := ih (by omega)
    have hs : s.length ≤ L := by
      rw [← e, lines, List.length_map] at hl
      omega
    obtain ⟨z, hz⟩ := represent step.fits
    rw [← e] at step fresh
    obtain ⟨a, ha⟩ := run_complete hb hs step hz
    refine ⟨(z,a)::s, ?_, ?_⟩
    · simp only [verify, Bool.and_eq_true, fresh_iff]
      exact ⟨⟨hv, hz.symm ▸ fresh⟩, ha⟩
    · change value F C.order z :: lines C s = _
      rw [hz, e]

theorem script_iff (hb : Inputs C book) (l : List (Fn X F)) (hl : l.length ≤ L) :
    C.Script l ↔ ∃ s : List (Line X C.width L),
      verify C book s = true ∧ lines C s = l :=
  ⟨fun h => verify_complete hb h hl, by
    rintro ⟨s, h, rfl⟩
    exact verify_sound hb h⟩

end PersistentTrace.RO.Tape
