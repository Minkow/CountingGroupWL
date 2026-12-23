module
public import Proof.FourierVerifyBits
public import Proof.NativeInput

@[expose] public section

/-! Public input programs constructed directly from the permutation
instance. There is no search through all programs of a given width. -/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
open Fourier

variable {X : Type} {w : ℕ}

def sign (b : Bool) : Sign := (b,false)

def blank (X : Type) (w : ℕ) : Word X w :=
  (fun _ => sign false, fun _ _ _ _ => sign false, fun _ => sign false)

def gate [DecidableEq X] (w : ℕ) (s : Finset X) : Word X w :=
  (fun i => sign (decide (i.val = 0)),
    fun x b _ j => sign (decide (j.val = 0 ∧ (x ∈ s → b = true))),
    fun _ => sign true)

/-- The state 0 carries the constant 1. State 1 accumulates the
selected bits and has final entry -1. -/
def equation (w : ℕ) (p : X → Bool) : Word X w :=
  (fun i => sign (decide (i.val = 1)),
    fun x b i j => sign (decide (j = i ∨
      (i.val = 1 ∧ j.val = 0 ∧ p x = true ∧ b = true))),
    fun i => (true, decide (i.val = 1)))

variable (F : Type) [Field F] (o : Order X)

theorem read_sign (b : Bool) : read F (sign b) = if b then 1 else 0 := by
  cases b <;> rfl

@[simp] theorem blank_value (w : ℕ) : value F o (blank X w) = 0 := by
  ext b
  simp [value, Machine.eval, machine, blank, read, sign]

theorem gate_value [DecidableEq X] (hw : 1 ≤ w) (s : Finset X) :
    value F o (gate w s) = mask F s := by
  let z : Fin w := ⟨0, hw⟩
  let P := machine F (gate w s)
  have ez (i : Fin w) : i.val = 0 ↔ i = z := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  ext b
  have e (l : List X) : P.walk b l z =
      if ∀ x ∈ l, x ∈ s → b x = true then 1 else 0 := by
    induction l with
    | nil => simp [P, Machine.walk, machine, gate, read_sign]
    | cons x l ih =>
      rw [Machine.walk, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
      · change read F (sign (decide (z.val = 0 ∧ (x ∈ s → b x = true)))) * _ = _
        simp only [read_sign, decide_eq_true_eq, ez, true_and, ih, List.forall_mem_cons]
        split_ifs <;> simp_all
      · intro i _ hi
        simp [P, machine, gate, read_sign, ez, hi]
  change (∑ i, P.start i * P.walk b o.vars i) = _
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [e, show P.start z = 1 from by simp [P, machine, gate, read_sign, ez]]
    simp [mask, o.complete]
  · intro i _ hi
    simp [P, machine, gate, read_sign, ez, hi]

theorem equation_value [Fintype X] (hw : 2 ≤ w) (p : X → Bool) :
    value F o (equation w p) =
      fun b => (∑ x, if p x then bit F b x else 0) - 1 := by
  let z : Fin w := ⟨0, by omega⟩
  let u : Fin w := ⟨1, hw⟩
  let P := machine F (equation w p)
  have ez (i : Fin w) : i.val = 0 ↔ i = z := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have eu (i : Fin w) : i.val = 1 ↔ i = u := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hzu : z ≠ u := by intro h; have he : (0:ℕ) = 1 := congrArg Fin.val h; contradiction
  ext b
  let f := fun x => if p x then bit F b x else 0
  have e (l : List X) : P.walk b l z = 1 ∧ P.walk b l u = (l.map f).sum - 1 := by
    induction l with
    | nil =>
      simp [P, Machine.walk, machine, equation, read, z, u]
    | cons x l ih =>
      have hu (j : Fin w) : P.step x (b x) u j =
          (if j = u then 1 else 0) + (if j = z then f x else 0) := by
        by_cases hj : j = u
        · subst j
          simp [P, machine, equation, read_sign, hzu.symm]
        simp [P, machine, equation, read_sign, eu, ez, f, hj, bit, ite_and]
      have hz (j : Fin w) : P.step x (b x) z j = if j = z then 1 else 0 := by
        simp [P, machine, equation, read_sign, eu, hzu]
      rw [Machine.walk, Machine.walk]
      simp only [hz, hu, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih.1, ih.2, List.map_cons, List.sum_cons]
      constructor
      · trivial
      · abel
  change (∑ i, P.start i * P.walk b o.vars i) = _
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [(e o.vars).2, o.sum]
    simp [P, machine, equation, read_sign, eu, f]
  · intro i _ hi
    simp [P, machine, equation, read_sign, eu, hi]

variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (ord : Order (A × B))

def rowTape (B : Type) (w : ℕ) (a : A) : Word (A × B) w :=
  equation w (fun x => decide (x.1 = a))

def columnTape (A : Type) (w : ℕ) (b : B) : Word (A × B) w :=
  equation w (fun x => decide (x.2 = b))

def clash (x y : A × B) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)

def conflicts : List (Finset (A × B)) :=
  ((ord.vars ×ˢ ord.vars).filter (fun z =>
      decide ((z.1.1 = z.2.1 ∧ z.1.2 ≠ z.2.2) ∨ (z.1.1 ≠ z.2.1 ∧ z.1.2 = z.2.2)))).map
    (fun z => {z.1,z.2})

theorem conflicts_iff (t : Finset (A × B)) :
    t ∈ conflicts ord ↔ ∃ x y, clash x y ∧ {x,y} = t := by
  simp [conflicts, List.mem_product, Prod.exists, ord.complete, clash]

theorem conflicts_size : (conflicts ord).length ≤ ord.vars.length^2 := by
  rw [conflicts, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_product, sq])

def inputs (w : ℕ) (extra : List (Finset (A × B))) : List (Word (A × B) w) :=
  blank _ w ::
    (ord.vars.map (fun x => rowTape B w x.1) ++ ord.vars.map (fun x => columnTape A w x.2) ++
      ((conflicts ord ++ extra).map (gate w)))

theorem inputs_size (w : ℕ) (extra : List (Finset (A × B))) :
    (inputs ord w extra).length ≤
      1 + 2*ord.vars.length + ord.vars.length^2 + extra.length := by
  simp only [inputs, List.length_cons, List.length_append, List.length_map]
  have := conflicts_size ord
  omega

section
open MvPolynomial
variable [Fintype A] [Fintype B]

omit [DecidableEq B] in
theorem rowTape_value (hw : 2 ≤ w) (a : A) :
    value F ord (rowTape B w a) =
      interpret ((∑ b : B, MvPolynomial.X (a,b)) - 1) := by
  rw [rowTape, equation_value F ord hw]
  ext b
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [interpret]

omit [DecidableEq A] in
theorem columnTape_value (hw : 2 ≤ w) (b : B) :
    value F ord (columnTape A w b) =
      interpret ((∑ a : A, MvPolynomial.X (a,b)) - 1) := by
  rw [columnTape, equation_value F ord hw]
  ext a
  rw [Fintype.sum_prod_type]
  simp [interpret]

omit [Fintype A] [Fintype B] in
theorem pair_value (hw : 1 ≤ w) (x y : A × B) :
    value F ord (gate w {x,y}) = interpret (MvPolynomial.X x * MvPolynomial.X y) := by
  rw [gate_value F ord hw, mask_insert, mask_single]
  ext b
  simp [lit, interpret]

omit [Fintype A] [Fintype B] in
theorem extra_value (hw : 1 ≤ w) (m : A × B →₀ ℕ) :
    value F ord (gate w m.support) = interpret (monomial m 1) := by
  rw [gate_value F ord hw, ← interpret_assign]
  exact funext fun b => (Native.cube m b).symm

variable [Nonempty A] [Nonempty B] {bad : Finset (A × B) → Prop}
    {extra : List (Finset (A × B))}

theorem inputs_exact (hw : 1 ≤ w) (hw' : 2 ≤ w)
    (h : ∀ s, s ∈ extra ↔ bad s) :
    Inputs (permutation F ord w hw bad) (inputs ord w extra) := by
  intro c
  change (∃ P, PermAxiom bad P ∧ interpret P = value F ord c) ↔
    ∃ u ∈ inputs ord w extra, value F ord u = value F ord c
  constructor
  · rintro ⟨P, hp, he⟩
    rw [← he]
    simp only [inputs, List.mem_cons, List.mem_append, List.mem_map]
    cases hp with
    | boolean i =>
      refine ⟨blank _ _, Or.inl rfl, ?_⟩
      rw [blank_value]
      ext b
      cases hb : b i <;> simp [interpret, bit, hb]
    | row a =>
      obtain ⟨b⟩ := (inferInstance : Nonempty B)
      exact ⟨_, Or.inr (.inl (.inl ⟨(a,b), ord.complete _, rfl⟩)), rowTape_value F ord hw' a⟩
    | column b =>
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨_, Or.inr (.inl (.inr ⟨(a,b), ord.complete _, rfl⟩)), columnTape_value F ord hw' b⟩
    | @rowConflict a b c hbc =>
      refine ⟨_, Or.inr (.inr ⟨_, Or.inl ?_, rfl⟩), pair_value F ord hw (a,b) (a,c)⟩
      exact (conflicts_iff _ _).mpr ⟨(a,b), (a,c), Or.inl ⟨rfl,hbc⟩, rfl⟩
    | @columnConflict b a c hac =>
      refine ⟨_, Or.inr (.inr ⟨_, Or.inl ?_, rfl⟩), pair_value F ord hw (a,b) (c,b)⟩
      exact (conflicts_iff _ _).mpr ⟨(a,b), (c,b), Or.inr ⟨hac,rfl⟩, rfl⟩
    | forbidden m hm =>
      exact ⟨_, Or.inr (.inr ⟨_, Or.inr ((h _).mpr hm), rfl⟩), extra_value F ord hw m⟩
  · rintro ⟨u, hu, e⟩
    rw [← e]
    simp only [inputs, List.mem_cons, List.mem_append, List.mem_map] at hu
    rcases hu with rfl | ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨s, (hs | hs), rfl⟩)
    · rw [blank_value]
      exact (permutation F ord w hw bad).boolean
    · exact ⟨_, .row x.1, (rowTape_value F ord hw' x.1).symm⟩
    · exact ⟨_, .column x.2, (columnTape_value F ord hw' x.2).symm⟩
    · obtain ⟨⟨a,b⟩, ⟨c,d⟩, hc, rfl⟩ := (conflicts_iff _ _).mp hs
      rw [pair_value F ord hw]
      change (a = c ∧ b ≠ d) ∨ (a ≠ c ∧ b = d) at hc
      rcases hc with ⟨rfl, hn⟩ | ⟨hn, rfl⟩
      · exact ⟨_, .rowConflict a hn, rfl⟩
      · exact ⟨_, .columnConflict b hn, rfl⟩
    · refine ⟨Tests.assignPoly F s, ?_, ?_⟩
      · rw [Tests.assign_monomial]
        exact .forbidden _ (by rw [Tests.exponent_support]; exact (h _).mp hs)
      · rw [gate_value F ord hw, interpret_assign]

end
end PersistentTrace.RO.Tape
