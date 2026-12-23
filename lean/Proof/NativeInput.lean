module
public import Proof.PermPrograms
public import Proof.FourierBad
public import Proof.FourierGraphBad

@[expose] public section

/-! Literal inputs to all proof systems. A table exclusion has exactly
three factors, with repetitions; a graph exclusion has exactly two. -/

noncomputable section
namespace PersistentTrace.Native
set_option autoImplicit false
open MvPolynomial Fourier Tests
open scoped Classical
universe u v
variable {A B : Type} [Fintype A] [Fintype B] {F : Type u} [Field F]

inductive Input (extra : MvPolynomial (A × B) F → Prop) : MvPolynomial (A × B) F → Prop
  | boolean (i : A × B) : Input extra (X i * X i - X i)
  | row (a : A) : Input extra ((∑ b : B, X (a,b)) - 1)
  | column (b : B) : Input extra ((∑ a : A, X (a,b)) - 1)
  | rowConflict (a : A) {b c : B} (h : b ≠ c) : Input extra (X (a,b) * X (a,c))
  | columnConflict (b : B) {a c : A} (h : a ≠ c) : Input extra (X (a,b) * X (c,b))
  | forbidden {P} (hp : extra P) : Input extra P

def triple [Group A] [Group B] (P : MvPolynomial (A × B) F) : Prop :=
  ∃ x y z : A × B, ¬ (x.1 * y.1 = z.1 ↔ x.2 * y.2 = z.2) ∧ P = X x * X y * X z

def pair (G : SimpleGraph A) (H : SimpleGraph B) (P : MvPolynomial (A × B) F) : Prop :=
  ∃ x y : A × B, ¬ (G.Adj x.1 y.1 ↔ H.Adj x.2 y.2) ∧ P = X x * X y

abbrev Tables (A B : Type) [Fintype A] [Fintype B] [Group A] [Group B]
    (F : Type u) [Field F] := Input (triple (A := A) (B := B) (F := F))

abbrev Graphs (G : SimpleGraph A) (H : SimpleGraph B) (F : Type u) [Field F] :=
  Input (pair (F := F) G H)

/-- This interface isolates the distinction between a raw input polynomial
and its set of distinct variables. -/
structure Exact (extra : MvPolynomial (A × B) F → Prop)
    (bad : Finset (A × B) → Prop) (r : ℕ) : Prop where
  sub : ∀ {P}, extra P → PermAxiom bad P
  rep : ∀ s, bad s → ∃ m : (A × B) →₀ ℕ, m.support = s ∧ m.degree ≤ r ∧ extra (monomial m 1)

theorem tables_exact [Group A] [Group B] : Exact (triple (A := A) (B := B) (F := F)) TableBad 3 where
  sub := by
    rintro _ ⟨x,y,z,h,rfl⟩
    exact .table x y z h
  rep := by
    rintro _ ⟨x,y,z,rfl,h⟩
    refine ⟨Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single z 1, ?_, ?_, x, y, z, h, ?_⟩
    · rw [Finsupp.support_add_eq_union, Finsupp.support_add_eq_union, Finset.union_assoc]
      ext i
      simp [or_left_comm]
    · simp
    · rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]

theorem graphs_exact (G : SimpleGraph A) (H : SimpleGraph B) : Exact (pair (F := F) G H) (GraphBad G H) 2 where
  sub := by
    rintro _ ⟨x,y,h,rfl⟩
    exact .adjacency x y h
  rep := by
    rintro _ ⟨x,y,rfl,h⟩
    refine ⟨Finsupp.single x 1 + Finsupp.single y 1, ?_, ?_, x, y, h, ?_⟩
    · rw [Finsupp.support_add_eq_union]
      ext i
      simp
    · simp
    · rw [X, X, monomial_mul_monomial, one_mul]

variable {extra : MvPolynomial (A × B) F → Prop} {bad : Finset (A × B) → Prop}
    {D r : ℕ} {P : MvPolynomial (A × B) F}

theorem Exact.include (E : Exact extra bad r) (h : Input extra P) : PermAxiom bad P := by
  cases h with
  | boolean i => exact .boolean i
  | row a => exact .row a
  | column b => exact .column b
  | rowConflict a h => exact .rowConflict a h
  | columnConflict b h => exact .columnConflict b h
  | forbidden h => exact E.sub h

theorem Exact.lower {OK Mult Repl} (E : Exact extra bad r)
    (h : Calculus (Input extra) OK Mult Repl P) : Calculus (PermAxiom bad) OK Mult Repl P := by
  induction h with
  | ax h ok => exact .ax (E.include h) ok
  | lin a b _ _ e ok u v => exact .lin a b u v e ok
  | replace _ e ok u => exact .replace u e ok
  | mul _ h e ok u => exact .mul u h e ok

def Exact.sos (E : Exact extra bad r) (C : SOS (Input extra)) : SOS (PermAxiom (F := F) bad) :=
  { C with ax := fun j => E.include (C.ax j) }

omit [Fintype A] [Fintype B] in
theorem mono_degree (F : Type u) [Field F] (m : (A × B) →₀ ℕ) :
    (monomial m (1 : F)).totalDegree = m.degree :=
  totalDegree_monomial _ one_ne_zero

private theorem timesMono (hP : PC (Input extra) (Degree D) P) (m : (A × B) →₀ ℕ)
    (hD : m.degree + P.totalDegree ≤ D) :
    PC (Input extra) (Degree D) (monomial m 1 * P) := by
  by_cases h : m = 0
  · simpa [h, monomial_zero'] using hP
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
  have hi' : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  let q := m - Finsupp.single i 1
  have e : Finsupp.single i 1 + q = m := add_tsub_cancel_of_le hi'
  have eq : q.degree + 1 = m.degree := by
    simpa [Nat.add_comm] using congrArg Finsupp.degree e
  have ih := timesMono hP q (by omega)
  refine .mul ih ⟨i, rfl⟩ ?_ ?_
  · rw [← mul_assoc, X, monomial_mul_monomial, one_mul, e]
  · exact (totalDegree_mul _ _).trans (by rw [mono_degree]; exact hD)
termination_by m.degree
decreasing_by change q.degree < m.degree; omega

omit [Fintype A] [Fintype B] in
private theorem squarefree {m : (A × B) →₀ ℕ} (h : ∀ i, m i ≤ 1) : exponent m.support = m := by
  ext i
  unfold exponent
  rw [Finsupp.finsetSum_apply]
  by_cases hi : i ∈ m.support
  · rw [Finset.sum_eq_single_of_mem _ hi (by
      intro j _ hj
      simp [hj]), Finsupp.single_eq_same]
    have := Finsupp.mem_support_iff.mp hi
    have := h i
    omega
  · rw [Finset.sum_eq_zero (fun j hj => by
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [hji])]
    exact (Finsupp.notMem_support_iff.mp hi).symm

/-- Ordinary PC can normalize either way. No semantic multilinearization
is used in this proof; each repeated factor is removed by multiplying a
Boolean input axiom by the remaining factors one variable at a time. -/
theorem strip (m : (A × B) →₀ ℕ) (hD : m.degree ≤ D) :
    PC (Input extra) (Degree D) (monomial m 1) ↔
    PC (Input extra) (Degree D) (assignPoly F m.support) := by
  by_cases h : ∀ i, m i ≤ 1
  · rw [assign_monomial, squarefree h]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : Finsupp.single i 2 ≤ m := Finsupp.single_le_iff.mpr hi
  let q := m - Finsupp.single i 2
  let k := q + Finsupp.single i 1
  have e : q + Finsupp.single i 2 = m := tsub_add_cancel_of_le hi'
  have eq : q.degree + 2 = m.degree := by simpa using congrArg Finsupp.degree e
  have ek : k.degree = q.degree + 1 := by simp [k]
  have es : k.support = m.support := by
    rw [← e]
    simp [k, Finsupp.support_add_eq_union]
  have u : (X i * X i - X i : MvPolynomial (A × B) F).totalDegree ≤ 2 := by
    apply (degree_sub _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)
  have hu : PC (Input extra) (Degree D) (X i * X i - X i) :=
    .ax (.boolean i) (u.trans (by omega))
  have hmk : PC (Input extra) (Degree D) (monomial m 1 - monomial k 1) := by
    have a := timesMono hu q (by omega)
    rw [mul_sub, X, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, ← Finsupp.single_add, e] at a
    simpa [k] using a
  rw [← es, ← strip k (by omega)]
  constructor
  · intro a
    exact .lin 1 (-1) a hmk (by simp) (by unfold Degree; rw [mono_degree]; omega)
  · intro a
    exact .lin 1 1 a hmk (by simp) (by unfold Degree; rw [mono_degree]; exact hD)
termination_by m.degree
decreasing_by change k.degree < m.degree; omega

theorem Exact.axiomPC (E : Exact extra bad r) (hr : r ≤ D)
    (h : PermAxiom bad P) (ok : Degree D P) : PC (Input extra) (Degree D) P := by
  cases h with
  | boolean i => exact .ax (.boolean i) ok
  | row a => exact .ax (.row a) ok
  | column b => exact .ax (.column b) ok
  | rowConflict a h => exact .ax (.rowConflict a h) ok
  | columnConflict b h => exact .ax (.columnConflict b h) ok
  | forbidden m h =>
    obtain ⟨n,hn,hnr,hx⟩ := E.rep m.support h
    unfold Degree at ok
    rw [mono_degree] at ok
    rw [strip m ok, ← hn, ← strip n (hnr.trans hr)]
    exact .ax (.forbidden hx) (by unfold Degree; rw [mono_degree]; exact hnr.trans hr)

theorem Exact.pc (E : Exact extra bad r) (hr : r ≤ D) :
    PC (Input extra) (Degree D) P ↔ PC (PermAxiom bad) (Degree D) P := by
  refine ⟨E.lower, fun h => ?_⟩
  induction h with
  | ax h ok => exact E.axiomPC hr h ok
  | lin a b _ _ e ok u v => exact .lin a b u v e ok
  | replace _ e ok u => exact .replace u e ok
  | mul _ h e ok u => exact .mul u h e ok

omit [Fintype A] [Fintype B] in
theorem cube (m : (A × B) →₀ ℕ) : CubeEq (monomial m (1 : F)) (assignPoly F m.support) := by
  intro b
  rw [eval_monomial, one_mul, Finsupp.prod, assignPoly, map_prod]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [eval_X]
  have hn := Finsupp.mem_support_iff.mp hi
  cases he : b i <;> simp [bit, he, zero_pow hn]

theorem Exact.interpreted (E : Exact extra bad r) (f : ((A × B) → Bool) → F) :
    (∃ P, Input extra P ∧ (fun b => eval (bit F b) P) = f) ↔
    (∃ P, PermAxiom bad P ∧ (fun b => eval (bit F b) P) = f) := by
  constructor
  · rintro ⟨P,h,e⟩
    exact ⟨_, E.include h, e⟩
  rintro ⟨P,h,rfl⟩
  cases h with
  | boolean i => exact ⟨_,.boolean i,rfl⟩
  | row a => exact ⟨_,.row a,rfl⟩
  | column b => exact ⟨_,.column b,rfl⟩
  | rowConflict a h => exact ⟨_,.rowConflict a h,rfl⟩
  | columnConflict b h => exact ⟨_,.columnConflict b h,rfl⟩
  | forbidden m h =>
    obtain ⟨n,hn,_,hx⟩ := E.rep m.support h
    refine ⟨_,.forbidden hx,funext fun b => ?_⟩
    rw [cube n b, cube m b, hn]

variable {L : Type v} [Field L] (φ : F →+* L)

theorem map_input (h : PermAxiom bad P) : PermAxiom bad (MvPolynomial.map φ P) := by
  cases h with
  | boolean i => simpa using PermAxiom.boolean (F := L) (bad := bad) i
  | row a => simpa using PermAxiom.row (F := L) (bad := bad) a
  | column b => simpa using PermAxiom.column (F := L) (bad := bad) b
  | rowConflict a h => simpa using PermAxiom.rowConflict (F := L) (bad := bad) a h
  | columnConflict b h => simpa using PermAxiom.columnConflict (F := L) (bad := bad) b h
  | forbidden m h => simpa using PermAxiom.forbidden (F := L) (bad := bad) m h

omit [Fintype A] [Fintype B] in
theorem map_degree (ok : Degree D P) : Degree D (MvPolynomial.map φ P) :=
  by
  unfold Degree at *
  exact le_trans (Finset.sup_mono (support_map_subset φ P)) ok

/-- Extend a prime-field derivation to the actual coefficient field. -/
theorem map_pc (h : PC (PermAxiom bad) (Degree D) P) :
    PC (PermAxiom bad) (Degree D) (MvPolynomial.map φ P) := by
  induction h with
  | ax a ok => exact .ax (map_input φ a) (map_degree φ ok)
  | lin a b _ _ e ok u v =>
    exact .lin (φ a) (φ b) u v (by rw [← e]; simp) (map_degree φ ok)
  | replace _ e ok u => exact .replace u (by rw [e]) (map_degree φ ok)
  | mul _ h e ok u =>
    obtain ⟨i,rfl⟩ := h
    exact .mul u ⟨i,rfl⟩ (by rw [← e]; simp) (map_degree φ ok)

end PersistentTrace.Native
