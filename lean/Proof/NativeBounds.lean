module
public import Proof.NativeInput
public import Proof.ProgramFamilies
public import Proof.FourierFamily

@[expose] public section

/-! The sharp bounds on literal axiom sets. Neither the lower nor the
upper statement silently changes the polynomials when variables coincide. -/
noncomputable section
namespace PersistentTrace.Native
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MvPolynomial Fourier RO
open scoped Classical
universe u
variable {A B : Type} [Fintype A] [Fintype B] {F : Type u} [Field F]
    {bad : Finset (A × B) → Prop} {D r L q : ℕ}

structure Bounds (ax : MvPolynomial (A × B) F → Prop)
    (realAx : MvPolynomial (A × B) ℝ → Prop) (L D : ℕ) : Prop where
  pc : ∀ S, PC ax (Charged S) 1 → L ≤ S.card
  boolean : ∀ S, BooleanPC ax (Charged S) 1 → L ≤ S.card
  sparse : ∀ S, Sparse ax S 1 → L ≤ S.card
  sos : ∀ c : SOS realAx, ∀ S, c.Charges S → L ≤ S.card
  pcUpper : PC ax (fun P => Degree D P ∧ Charged (monomials (A × B) D) P) 1
  sparseUpper : Sparse ax (monomials (A × B) D) 1
  sosUpper : ∃ c : SOS realAx, c.DegreeLE (2*D) ∧ c.Charges (monomials (A × B) (2*D))

theorem bounds {extra : MvPolynomial (A × B) F → Prop}
    {realExtra : MvPolynomial (A × B) ℝ → Prop}
    (e : Exact extra bad r) (t : Exact realExtra bad r)
    (h : Hard F bad L) (a : Tests.Exclude bad D ∅) (hr : r ≤ D) (hd : 1 ≤ D) :
    Bounds (Input extra) (Input realExtra) L D := by
  have hp := (e.pc hr).mpr (a.pc_refutation F)
  have hu := (t.pc hr).mpr (a.pc_refutation ℝ)
  obtain ⟨c, hc⟩ := PC.toSOS Input.boolean hu
  exact ⟨fun S x => h.pc S (e.lower x), fun S x => h.boolean S (e.lower x),
    fun S x => h.sparse S (e.lower x), fun c S x => h.sos (t.sos c) S x,
    hp.monomial_bound, hp.toSparse hd, c, hc, SOS.monomial_bound hc⟩

section Programs
variable {K : Type} [Field K] [Nonempty A] [Nonempty B]

def program (o : RO.Order (A × B)) (w : ℕ) (hw : 1 ≤ w)
    (extra : MvPolynomial (A × B) K → Prop) : RO.System (A × B) K where
  order := o
  width := w
  ax f := ∃ P, Input extra P ∧ interpret P = f
  positive := hw
  boolean := by
    obtain ⟨i⟩ : Nonempty (A × B) := inferInstance
    refine ⟨_, .boolean i, ?_⟩
    ext b; cases h : b i <;> simp [interpret, bit, h]

theorem Exact.system {extra : MvPolynomial (A × B) K → Prop} (e : Exact extra bad r)
    (o : RO.Order (A × B)) (w : ℕ) (hw : 1 ≤ w) :
    program o w hw extra = permutation K o w hw bad := by
  unfold program permutation
  congr 1
  exact funext fun f => propext (e.interpreted f)

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem truncate {X : Type} {C : RO.System X K} {l : List (Fn X K)} {f : Fn X K}
    (h : C.Script l) (hf : f ∈ l) : ∃ u, C.Script (f::u) ∧ (f::u).length ≤ l.length := by
  induction h with
  | nil => simp at hf
  | @cons s g h ha hb ih =>
    rcases List.mem_cons.mp hf with rfl | e
    · exact ⟨_, .cons h ha hb, le_rfl⟩
    obtain ⟨u, hu, hs⟩ := ih e
    exact ⟨u,hu,hs.trans (Nat.le_succ _)⟩

/-- The script ends with the constant one. The system stores most
recent lines first, so the conclusion is the head of the list. -/
def Scripts (extra : MvPolynomial (A × B) K → Prop) (q D : ℕ) : Prop :=
  ∀ o : RO.Order (A × B), ∃ (hw : 1 ≤ room q) (l : List (Fn (A × B) K)),
    (program o (room q) hw extra).Script (1::l) ∧
    (1::l).length ≤ proofLines D (Fintype.card (A × B))

theorem Exact.scripts {extra : MvPolynomial (A × B) K → Prop} (e : Exact extra bad r)
    (h : Short K bad q D) : Scripts extra q D := by
  intro o
  obtain ⟨hw, l, s, h1, hl⟩ := h o
  obtain ⟨u, hu, hs⟩ := truncate s h1
  exact ⟨hw,u,(e.system o _ hw).symm ▸ hu,hs.trans hl⟩
end Programs

section Tables
open Counting Encoding Pattern Family
variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {k : ℕ}

theorem table_bounds (ht : TableBounds F G H k)
    (hc : Fintype.card G = Fintype.card H) (hn : IsEmpty (G ≃* H)) :
    Bounds (Tables G H F) (Tables G H ℝ) (lowerSize k (Fintype.card G))
      (Nat.clog 2 (Fintype.card G)+3) :=
  bounds tables_exact tables_exact (ht.lower TableBad table_sound)
    (table_enumeration hc hn) (by omega) (by omega)

theorem graph_bounds (ht : GraphBounds F G H) (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hn : IsEmpty (G ≃* H)) :
    Bounds (Graphs (Port.graph G) (Port.graph H) F) (Graphs (Port.graph G) (Port.graph H) ℝ)
      (lowerSize portScale (Fintype.card (Port.Vertex G)))
      (max (Nat.clog 2 (Fintype.card G)+3) 8) := by
  apply bounds (graphs_exact _ _) (graphs_exact _ _) ht.lower _ (by omega) (by omega)
  simpa only [Finset.image_empty] using Port.transfer_max hc hg (table_enumeration hc hn)

theorem degree_bounds {E : ℕ} (ht : DegreeLower F G H E) :
    (¬ BooleanPC (Tables G H F) (Degree (degreeCutoff E)) 1) ∧
    ∀ c : SOS (Tables G H ℝ), ¬ c.DegreeLE (degreeCutoff E) :=
  ⟨fun h => (ht TableBad table_sound).1 (tables_exact.lower h),
    fun c h => (ht TableBad table_sound).2 (tables_exact.sos c) h⟩

variable {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [Fintype t]
    [DecidableEq n] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)
    [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]

/-- The opposite characteristic regime. The proof can be taken over the
prime field itself and mapped coefficient by coefficient to any extension. -/
theorem matching (hp : 2 < p) (ha : Data (delta A) cost) (hc : ringChar F = p) :
    PC (Tables (Table A b i 0) (Table A b i 1) F) (Degree (certBudget t)) 1 := by
  let _ := two_ne_zero p hp
  have _ : CharP F p := by rw [← hc]; infer_instance
  have he := ZMod.castHom (n := p) (m := p) dvd_rfl F
  obtain ⟨r⟩ := class_row A b i (Form.naturalScalars_zmod p) ha le_rfl
  have h := r.table (by simp only [Finset.card_empty]; unfold certBudget; omega)
  rw [Tests.assign_empty] at h
  apply (tables_exact.pc (by unfold certBudget; omega)).mpr
  simpa only [map_one] using map_pc he h
end Tables
end PersistentTrace.Native
