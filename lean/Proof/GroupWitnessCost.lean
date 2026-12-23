module
public import Proof.GroupWitnessCostFamily
public import Proof.GroupWitnessCostPC
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partner enumeration in the Gram branch of the 18-slot construction

The local result derives the vanishing of one assignment bit. The two
script lengths include the small word-test library. They exclude later
central-line reasoning, guarded transfers and additive elimination.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
set_option exponentiation.threshold 512
open Encoding Encoding.Pattern Counting Fourier RO
open scoped Classical

section Arithmetic
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {m : ℕ}

/-- Only triples index the library, and each is compressed at degree
five before it is reused at the terminals. -/
theorem pc_pool (ha : Fintype.card P ≤ m) (hb : Fintype.card Q ≤ m) :
    PCWork.poolCost (Fintype.card (P × Q)) ≤ 1122 * m^26 := by
  have hm : 1 ≤ m := lt_of_lt_of_le Fintype.card_pos ha
  let M := Fintype.card (P × Q)
  have hM : M ≤ m^2 := by
    unfold M
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul ha hb
  have h₁ : M + 1 ≤ 2*m^2 := by
    rw [two_mul]
    exact Nat.add_le_add hM (Nat.one_le_pow _ _ hm)
  have h₂ : (M+1)^5 ≤ 32*m^10 :=
    (Nat.pow_le_pow_left h₁ 5).trans_eq (by ring)
  have h₃ : (M+1)^5 + 2 ≤ 34*m^10 := by
    have hten : 1 ≤ m^10 := Nat.one_le_pow _ _ hm
    omega
  have h₄ : PC.budget M 5 ≤ 1122*m^20 := by
    have hmul : (M+1)^5*((M+1)^5+2) ≤ 1088*m^20 :=
      (Nat.mul_le_mul h₂ h₃).trans_eq (by ring)
    have hle : m^10 ≤ m^20 := Nat.pow_le_pow_right hm (by decide)
    have hten : 1 ≤ m^10 := Nat.one_le_pow _ _ hm
    unfold PC.budget
    dsimp only
    omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hM 3) h₄).trans_eq (by ring)

theorem pc_lines (ha : Fintype.card P ≤ m) (hb : Fintype.card Q ≤ m)
    {N : ℕ} (hn : N ≤ 403*m^402) :
    PCWork.poolCost (Fintype.card (P × Q)) + (403+5)*N ≤ 165546*m^402 := by
  have hp := (pc_pool ha hb).trans
    (Nat.mul_le_mul_left 1122 (Nat.pow_le_pow_right (lt_of_lt_of_le Fintype.card_pos ha)
      (show 26 ≤ 402 by decide)))
  omega

end Arithmetic

/-- A local exclusion of one assignment bit, with two explicit script
bounds. The proof field L can differ from the group's scalar field. -/
structure TestProof {P Q : Type} [Group P] [Group Q] [Fintype P] [Fintype Q]
    (L : Type) [Field L] (o : RO.Order (P × Q)) (c : P × Q) (m : ℕ) : Prop where
  excluded : Exclude TableBad 403 {c}
  ordinary : ∃ p, PC.Script (PermAxiom (F := L) TableBad) 403 p ∧
    p.length ≤ 165546*m^402 ∧ MvPolynomial.X c ∈ p
  boolean : ∃ p, (permutation L o 3 (by decide) TableBad).Script p ∧
    p.length ≤ 2207*m^402 ∧ lit L c ∈ p

section Trees
variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I]
    {i : I} {r : K} {z : F.G Y l'} [NeZero (2 : K)]
    [Fintype (F.G Y l)] [Fintype (F.G Y l')] {m : ℕ}

theorem source_rank_test (L : Type) [Field L] (o : RO.Order (F.G Y l × F.G Y l'))
    (hK : Form.NaturalScalars K) (hr : r ≠ 0) (hn : ¬ Admits i z)
    (hi : 2 * F.tag i ≤ 402)
    (ha : Fintype.card (F.G Y l) ≤ m) (hb : Fintype.card (F.G Y l') ≤ m) :
    ∃ tree : Rows F Y l i r z 403,
      tree.leaves = Fintype.card (F.G Y l') ^ (2 * F.tag i) ∧
      tree.leaves ≤ m^402 ∧ tree.nodes ≤ 403*m^402 ∧
      TestProof L o (axisPoint F Y l i r,z) m := by
  obtain ⟨tree⟩ := rows F Y l i r z (w := 403) (by omega)
  have h : (Finset.univ : Finset (Index F i)).card ≤ 402 := by
    rw [Finset.card_univ,index_card]; exact hi
  obtain ⟨hl,hc,_⟩ := tree.bounded hb h
  obtain ⟨p,hp,hb₁,hm⟩ := rows_pc L hK hr hn (by decide) tree
  obtain ⟨q,hq,hb₂,hq'⟩ := rows_script L o hK hr hn tree
  exact ⟨tree,by rw [tree.leaf_count,Finset.card_univ,index_card],hl,hc,
    rows_exclude hK hr hn (by decide) tree,
    ⟨p,hp,hb₁.trans (pc_lines ha hb hc),hm⟩,
    ⟨q,hq,hb₂.trans (lines_cap ha hb hc),hq'⟩⟩

theorem target_rank_test (L : Type) [Field L] (o : RO.Order (F.G Y l' × F.G Y l))
    (hK : Form.NaturalScalars K) (hr : r ≠ 0) (hn : ¬ Admits i z)
    (hi : 2 * F.tag i ≤ 402)
    (ha : Fintype.card (F.G Y l) ≤ m) (hb : Fintype.card (F.G Y l') ≤ m) :
    ∃ tree : Columns F Y l i r z 403,
      tree.leaves = Fintype.card (F.G Y l') ^ (2 * F.tag i) ∧
      tree.leaves ≤ m^402 ∧ tree.nodes ≤ 403*m^402 ∧
      TestProof L o (z,axisPoint F Y l i r) m := by
  obtain ⟨tree⟩ := columns F Y l i r z (w := 403) (by omega)
  have h : (Finset.univ : Finset (Index F i)).card ≤ 402 := by
    rw [Finset.card_univ,index_card]; exact hi
  obtain ⟨hl,hc,_⟩ := tree.bounded hb h
  obtain ⟨p,hp,hb₁,hm⟩ := columns_pc L hK hr hn (by decide) tree
  obtain ⟨q,hq,hb₂,hq'⟩ := columns_script L o hK hr hn tree
  exact ⟨tree,by rw [tree.leaf_count,Finset.card_univ,index_card],hl,hc,
    columns_exclude hK hr hn (by decide) tree,
    ⟨p,hp,hb₁.trans (pc_lines hb ha hc),hm⟩,
    ⟨q,hq,hb₂.trans (lines_cap hb ha hc),hq'⟩⟩

end Trees
section Eighteen
variable {K n D Y : Type} [Field K] [Fintype n] [NeZero (2 : K)]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    (A : Slots → Matrix n n K) (b : Slots)
    {l l' : Label K (Ambient K n Slots) D}
    [Fintype ((frame A b).G Y l)] [Fintype ((frame A b).G Y l')]
    {m : ℕ} {i j : Name b} {r s : K}

/-- Two different nonzero private axes. Choose only the larger-rank
side and derive its incompatibility with the proposed partner. -/
theorem unequal_axes (L : Type) [Field L]
    (o : RO.Order ((frame A b).G Y l × (frame A b).G Y l'))
    (hK : Form.NaturalScalars K) (hr : r ≠ 0) (hs : s ≠ 0) (hij : i ≠ j)
    (ha : Fintype.card ((frame A b).G Y l) ≤ m)
    (hb : Fintype.card ((frame A b).G Y l') ≤ m) :
    TestProof L o (axisPoint (frame A b) Y l i r,axisPoint (frame A b) Y l' j s) m := by
  have hn := (frame A b).tag_inj.ne hij
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨_,_,_,_,p⟩ := target_rank_test L o hK hs (too_small hr h) (cap A b j) hb ha
    exact p
  · obtain ⟨_,_,_,_,p⟩ := source_rank_test L o hK hr (too_small hs h) (cap A b i) ha hb
    exact p

end Eighteen
end PersistentTrace.Tests.GramSearch
