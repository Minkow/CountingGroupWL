module
public import Proof.GroupRankCheck

@[expose] public section

/-!
# Work of the two-stage elimination

The first pass uses m variables and m² + m equations per direction.
Each resulting block has at most m(m² + m) rows of weight at most
5(3m + 1). The two last passes therefore use O((a + 3)(m + 1)^7)
table and field operations, for a numbered spaces. Lists implementing
keyed reads have length at most m², included separately below.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition.RawTest
variable {G I K : Type} [Group G] [Field K] [DecidableEq G] [DecidableEq K]

def runCost (m l w : ℕ) : ℕ :=
  2 * m ^ 2 + m + l * (Elim.testWork m w + Elim.updateWork m)

def rawRows (m : ℕ) := m ^ 2 + m
def partRows (m : ℕ) := m * rawRows m
def outWeight (m : ℕ) := (3 * m + 1) * 5

def partCost (m : ℕ) := runCost m (rawRows m) 5 + 10 * (rawRows m + rawRows m) +
    partRows m * (outWeight m + 1)

def bound (m a : ℕ) :=
  let l := (a + 3) * partRows m
  (a + 3) * partCost m + 2 * runCost (m * m) l (outWeight m) + l + m * m + 1

def Good (m k : ℕ) (p : Phase G K) : Prop :=
  p.rows.length ≤ k * partRows m ∧ (∀ r ∈ p.rows, r.weight ≤ outWeight m) ∧
  p.prep ≤ k * partCost m

omit [Group G] in
theorem run_le (e : Listing G) (rs : List (Row G K)) {l w : ℕ}
    (hl : rs.length ≤ l) (hw : ∀ r ∈ rs, r.weight ≤ w) :
    (Elim.run e rs).work ≤ runCost e.seq.length l w :=
  (Elim.work_bound e rs w hw).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)

omit [Group G] in
theorem part_good (e : Listing G) (source target : List (Row G K))
    (hs : source.length ≤ rawRows e.seq.length) (ht : target.length ≤ rawRows e.seq.length)
    (ws : ∀ r ∈ source, r.weight ≤ 5) (wt : ∀ r ∈ target, r.weight ≤ 5) :
    Good e.seq.length 1 (part e source target) := by
  have hl : (Row.force e source target).length ≤ partRows e.seq.length := by
    rw [Row.force_length]
    exact Nat.mul_le_mul_left _ ht
  unfold Good
  rw [one_mul,one_mul]
  exact ⟨hl, Row.force_weight e source target wt,
    Nat.add_le_add (Nat.add_le_add (run_le e source hs ws) (Nat.mul_le_mul_left _
      (Nat.add_le_add hs ht))) (Nat.mul_le_mul_right _ hl)⟩

theorem raw_good (e : Listing G) (A B C : G → Bool) :
    Good e.seq.length 1 (part (K := K) e (Row.raw e A B) (Row.raw e A C)) :=
  part_good e _ _ (Row.raw_length e _ _).le (Row.raw_length e _ _).le
    (Row.raw_weight _ _ _) (Row.raw_weight _ _ _)

theorem kill_good (e : Listing G) (D : I → G → Bool) (f q : I) :
    Good e.seq.length 1 (kill (K := K) e D f q) := by
  apply part_good e _ _ (Row.raw_length e _ _).le _ (Row.raw_weight _ _ _) (Row.wipe_weight _)
  simp [Row.wipe, rawRows]

omit [Group G] [Field K] [DecidableEq G] [DecidableEq K] in
theorem pack_good {m : ℕ} (ps : List (Phase G K)) (hs : ∀ p ∈ ps, Good m 1 p) :
    Good m ps.length (Phase.pack ps) := by
  induction ps with
  | nil => simp [Good,Phase.pack]
  | cons p ps ih =>
    have a := hs p (by simp)
    have b := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [Good, Phase.pack, List.flatMap_cons, List.length_append, List.length_cons,
      List.forall_mem_append, List.map_cons, List.sum_cons, one_mul,add_mul] at a b ⊢
    exact ⟨by omega,⟨a.2.1,b.2.1⟩,by omega⟩

variable (e : Listing G) (d : Listing I) (D : I → G → Bool) (L : G → Bool) (f q t : I)

theorem main_good : Good e.seq.length (d.seq.length + 2) (main (K := K) e d D L f q) := by
  unfold main
  have h := pack_good (m := e.seq.length)
    (keepLabel (K := K) e D L f :: kill e D f q :: d.seq.map (keep e D f))
  simp only [List.length_cons,List.length_map,List.forall_mem_cons,List.forall_mem_map] at h
  exact h ⟨raw_good e _ _ _,kill_good e _ _ _,fun i _ => raw_good e _ _ _⟩

theorem compare_bound (K : Type) [Field K] [DecidableEq K] :
    (compare e d D L f q t K).work ≤ bound e.seq.length d.seq.length := by
  let a := main (K := K) e d D L f q
  let b := extra (K := K) e D f q t
  have ha : Good e.seq.length (d.seq.length + 2) a := main_good _ _ _ _ _ _
  have hb : Good e.seq.length 1 b := raw_good _ _ _ _
  let l := (d.seq.length + 3) * partRows e.seq.length
  have h₁ : a.rows.length + b.rows.length ≤ l := by
    unfold l
    rw [show d.seq.length + 3 = (d.seq.length + 2) + 1 by omega,add_mul]
    exact Nat.add_le_add ha.1 hb.1
  have h₂ : (a.rows ++ b.rows).length ≤ l := by rw [List.length_append]; exact h₁
  have hp : a.prep + b.prep ≤ (d.seq.length + 3) * partCost e.seq.length := by
    rw [show d.seq.length + 3 = (d.seq.length + 2) + 1 by omega,add_mul]
    exact Nat.add_le_add ha.2.2 hb.2.2
  have ea := run_le (e.prod e) a.rows ((Nat.le_add_right _ _).trans h₁) ha.2.1
  have eb := run_le (e.prod e) _ h₂ (List.forall_mem_append.mpr ⟨ha.2.1,hb.2.1⟩)
  have ee : (e.prod e).seq.length = e.seq.length * e.seq.length := List.length_product _ _
  change a.prep + b.prep + (Elim.run (e.prod e) a.rows).work +
    (Elim.run (e.prod e) (a.rows ++ b.rows)).work + (a.rows ++ b.rows).length +
    (e.prod e).seq.length + 1 ≤ _
  unfold bound
  rw [ee] at ea eb ⊢
  dsimp only
  unfold l at ea eb h₂
  omega

theorem bound_poly (m a : ℕ) : bound m a ≤ 1000 * (a + 3) * (m + 1)^7 := by
  unfold bound partCost runCost Elim.testWork Elim.updateWork partRows rawRows outWeight
  ring_nf
  omega

end PersistentTrace.Encoding.Recognition.RawTest
