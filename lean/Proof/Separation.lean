module
public import Proof.Headline
public import Proof.PublicInputs

@[expose] public section

/-!
End-to-end formulation of the comparison with identical dynamic rules.
For any polynomial overhead, on arbitrarily large instances even the
*same accepted file* requires more than that overhead in the explicit
representation. We also rule out alternative sparse derivations.
The independent variable of the overhead may include input order, proof
bits, public bits and the verifier's arithmetic count.
-/
noncomputable section
namespace PersistentTrace.Separation
open Polynomial Fourier RO RO.Tape RO.Bridge Native Resources Results
open scoped Polynomial
set_option autoImplicit false

theorem monotone_eval (P : ℕ[X]) : Monotone P.eval := by
  intro n m h
  change P.eval n ≤ P.eval m
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

def threshold (k : ℕ) (P : ℕ[X]) :=
  max (P.eval 1) (2^((P.natDegree+1)*(k*k)))

theorem dominates {k m : ℕ} {P : ℕ[X]} (hk : 0 < k) (hm : threshold k P < m) :
    P.eval m < lowerSize k m := by
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hm
  have hpos : 0 < m := (Nat.zero_le _).trans_lt ha
  have he : P.natDegree+1 ≤ Nat.clog 2 m / (k*k) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hk hk)).mpr
      ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hb).le
  calc
    P.eval m ≤ P.eval 1 * m ^ P.natDegree := by
      rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [one_pow,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ < m ^ (P.natDegree+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos hpos)
    _ ≤ lowerSize k m := Nat.pow_le_pow_right hpos he

def allowance (w d : ℕ) : ℕ[X] :=
  X + ((encoding w d + publicBits w + operations w d).comp (X^2))

variable {A B K : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [Field K] {extra : MvPolynomial (A × B) K → Prop}
  {realAx : MvPolynomial (A × B) ℝ → Prop} {L D q d : ℕ}

/-- One common order for all lines and multipliers. Even occurrence-wise
choices of polynomial representatives are allowed. There is a public
input list, and the separation applies to *every* exact list within
the public size bound, including the one read directly from the input. -/
def Gap (extra : MvPolynomial (A × B) K → Prop) (P : ℕ[X]) (q d L : ℕ) : Prop :=
  let w := room q
  let n := Fintype.card A
  let t := proofLines d (Fintype.card (A × B))
  (∀ S, Sparse (Input extra) S 1 → L ≤ S.card) ∧
  ∀ o : RO.Order (A × B), ∃ hw : 1 ≤ w,
    let c := Native.program o w hw extra
    let len := proofBits o.vars.length w t
    (∃ p : Public c, Checked c t p.entries) ∧
    ∀ (p : Public c) [DecidableEq K] [DecidableEq (A × B)],
      (∃ u : Bits len, (p.check t u).ok = true) ∧
      ∀ u : Bits len, (p.check t u).ok = true →
        let file := ((deserialize o w t).run u).val
        let cost := n + (len + p.entries.length * (wordBits o.vars.length w + 1) +
          (p.check t u).operations)
        cost ≤ (allowance w d).eval n ∧ P.eval cost < L ∧
        L ≤ (footprint (Native.source o hw extra) file).card ∧
        ∀ S, Charges (Input extra) S o file → L ≤ S.card

theorem compare (h : Bounds (Input extra) realAx L D)
    (hv : Verified extra q d) (hc : Fintype.card A = Fintype.card B)
    (P : ℕ[X]) (hl : P.eval ((allowance (room q) d).eval (Fintype.card A)) < L) :
    Gap extra P q d L := by
  refine ⟨h.sparse,fun o => ?_⟩
  obtain ⟨hw,b,hb,hlen,_,hops⟩ := hv.2 o
  let c := Native.program o (room q) hw extra
  let t := proofLines d (Fintype.card (A × B))
  let p : Public c := ⟨b,hb.inputs,by
    change b.length ≤ publicBudget o.vars.length
    rw [order_length]; exact hb.book_size⟩
  refine ⟨hw,⟨p,hb⟩,?_⟩
  intro a _ _
  obtain ⟨⟨u,hu⟩,_,_⟩ := hops
  refine ⟨⟨u,(a.invariant p t u).trans hu⟩,fun u hu => ?_⟩
  have hbook : a.entries.length * (wordBits o.vars.length (room q) + 1) ≤
      (publicBits (room q)).eval (Fintype.card (A × B)) := by
    have hs : a.entries.length ≤ publicBudget o.vars.length := a.size
    rw [order_length, public_eval]
    rw [order_length] at hs
    exact Nat.mul_le_mul_right _ hs
  have hop : (a.check t u).operations ≤ (operations (room q) d).eval (Fintype.card (A × B)) := by
    rw [operations_eval]
    have hc' := a.charge t u
    change (a.check t u).operations ≤
      totalWork o.vars.length (room q) (publicBudget o.vars.length) t at hc'
    simpa only [order_length, t] using hc'
  have he := Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hlen hbook)
    hop) (Fintype.card A)
  rw [allowance,eval_add,eval_X,structure_order A B hc,eval_add,eval_add] at hl
  refine ⟨?_,(monotone_eval P he).trans_lt hl,
    h.binary_expansion_lower (Native.source o hw extra) a.exactInput hu,fun _ t => h.binary_lower hu t⟩
  rw [allowance,eval_add,eval_X,structure_order A B hc,eval_add,eval_add]
  exact he

def start (P : ℕ[X]) (q d k : ℕ) := threshold k (P.comp (allowance (room q) d))

theorem gap_of_threshold {k : ℕ} (hk : 0 < k)
    (h : Bounds (Input extra) realAx (lowerSize k (Fintype.card A)) D)
    (hv : Verified extra q d) (hc : Fintype.card A = Fintype.card B)
    (P : ℕ[X]) (hl : start P q d k < Fintype.card A) :
    Gap extra P q d (lowerSize k (Fintype.card A)) := by
  apply compare h hv hc
  rw [← eval_comp]
  exact dominates hk hl

/-- The class-two tables are chosen before the coefficient field, which
only has to avoid the prime of the construction. -/
theorem one_prime (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) (P : ℕ[X]) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r < Fintype.card G ∧ OnePrime.{0} p G H E ∧
      ∀ (K : Type) [Field K], ringChar K ≠ p →
        Gap (triple (F := K) (A := G) (B := H)) P p 17
          (lowerSize (layerScale p) (Fintype.card G)) := by
  obtain ⟨G,H,g,h,fg,fh,E,hr,a,_,_,_,v⟩ :=
    class_family.{0} p hp (max r (start P p 17 (layerScale p)))
  obtain ⟨hm,ht⟩ := max_lt_iff.mp hr
  exact ⟨G,H,g,h,fg,fh,E,hm,a,fun K _ hc =>
    gap_of_threshold layerScale_pos (a.ordinary K hc).1 (v K).2 a.counting.1.symm P ht⟩

/-- One pair of solvable groups and its two uncolored port graphs suffice
simultaneously for all proof fields and all prescribed orders. -/
theorem all_fields (r : ℕ) (P : ℕ[X]) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (e : ℕ),
      r < Fintype.card G ∧ r < Fintype.card (Port.Vertex G) ∧ TwoPrimes.{0} G H e ∧
      ∀ (K : Type) [Field K],
        Gap (triple (F := K) (A := G) (B := H)) P 13 17
          (lowerSize jointScale (Fintype.card G)) ∧
        Gap (Native.pair (F := K) (Port.graph G) (Port.graph H)) P 13 17
          (lowerSize portScale (Fintype.card (Port.Vertex G))) := by
  let n := max (start P 13 17 jointScale) (start P 13 17 portScale)
  obtain ⟨G,H,g,h,fg,fh,e,hg,hv,a,_,_,v⟩ := solvable_family.{0} (max r n)
  obtain ⟨hm,ht⟩ := max_lt_iff.mp hg
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hv
  refine ⟨G,H,g,h,fg,fh,e,hm,hn,a,fun K _ => ?_⟩
  obtain ⟨t,u⟩ := a.ordinary K
  obtain ⟨_,_,x,y⟩ := v K
  exact ⟨gap_of_threshold jointScale_pos t x a.joint.equal P ((le_max_left _ _).trans_lt ht),
    gap_of_threshold portScale_pos u y a.joint.vertices.2.symm P ((le_max_right _ _).trans_lt hs)⟩

end PersistentTrace.Separation
