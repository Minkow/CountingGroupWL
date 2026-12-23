module
public import Proof.Results
public import Proof.Resources
public import Proof.JointLogic
public import Proof.FourierBridge
public import Proof.Radius
public import Proof.MomentInterior
public import Proof.CountJordan
public import Proof.PortDiffNative

@[expose] public section

/-! Public entry points. See also `eight_persistence`, `Radius.intrinsic`,
`Logic.polynomial_separation`, and `Differences.native_pc`. All fields in
the lower bound are quantified after the structures have been chosen.
The machine statements cover all prime fields and, at the algebraic
level, every small field; the verifier uses field operations. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Results Native Resources Fourier Family Counting
open scoped Classical

universe u
variable {A B : Type} [Fintype A] [Fintype B] {D k : ℕ}

/-- A common charge for the degree-D and degree-2D upper bounds. -/
def Charge (A B : Type) [Fintype A] [Fintype B] (D k : ℕ) : Prop :=
  (monomials (A × B) D).card ≤ Fintype.card A ^ (k * Nat.clog 2 (Fintype.card A)) ∧
  (monomials (A × B) (2*D)).card ≤ Fintype.card A ^ (k * Nat.clog 2 (Fintype.card A))

theorem charge (hc : Fintype.card A = Fintype.card B) (hm : 2 ≤ Fintype.card A)
    (hd : 2*D ≤ k * Nat.clog 2 (Fintype.card A)) : Charge A B D (3*k) := by
  constructor
  · apply (monomials_card _ _).trans
    rw [Fintype.card_prod,← hc]
    exact power_upper hm (by omega)
  · apply (monomials_card _ _).trans
    rw [Fintype.card_prod,← hc]
    exact power_upper hm hd

theorem table_charge (hc : Fintype.card A = Fintype.card B) (hm : 2 ≤ Fintype.card A) :
    Charge A B (Nat.clog 2 (Fintype.card A)+3) 24 := by
  have h := Nat.clog_pos (by decide : 1 < 2) (show 1 < Fintype.card A from hm)
  exact charge (k := 8) hc hm (by omega)

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

/-- Ordinary PC has a genuine finite chronological derivation (stored
with conclusion first). Every proof field of characteristic p works. -/
def MatchingPC (p : ℕ) (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (D : ℕ) : Prop :=
  ∀ (F : Type u) [Field F], ringChar F = p → ∃ l,
    PC.Script (Tables G H F) D (1::l) ∧
    (1::l).length ≤ (traditional D).eval (Fintype.card (G × H))

theorem class_family (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r < Fintype.card G ∧ OnePrime.{u} p G H E ∧
      Charge G H (Nat.clog 2 (Fintype.card G)+3) 24 ∧
      MatchingPC.{u} p G H 403 ∧ MatchingPC.{u} p G H 5 ∧
      ∀ (K : Type) [Field K],
        Verified (triple (F := K) (A := G) (B := H)) p 403 ∧
        Verified (triple (F := K) (A := G) (B := H)) p 17 := by
  obtain ⟨G,H,g,h,fg,fh,E,hE,a⟩ := single.{u} p hp (r+1)
  have hm := Nat.lt_two_pow_self (n := E) |>.trans_le
    ((Nat.pow_le_pow_left hp.le E).trans_eq a.size.symm)
  refine ⟨G,H,g,h,fg,fh,E, lt_trans (by omega) hm,a,
    table_charge a.counting.1.symm (by omega),?_,?_,fun K _ =>
      ⟨verified (a.programs K).table_bits (by omega),
        verified (a.differenceScripts K).table_bits (by omega)⟩⟩
  · intro F inst hc
    have pc := (a.matching F hc).1
    have deriv : PC (Tables G H F) (Degree 403) 1 := pc.map_resources (fun _ h => h.1)
    rw [traditional_eval]
    exact deriv.compress
  · intro F inst hc
    rw [traditional_eval]
    exact (a.differencePC F hc).compress

theorem solvable_family (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (e : ℕ),
      r < Fintype.card G ∧ r < Fintype.card (Port.Vertex G) ∧ TwoPrimes.{u} G H e ∧
      Charge G H (Nat.clog 2 (Fintype.card G)+3) 24 ∧
      Charge (Port.Vertex G) (Port.Vertex H) (max (Nat.clog 2 (Fintype.card G)+3) 8) 48 ∧
      ∀ (K : Type) [Field K],
        Verified (triple (F := K) (A := G) (B := H)) 13 404 ∧
        Verified (Native.pair (F := K) (Port.graph G) (Port.graph H)) 13 404 ∧
        Verified (triple (F := K) (A := G) (B := H)) 13 17 ∧
        Verified (Native.pair (F := K) (Port.graph G) (Port.graph H)) 13 17 := by
  let e := r+413696
  obtain ⟨G,H,g,h,fg,fh,a⟩ := Results.synchronized.{u} e (by unfold e; omega)
  have hb : e < Fintype.card G := Nat.lt_two_pow_self.trans_le a.joint.size.1
  have hc : Fintype.card G ≤ Fintype.card (Port.Vertex G) := by
    rw [a.joint.vertices.1]; exact Nat.le_add_right _ _
  have he : r+2 ≤ e := by unfold e; omega
  refine ⟨G,H,g,h,fg,fh,e,by omega,by omega,a,
    table_charge a.joint.equal (by omega),?_,?_⟩
  · have ht := Nat.clog_mono_right 2 hc
    have hm := Nat.clog_pos (by decide : 1 < 2)
      (show 1 < Fintype.card (Port.Vertex G) by omega)
    exact charge (k := 16) a.joint.vertices.2.symm (by omega) (by omega)
  · intro K inst
    obtain ⟨b,c⟩ := a.programs K
    obtain ⟨f,g⟩ := a.differenceScripts K
    exact ⟨verified b.table_bits (by decide),verified c.graph_bits (by decide),
      verified f.table_bits (by decide),verified g.graph_bits (by decide)⟩

end PersistentTrace
