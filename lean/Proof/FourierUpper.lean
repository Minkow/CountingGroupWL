module
public import Proof.FourierEnumeration
public import Proof.FourierMonomials
public import Proof.PortTransfer
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
Matching upper bounds. The explicit monomial counts use a single set of
exponents across the proof and the certificate, with no expansion of
squares required. The table result holds for arbitrary equal-size finite
groups. The port statement uses the bounded vertex-to-table transfer.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Tests
universe u

variable {G H : Type} [Fintype G] [Fintype H] {D : ℕ}
variable {bad : Finset (G × H) → Prop}

/-- Each witness certifies its degree and size simultaneously. -/
structure Upper (F : Type u) [Field F] (bad : Finset (G × H) → Prop) (D : ℕ) : Prop where
  pc : ∃ S : Finset ((G × H) →₀ ℕ), S.card ≤ (Fintype.card G * Fintype.card H + 1)^D ∧
    PC (F := F) (PermAxiom bad) (fun P => Degree D P ∧ Charged S P) 1
  sos : ∃ (c : SOS (F := ℝ) (PermAxiom bad)) (S : Finset ((G × H) →₀ ℕ)),
    S.card ≤ (Fintype.card G * Fintype.card H + 1)^(2*D) ∧ c.DegreeLE (2*D) ∧ c.Charges S

theorem upper_of_exclusion (F : Type u) [Field F] (h : Exclude bad D ∅) :
    Upper F bad D := by
  obtain ⟨c, hc⟩ := PC.toSOS PermAxiom.boolean (h.pc_refutation ℝ)
  refine ⟨⟨_, ?_, (h.pc_refutation F).monomial_bound⟩,
    ⟨c, _, ?_, hc, SOS.monomial_bound hc⟩⟩
  · simpa only [Fintype.card_prod] using monomials_card (G × H) D
  · simpa only [Fintype.card_prod] using monomials_card (G × H) (2*D)

variable [Group G] [Group H]

theorem table_enumeration (hc : Fintype.card G = Fintype.card H)
    (hn : IsEmpty (G ≃* H)) :
    Exclude (TableBad (A := G) (B := H)) (Nat.clog 2 (Fintype.card G) + 3) ∅ := by
  obtain ⟨T, hsize, hT⟩ := small_generators G
  exact (generator_exclusion hc (fun ⟨f⟩ => hn.false f) T hT).mono (Nat.add_le_add_right hsize 3)

theorem table_upper (F : Type u) [Field F] (hc : Fintype.card G = Fintype.card H)
    (hn : IsEmpty (G ≃* H)) :
    Upper F (TableBad (A := G) (B := H)) (Nat.clog 2 (Fintype.card G) + 3) :=
  upper_of_exclusion F (table_enumeration hc hn)

theorem port_upper (F : Type u) [Field F] (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hn : IsEmpty (G ≃* H)) :
    Upper F (GraphBad (Port.graph G) (Port.graph H)) (max (Nat.clog 2 (Fintype.card G)+3) 8) := by
  have h := Port.transfer_max hc hg (table_enumeration hc hn)
  exact upper_of_exclusion F (by simpa only [Finset.image_empty] using h)

end PersistentTrace.Fourier
