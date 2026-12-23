module
public import Proof.FourierGraphBad
public import Proof.FourierSize
public import Proof.PortSpec

@[expose] public section

/-!
Lifting table readers to the port graphs. The direction of a tested
triple can be either adjacency or nonadjacency. The resulting graph
axioms use only the original vertex variables.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial Counting Port
open scoped Classical

variable {A B : Type} {p : ℕ} [Fact p.Prime] {d e b : ℕ}
variable {T : Full (ZMod p) d} {i : Fin d}

/-- Individual column containments suffice for their full span. -/
lemma colSpan_conj_le {α : Type} (F : α → Spec (ZMod p) Slots d)
    (S : Finset α) (k : Slots) (H : Submodule (ZMod p) (Vec (ZMod p) d))
    (h : ∀ x ∈ S, (F x).colSpan k ≤ H) : (Spec.conj F S).colSpan k ≤ H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hq⟩ := Set.mem_iUnion₂.mp hq
  exact h x hx (Submodule.subset_span ⟨q, hq, rfl⟩)

variable [Group A] [Group B]

/-- A group reader with ordinary table exclusions lifts to a reader on
ordinary graph bits. It needs at most twice the per-bit cost. -/
def Reader.port (R : Reader T i b (TableBad (A := A) (B := B))) :
    Reader T i (2*b) (GraphBad (graph A) (graph B)) where
  π U := Port.lift (R.π U)
  read := Port.assign R.read
  holds x U := Port.assign_holds R.read U (R.π U) (fun y => R.holds y U) x
  cost := Port.assign_rho R.read R.cost
  exclude := by
    rintro S ⟨x, y, he, hxy⟩ U hU hz
    have hxS : x ∈ S := by rw [he]; simp
    have hyS : y ∈ S := by rw [he]; simp
    let P := Port.assign R.read
    let J := (Spec.conj P S).colSpan (Sum.inl 0)
    have hP := (Spec.holds_conj P S U).mp hU
    have hx := (Port.assign_holds R.read U _ (fun a => R.holds a U) x).mpr (hP x hxS)
    have hy := (Port.assign_holds R.read U _ (fun a => R.holds a U) y).mpr (hP y hyS)
    have htest (z : A × B) (h : z ∈ indices x ∪ indices y) :
        (R.read z).Holds U ∧ (R.read z).colSpan (Sum.inl 0) ≤ J := by
      have step (v) (hv : v ∈ S) (h' : z ∈ indices v) :
          (R.read z).Holds U ∧ (R.read z).colSpan (Sum.inl 0) ≤ J :=
        ⟨Port.assign_read R.read h' (hP v hv),
          (Port.assign_colSpan R.read h' _).trans (Spec.colSpan_le_conj P hv _)⟩
      exact (Finset.mem_union.mp h).elim (step x hxS) (step y hyS)
    apply hxy
    apply Port.adj_of_tests (R.π U) x y hx hy
    intro a ha u hu v hv
    have hsub : ({a,u,v} : Finset _) ⊆ indices x ∪ indices y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    by_contra hn
    apply R.exclude {a,u,v} ⟨a, u, v, rfl, hn⟩ U
    · exact (Spec.holds_conj _ _ _).mpr fun z hz => (htest z (hsub hz)).1
    · intro z hz'
      exact hz z (colSpan_conj_le R.read _ _ J
        (fun q hq => (htest q (hsub hq)).2) hz')

variable [Fintype A] [Fintype B]

theorem Reader.port_lower_bound {F : Type*} [Field F] {he : e ≤ d} {j : Fin e}
    {A₀ : Sample (ZMod p) e} {B₀ : Sample (ZMod p) d}
    (R : Reader (blocks he A₀ B₀) (Fin.castLE he j) b (TableBad (A := A) (B := B)))
    (hA : Data (delta A₀) PersistentTrace.cost) (hB : Data (delta B₀) PersistentTrace.cost)
    (hd : d = 8192*e) (hb : 2*b ≤ e/256) (hc : ringChar F ≠ p) :
    Hard F (GraphBad (graph A) (graph B)) (p^(8*(e*e))) :=
  R.port.blocks_lower_bound hA hB hd hb hc

end PersistentTrace.Fourier
