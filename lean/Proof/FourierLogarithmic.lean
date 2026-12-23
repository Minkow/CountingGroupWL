module
public import Proof.FourierOrders

@[expose] public section

/-!
Quasipolynomial bounds in the input order. Constants in lower exponents
are independent of the proof field, variable order, and proof. Upper bounds
are for the ordinary table or graph axioms, so in particular they do not
need marked exclusions.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Counting Family
universe u

def lowerSize (k m : ℕ) : ℕ := m^(Nat.clog 2 m / (k*k))

variable {F : Type u} [Field F] {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

structure TableBounds (F : Type u) [Field F] (G H : Type) [Group G] [Group H]
    [Fintype G] [Fintype H] (k : ℕ) : Prop where
  lower : ∀ bad : Finset (G × H) → Prop, BadOnSubgroup bad →
    Hard F bad (lowerSize k (Fintype.card G))
  upper : Upper F (TableBad (A := G) (B := H)) (Nat.clog 2 (Fintype.card G)+3)
  logUpper : LogUpper F (TableBad (A := G) (B := H)) 24

theorem table_bounds {k e p : ℕ}
    (hc : Fintype.card G = Fintype.card H) (hm : 2 ≤ Fintype.card G)
    (hn : IsEmpty (G ≃* H)) (hk : 0 < k) (hsize : Fintype.card G ≤ 2^(k*e)) (hp : 2 ≤ p)
    (h : ∀ bad : Finset (G × H) → Prop, BadOnSubgroup bad → Hard F bad (p^(8*(e*e)))) :
    TableBounds F G H k := by
  have hlog := Nat.clog_pos (by decide : 1 < 2) (show 1 < Fintype.card G from hm)
  have hu := table_upper F hc hn
  exact ⟨fun bad hb => (h bad hb).weaken (power_lower hk hsize hp), hu,
    hu.logarithmic (k := 8) hc hm (by omega) (by omega)⟩

open SimpleGraph

structure GraphBounds (F : Type u) [Field F] (G H : Type) [Group G] [Group H]
    [Fintype G] [Fintype H] : Prop where
  lower : Hard F (GraphBad (Port.graph G) (Port.graph H))
    (lowerSize portScale (Fintype.card (Port.Vertex G)))
  logUpper : LogUpper F (GraphBad (Port.graph G) (Port.graph H)) 48

theorem graph_bounds {e : ℕ} (hc : Fintype.card G = Fintype.card H)
    (hm : 2 < Fintype.card G) (hn : IsEmpty (G ≃* H))
    (hsize : Fintype.card (Port.Vertex G) ≤ 2^(portScale*e))
    (h : Hard F (GraphBad (Port.graph G) (Port.graph H)) (7^(8*(e*e)))) :
    GraphBounds F G H := by
  have heq : Fintype.card (Port.Vertex G) = Fintype.card (Port.Vertex H) := by
    rw [Port.vertex_count, Port.vertex_count, hc]
  have hg : Fintype.card G ≤ Fintype.card (Port.Vertex G) := by
    rw [Port.vertex_count]
    exact Nat.le_add_right _ _
  have hlog := Nat.clog_pos (by decide : 1 < 2) (show 1 < Fintype.card G by omega)
  have hmono := Nat.clog_mono_right 2 hg
  exact ⟨h.weaken (power_lower portScale_pos hsize (by decide)),
    (port_upper F hc hm hn).logarithmic (k := 16) heq (hm.le.trans hg) (by omega) (by omega)⟩

/-- Both estimates at once. The assignments, axioms, and group pair
are unchanged when the coefficient field changes. -/
theorem joint_bounds {e : ℕ} (he : 0 < e) (hc : Fintype.card G = Fintype.card H)
    (hm : 2 < Fintype.card G) (hn : IsEmpty (G ≃* H))
    (hsize : Fintype.card G ≤ 2^(jointScale*e))
    (h : BothHard F G H (7^(8*(e*e)))) :
    TableBounds F G H jointScale ∧ GraphBounds F G H := by
  refine ⟨table_bounds hc hm.le hn jointScale_pos hsize (by decide : 2 ≤ 7) h.table, ?_⟩
  apply graph_bounds hc hm hn _ h.graph
  rw [Port.vertex_count]
  exact graph_growth he hsize

end PersistentTrace.Fourier
