module
public import Proof.ColorHistogram
public import Proof.FourierFamily

@[expose] public section

/-!
The numerical WL conclusions for the original class-two construction
and the synchronized solvable groups. The histogram equalities are
uniform in the number of refinement rounds.
-/
noncomputable section
namespace PersistentTrace.Game.WL
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Counting Encoding Family Fourier
universe u

/-- Original dimensions, before replacing d by a logarithm of the order.
Here t can index either the eight or the eighteen matrices. -/
theorem concrete {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [Fintype t]
    [DecidableEq n] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)
    (h : Data (delta A) cost) (hd : 33 < Fintype.card n) :
    let _ := tableFintype A b i 0
    let _ := tableFintype A b i 1
    let G := Table A b i 0
    let H := Table A b i 1
    let k := Fintype.card n / (64 * Pattern.B₀ t)
    (∀ m, m+1 ≤ k → ∀ r,
      markedHistogram G m r = markedHistogram H m r ∧
      atomicHistogram G m r = atomicHistogram H m r) ∧
    (∀ m, 2*(m+1) ≤ k → ∀ r,
      graphHistogram (Latin.graph G) m r = graphHistogram (Latin.graph H) m r) := by
  let _ := tableFintype A b i 0
  let _ := tableFintype A b i 1
  obtain ⟨R⟩ := strategy h b i hd
  exact ⟨fun _ hm => group_histograms R hm,fun _ hm => latin_histograms R hm⟩

/-- Each synchronized position uses two observations in one layer. -/
theorem synchronized_histograms {d m : ℕ}
    (A : Full (ZMod 7) d) (B : Full (ZMod 13) d) (j : Fin d)
    (h : Data (delta A) cost) (hm : 2*(m+1) ≤ d/(64*1214)) :
    let _ := sourceFintype A B j
    let _ := targetFintype A B j
    ∀ r, markedHistogram (sourceTable A B j) m r = markedHistogram (targetTable A B j) m r ∧
         atomicHistogram (sourceTable A B j) m r = atomicHistogram (targetTable A B j) m r := by
  let _ := sourceFintype A B j
  let _ := targetFintype A B j
  exact (through_iff _ _ m).mp (solvable_wl A B j h hm)

/-- The same pair as in the all-characteristic algebraic lower bound.
The lower and upper WL statements now use only color multiplicities. -/
theorem joint_histograms {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {e : ℕ}
    (h : JointWitness.{u} G H e) :
    (∀ m, (m+1)*jointCutoff ≤ Nat.clog 2 (Fintype.card G) → ∀ r,
      markedHistogram G m r = markedHistogram H m r ∧
      atomicHistogram G m r = atomicHistogram H m r) ∧
    (∃ m ≤ Nat.clog 2 (Fintype.card G), markedHistogram G m 0 ≠ markedHistogram H m 0) :=
  ⟨fun m hm => (through_iff G H m).mp (h.wl m hm), initial_distinction h.equal h.different⟩

theorem solvable_unbounded (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (e : ℕ),
      r < Fintype.card G ∧ JointWitness.{u} G H e ∧
      (∀ m, (m+1)*jointCutoff ≤ Nat.clog 2 (Fintype.card G) → ∀ t,
        markedHistogram G m t = markedHistogram H m t ∧
        atomicHistogram G m t = atomicHistogram H m t) ∧
      (∃ m ≤ Nat.clog 2 (Fintype.card G), markedHistogram G m 0 ≠ markedHistogram H m 0) := by
  obtain ⟨G,H,g,h,fg,fh,e,hr,_,hw⟩ := Fourier.joint_unbounded.{u} r
  exact ⟨G,H,g,h,fg,fh,e,hr,hw,joint_histograms hw⟩

end PersistentTrace.Game.WL
