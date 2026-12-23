module
public import Proof.VerificationHeightsPivot

@[expose] public section

/-!
# Scalar bounds along a counted machine run

The pointwise dot-product bound includes every subsum. This covers each
partial sum in any traversal of the finite set of states.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape.Heights
open Pivot
variable {S X : Type} [Fintype S] {n w : ℕ}

structure DotOK (n w : ℕ) (u v : Row S ℚ) : Prop where
  factors : ∀ i, Small n w (u i) ∧ Small n w (v i) ∧ Small n w (u i * v i)
  subsums : ∀ t : Finset S, Small n w (∑ i ∈ t, u i * v i)

theorem DotOK.result {u v : Row S ℚ} (h : DotOK n w u v) :
    Small n w (Machine.dot v u) := h.subsums Finset.univ

private theorem sum_bound {k : ℕ} {f : S → ℚ} (hf : ∀ i, Integral k (f i)) (t : Finset S) :
    Integral (Fintype.card S * k) (∑ i ∈ t, f i) := by
  choose z hz hB using hf
  refine ⟨∑ i ∈ t, z i, by simp [hz], (Int.natAbs_sum_le _ _).trans ?_⟩
  apply (Finset.sum_le_sum (s := t) (fun i _ => hB i)).trans
  simpa using Nat.mul_le_mul_right k (Finset.card_le_univ t)

theorem dot_ok {j : ℕ} {u v : Row S ℚ}
    (hs : Fintype.card S ≤ checkWidth w) (hj : j ≤ n)
    (hu : ∀ i, Integral (Fintype.card S ^ j) (u i)) (hv : ∀ i, Signed (v i)) :
    DotOK n w u v := by
  have hi := paths_fit hs (hj.trans (Nat.le_succ n))
  have hp := fun i => (hu i).times (hv i)
  refine ⟨fun i => ⟨small_integral (hu i) hi, small_sign (hv i),
    small_integral (hp i) hi⟩, ?_⟩
  intro t
  apply small_integral (sum_bound hp t)
  rw [← pow_succ']
  exact paths_fit hs (Nat.succ_le_succ hj)

variable (P : Machine X ℚ S) (cols : List S)

private theorem scan_snoc (R : List (Row S ℚ)) (l : List X) (x : X) :
    P.scan cols R (l ++ [x]) = basis (P.children x (P.scan cols R l)) cols := by
  induction l generalizing R with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, Machine.scan, Machine.scan]; exact ih _

variable [DecidableEq S]

/-- Elimination at the current layer, then both Boolean advances on
the retained rows, then recursion on the newly cached candidates. -/
def LayersOK (n w : ℕ) (P : Machine X ℚ S) (cols : List S)
    (R : List (Row S ℚ)) : List X → Prop
  | [] => PivotsOK n w cols (batch R LinearMap.id) cols
  | x::l =>
      PivotsOK n w cols (batch R LinearMap.id) cols ∧
      (∀ u ∈ (reduce cols R).1, ∀ b j, DotOK n w u (fun i => P.step x b i j)) ∧
      LayersOK n w P cols (cachedRows cols (P.children x (reduce cols R).1)) l

structure MachineOK (n w : ℕ) (o : Order X) (P : Machine X ℚ S) (cols : List S) : Prop where
  zero : Small n w 0
  start : ∀ i, Small n w (P.start i)
  step : ∀ x b i j, Small n w (P.step x b i j)
  stop : ∀ i, Small n w (P.stop i)
  layers : LayersOK n w P cols [P.start] o.vars
  outputs : ∀ u ∈ (P.layered cols [P.start] o.vars).1,
    DotOK n w u P.stop ∧ Small n w (Machine.dot P.stop u)

theorem layers_ok (o : Order X) (hc : ∀ i, i ∈ cols)
    (hs : Fintype.card S ≤ checkWidth w) (hcols : cols.length ≤ checkWidth w) :
    LayersOK o.vars.length w P cols [P.start] o.vars := by
  have aux (remaining past : List X) (R : List (Row S ℚ)) (ho : past ++ remaining = o.vars)
      (hr : (reduce cols R).1 = P.scan cols [P.start] past)
      (hp : PivotsOK o.vars.length w cols (batch R LinearMap.id) cols) :
      LayersOK o.vars.length w P cols R remaining := by
    induction remaining generalizing past R with
    | nil => exact hp
    | cons x l ih =>
      have un : past.Nodup := List.Nodup.of_append_left (show (past ++ x::l).Nodup by
        rw [ho]; exact o.unique)
      have hl : past.length ≤ o.vars.length := by rw [← ho, List.length_append]; omega
      rw [LayersOK]
      refine ⟨hp, ?_, ?_⟩
      · rw [hr]
        intro u hu b j
        exact dot_ok hs hl (P.scan_small cols un hu) (fun i => P.step_ok x b i j)
      · rw [hr, cachedRows_spec, show (cache cols : Row S ℚ → Row S ℚ) = id from funext (cache_eq hc),
          List.map_id]
        apply ih (past ++ [x]) _ (by rw [List.append_assoc]; exact ho)
        · rw [reduce_eq hc, scan_snoc]
        · apply cached hc _ _ _ (P.layer_safe cols un x)
          exact Nat.succ_le_succ (Nat.mul_le_mul_left 4 (height_mono hcols
            (Nat.mul_le_mul ((logarithm _).trans hs) (Nat.succ_le_succ hl))))
  have hInit : Safe [P.start] (height cols.length 0) LinearMap.id cols := by
    apply basis_safe _ le_rfl
    intro u hu j
    obtain rfl := List.mem_singleton.mp hu
    exact Integral.signed (P.start_ok j)
  exact aux o.vars [] [P.start] rfl (reduce_eq hc _)
    (cached hc _ _ _ hInit (Nat.succ_le_succ (Nat.mul_le_mul_left 4
      (height_mono hcols (Nat.zero_le _)))))

theorem machine_ok (o : Order X) (hc : ∀ i, i ∈ cols)
    (hs : Fintype.card S ≤ checkWidth w) (hcols : cols.length ≤ checkWidth w) :
    MachineOK o.vars.length w o P cols := by
  refine ⟨small_sign sign₀, fun i => small_sign (P.start_ok i),
    fun x b i j => small_sign (P.step_ok x b i j), fun i => small_sign (P.stop_ok i),
    layers_ok P cols o hc hs hcols, ?_⟩
  rw [P.layered_eq cols hc]
  intro u hu
  have hd := dot_ok hs le_rfl (P.scan_small cols o.unique hu) P.stop_ok
  exact ⟨hd, hd.result⟩

end PersistentTrace.RO.Tape.Heights
