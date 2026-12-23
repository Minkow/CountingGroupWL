module
public import Proof.NativeBounds
public import Proof.PortDiffBudget
public import Proof.Balance
public import Proof.GroupSeparator

@[expose] public section

/-! Simultaneous, unconditional witnesses for the main comparison.
The groups are chosen once. Fields and orders are universally quantified
*inside* each witness, as are the lower bounds for the resulting graphs. -/
noncomputable section
namespace PersistentTrace.Results
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Native Fourier Counting Family Encoding Pattern RO
open scoped Classical
universe u

structure OnePrime (p : ℕ) [Fact p.Prime] (G H : Type)
    [Group G] [Group H] [Fintype G] [Fintype H] (E : ℕ) : Prop where
  size : Fintype.card G = p^E
  family : ClassTwo p G ∧ ClassTwo p H
  balanced : Balanced p G (cap Slots) ∧ Balanced p H (cap Slots)
  test : tableTest (ZMod p) firstSlot G ∧ ¬ tableTest (ZMod p) firstSlot H
  counting : Witness p G H (cutoffFactor Slots)
  play : ∀ m, m * cutoffFactor Slots ≤ E → ∃ k, m ≤ k ∧ Nonempty (Game.GroupStrategy G H k)
  concrete : ∃ e : ℕ, 413696 ≤ e ∧ 8192*e ≤ E ∧ E ≤ cap Slots * (8192*e) ∧
    ∀ (F : Type u) [Field F], ringChar F ≠ p →
      ∀ bad : Finset (G × H) → Prop, BadOnSubgroup bad →
      Hard F bad (p^(8*(e*e))) ∧
      (¬ BooleanPC (F := F) (PermAxiom bad) (Degree (8192*e / (128*1214) - 1)) 1) ∧
      ∀ c : SOS (F := ℝ) (PermAxiom bad), ¬ c.DegreeLE (8192*e / (128*1214) - 1)
  marked : ∀ (F : Type u) [Field F], ringChar F ≠ p →
    TableBounds F G H (layerScale p) ∧ DegreeLower F G H E
  ordinary : ∀ (F : Type u) [Field F], ringChar F ≠ p →
    Bounds (Tables G H F) (Tables G H ℝ) (lowerSize (layerScale p) (Fintype.card G))
      (Nat.clog 2 (Fintype.card G)+3) ∧
    (¬ BooleanPC (Tables G H F) (Degree (degreeCutoff E)) 1) ∧
      ∀ c : SOS (Tables G H ℝ), ¬ c.DegreeLE (degreeCutoff E)
  matching : ∀ (F : Type u) [Field F], ringChar F = p →
    PC (Tables G H F) (fun P => Degree 403 P ∧ Charged (monomials (G × H) 403) P) 1 ∧
      Sparse (Tables G H F) (monomials (G × H) 403) 1
  programs : ∀ (K : Type) [Field K], Scripts (triple (F := K) (A := G) (B := H)) p 403
  differencePC : ∀ (F : Type u) [Field F], ringChar F = p → PC (Tables G H F) (Degree 5) 1
  differenceScripts : ∀ (K : Type) [Field K], Scripts (triple (F := K) (A := G) (B := H)) p 17

theorem single (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r ≤ E ∧ OnePrime.{u} p G H E := by
  let e := r + 413696
  let d := 8192*e
  have hs : 413696 ≤ e := by unfold e; omega
  obtain ⟨A, B, i, he, _, _, ht, hn, lower⟩ := classTwo_family.{u} p hp e d rfl hs
  let T := blocks he A B
  let j := Fin.castLE he i
  let _ := tableFintype T firstSlot j 0
  let _ := tableFintype T firstSlot j 1
  let _ := two_ne_zero p hp
  have hd : 33 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; unfold d; omega
  have hw := logarithmic T firstSlot j hp ht hd
  have hB : certBudget Slots = 403 := by simp [certBudget]
  refine ⟨Table T firstSlot j 0, Table T firstSlot j 1,
    inferInstance, inferInstance, inferInstance, inferInstance, exponent T firstSlot, ?_, ?_,
    ⟨class_two T firstSlot j hp 0, class_two T firstSlot j hp 1⟩,
    ⟨balanced T firstSlot j hp 0, balanced T firstSlot j hp 1⟩,
    test_distinguishes T firstSlot j (Form.naturalScalars_zmod p) ht, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by rw [Fintype.card_fin]; unfold d e; omega)
      (exponent_bounds T firstSlot (by omega)).1
  · rw [← Nat.card_eq_fintype_card, order, ZMod.card]
  · exact fun _ h => ⟨_,log_bound T firstSlot j h,strategy ht firstSlot j hd⟩
  · have h := exponent_bounds T firstSlot (by omega)
    rw [Fintype.card_fin] at h
    exact ⟨e, hs, h.1, h.2, lower⟩
  · intro F inst hc
    exact class_bounds T j rfl (by omega) hn lower hc
  · intro F inst hc
    obtain ⟨c, a⟩ := class_bounds T j rfl (by omega) hn lower hc
    exact ⟨Native.table_bounds c hw.1.symm hn, Native.degree_bounds a⟩
  · intro F inst hc
    have h := Native.matching T firstSlot j hp ht hc
    rw [hB] at h
    exact ⟨h.monomial_bound,h.toSparse (by decide)⟩
  · intro K inst
    rw [← hB]
    exact tables_exact.scripts (class_program T firstSlot j hp ht K)
  · exact fun _ _ hc => Differences.Programs.class_matching T firstSlot j hp ht hc
  · exact fun K _ => Differences.Programs.class_scripts T firstSlot j hp ht K

structure TwoPrimes (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (e : ℕ) : Prop where
  joint : JointWitness.{u} G H e
  ordinary : ∀ (F : Type u) [Field F],
    Bounds (Tables G H F) (Tables G H ℝ) (lowerSize jointScale (Fintype.card G))
      (Nat.clog 2 (Fintype.card G)+3) ∧
    Bounds (Graphs (Port.graph G) (Port.graph H) F) (Graphs (Port.graph G) (Port.graph H) ℝ)
      (lowerSize portScale (Fintype.card (Port.Vertex G)))
      (max (Nat.clog 2 (Fintype.card G)+3) 8)
  programs : ∀ (K : Type) [Field K],
    Scripts (triple (F := K) (A := G) (B := H)) 13 404 ∧
    Scripts (Native.pair (F := K) (Port.graph G) (Port.graph H)) 13 404
  differenceScripts : ∀ (K : Type) [Field K],
    Scripts (triple (F := K) (A := G) (B := H)) 13 17 ∧
    Scripts (Native.pair (F := K) (Port.graph G) (Port.graph H)) 13 17

theorem combine {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {e : ℕ}
    (J : JointWitness.{u} G H e) (hg : 2 < Fintype.card G)
    (h : ∀ (K : Type) [Field K], Short K (TableBad (A := G) (B := H)) 13 (1 + certBudget Slots) ∧
      Short K (Port.Forbidden G H) 13 (1 + certBudget Slots))
    (diff : ∀ (K : Type) [Field K],
       Scripts (triple (F := K) (A := G) (B := H)) 13 17 ∧
       Scripts (Native.pair (F := K) (Port.graph G) (Port.graph H)) 13 17) : TwoPrimes.{u} G H e := by
  refine ⟨J, ?_, ?_, diff⟩
  · intro F inst
    obtain ⟨_, a, b⟩ := J.proofs F
    exact ⟨Native.table_bounds a J.equal J.different, Native.graph_bounds b J.equal hg J.different⟩
  · intro K inst
    rw [show 404 = 1 + certBudget Slots by simp [certBudget]]
    exact ⟨tables_exact.scripts (h K).1, (graphs_exact _ _).scripts (h K).2⟩

theorem combine_matrix {e d : ℕ} (T : Full (ZMod 7) d) (T' : Full (ZMod 13) d)
    (idx : Fin d) [Fintype (sourceTable T T' idx)] [Fintype (targetTable T T' idx)]
    (ha : Data (delta T) cost) (hb : Data (delta T') cost)
    (J : JointWitness.{u} (sourceTable T T' idx) (targetTable T T' idx) e)
    (he : 2 < e) : TwoPrimes.{u} (sourceTable T T' idx) (targetTable T T' idx) e := by
  have hg : 2 < Fintype.card (sourceTable T T' idx) :=
    (he.trans Nat.lt_two_pow_self).trans_le J.size.1
  apply combine J hg
  · exact fun K _ => pair_programs T T' firstSlot idx idx ha hb J.equal hg K
  · exact fun K _ => Differences.Programs.pair_scripts T T' firstSlot idx idx ha hb J.equal hg K


/-- Every sufficiently large corner size gives simultaneous instances
for the two uncolored inputs. No field is chosen before the instances. -/
theorem synchronized (e : ℕ) (hs : 413696 ≤ e) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      TwoPrimes.{u} G H e := by
  let d := 8192*e
  have hd : 2 ≤ d := by unfold d; omega
  have he : e ≤ d := by unfold d; omega
  obtain ⟨A, hA⟩ := comparison_data (ZMod 7) e (by omega)
  obtain ⟨B, hB⟩ := comparison_data (ZMod 7) d hd
  obtain ⟨A', hA'⟩ := comparison_data (ZMod 13) e (by omega)
  obtain ⟨B', hB'⟩ := comparison_data (ZMod 13) d hd
  let i : Fin e := ⟨0, by omega⟩
  let T := blocks he A B
  let T' := blocks he A' B'
  let idx := Fin.castLE he i
  let _ := sourceFintype T T' idx
  let _ := targetFintype T T' idx
  have J := joint_blocks.{u} he i hA hB hA' hB' rfl hs
  exact ⟨sourceTable T T' idx, targetTable T T' idx, inferInstance, inferInstance,
    inferInstance, inferInstance, combine_matrix T T' idx (blocks_data he A B hB)
      (blocks_data he A' B' hB') J (by omega)⟩

end PersistentTrace.Results
