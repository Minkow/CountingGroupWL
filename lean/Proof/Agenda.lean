module
public import Proof.NativePrograms
public import Proof.GroupCertified
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Quantitative assembly of guarded additive rows. The bound counts a
common pool once and charges at most one extra residue derivation per image
of the quotient generator. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open PersistentTrace.RO.System Tests Fourier
variable {X F G H : Type} [Field F] [Group G] [Group H] [Fintype G] [Fintype H] [Fintype X]
variable {C : System X F} {S : Pool X F} {D w : ℕ}

/-- A certified obstruction, including the actual finite modulus and a
size bound for the domain on which simultaneous additivity is tested. -/
def Obstruction (w D : ℕ) (g : Finset (G × H)) : Prop :=
  ∃ (K A L : Type) (_ : Field K) (_ : Fintype K) (_ : Group A) (_ : Fintype A)
    (_ : AddCommGroup L) (_ : Module K L) (x : A →* G),
    room (Fintype.card K) ≤ w ∧ Fintype.card A ≤ Fintype.card G ∧
    Nonempty (CertifiedRow K L x D g)

/-- Either one unguarded obstruction, or one per surviving image
of a single source element. In the latter case its modulus may vary. -/
def Agenda (G H : Type) [Group G] [Group H] [Fintype G] (w D : ℕ) :=
  Obstruction w D (∅ : Finset (G × H)) ∨
    ∃ a : G, ∀ b : H, Exclude TableBad D {(a,b)} ∨ Obstruction w D {(a,b)}

omit [Fintype H] in
theorem obstruction_of_row {K A L : Type} [Field K] [Fintype K] [Group A] [Finite A]
    [AddCommGroup L] [Module K L] {x : A →* G} {g : Finset (G × H)}
    (hw : room (Fintype.card K) ≤ w) (hinj : Nonempty (A ↪ G))
    (h : Nonempty (CertifiedRow K L x D g)) : Obstruction w D g := by
  let _ := Fintype.ofFinite A
  exact ⟨K,A,L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,x,hw,Fintype.card_le_of_embedding hinj.some,h⟩

/-- Explicit polynomial in the number of native bits, for fixed D. -/
def proofLines (D m : ℕ) :=
  (m+1)^D * (m+m+4) + queryCost m m (eliminationCost m m m)

theorem elimination_mono {m h a : ℕ} (hh : h ≤ m) (ha : a ≤ m) :
    eliminationCost m h a ≤ eliminationCost m m m := by
  unfold eliminationCost assignmentCost spanCost productCost unaryCost queryCost
  gcongr

theorem obstruction_cost (V : View G H C S D) {g : Finset (G × H)}
    (hd : g.card + 3 ≤ D) (b : Obstruction C.width D g)
    (hg : Fintype.card G ≤ Fintype.card X) (hh : Fintype.card H ≤ Fintype.card X) :
    C.Cost S (eliminationCost (Fintype.card X) (Fintype.card X) (Fintype.card X)) (V.guard g) := by
  obtain ⟨K,A,L,_,_,_,_,_,_,x,hw,ha,⟨z⟩⟩ := b
  exact (V.eliminate hw hd z.hex (map_mul x) z.admissible z.a z.hn).mono
    (elimination_mono hh (ha.trans hg))

theorem agenda_cost (V : View G H C S D) (hd : 4 ≤ D) (hw : 3 ≤ C.width)
    (a : Agenda G H C.width D) :
    C.Cost S (queryCost (Fintype.card X) (Fintype.card X)
      (eliminationCost (Fintype.card X) (Fintype.card X) (Fintype.card X))) 1 := by
  have hsize := Fintype.card_le_of_injective V.index V.inj
  rw [Fintype.card_prod] at hsize
  have hg := (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := H))).trans hsize
  have hh := (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := G))).trans hsize
  let n := Fintype.card X
  let N := eliminationCost n n n
  rcases a with e | ⟨t, ht⟩
  · have p := obstruction_cost V (by simp; omega) e hg hh
    rw [V.guard_empty] at p
    apply p.mono
    have hn : 0 < n := lt_of_lt_of_le Fintype.card_pos hg
    have he := Nat.le_mul_of_pos_left (N+1) hn
    change N ≤ queryCost n n N
    unfold queryCost
    omega
  · have each (b : H) : C.Cost S N (V.guard (insert (t,b) ∅) * 1) := by
      rw [mul_one, show insert (t,b) (∅ : Finset _) = {(t,b)} by simp]
      rcases ht b with hb|hb
      · exact (V.tests _ hb).cost.mono (Nat.zero_le _)
      exact obstruction_cost V (by rw [Finset.card_singleton]; omega) hb hg hh
    have p := V.remove t (width_one C.order) (by omega) each
    rw [V.guard_empty, mul_one] at p
    apply p.mono
    unfold queryCost
    gcongr

variable {U Z : Type} [Fintype U] [Fintype Z] [Nonempty U] [Nonempty Z]

def Short (F : Type) [Field F] (bad : Finset (U × Z) → Prop) (q D : ℕ) : Prop :=
  ∀ o : Order (U × Z), ∃ (hw : 1 ≤ room q) (l : List (Fn (U × Z) F)),
    (permutation F o (room q) hw bad).Script l ∧ 1 ∈ l ∧
      l.length ≤ proofLines D (Fintype.card (U × Z))

theorem tests_bound : testsBudget U Z D ≤
    (Fintype.card (U × Z) + 1)^D *
      (Fintype.card (U × Z) + Fintype.card (U × Z) + 4) := by
  have h₁ := Nat.le_mul_of_pos_right (Fintype.card U) (Fintype.card_pos (α := Z))
  have h₂ := Nat.le_mul_of_pos_left (Fintype.card Z) (Fintype.card_pos (α := U))
  unfold testsBudget
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (by omega)

theorem compile_agenda (F : Type) [Field F] {q : ℕ} (hd : 4 ≤ D)
    (a : Agenda G H (room q) D) (bad : Finset (U × Z) → Prop)
    (views : ∀ (o : Order (U × Z)) (hw : 1 ≤ room q), 3 ≤ room q →
      ∃ S, S.card ≤ testsBudget U Z D ∧
        Nonempty (View G H (permutation F o (room q) hw bad) S D)) :
    Short F bad q D := by
  intro o
  have hw := (room_bound q).1
  have hb : 1 ≤ room q := by omega
  obtain ⟨S, hS, ⟨V⟩⟩ := views o hb (by omega)
  obtain ⟨l,h,hc,he⟩ := (agenda_cost V hd (by change 3 ≤ room q; omega) a).toScript
  exact ⟨hb,l,h,he,hc.trans (Nat.add_le_add_right (hS.trans tests_bound) _)⟩

theorem table_short (F : Type) [Field F] {q : ℕ} (hd : 4 ≤ D) (a : Agenda G H (room q) D) :
    Short F (TableBad (A := G) (B := H)) q D :=
  compile_agenda F hd a TableBad (fun o hw hw' => table_view F o hw hw' (by omega))

instance vertexInhabited {U : Type} [Group U] : Nonempty (Port.Vertex U) := ⟨.elem 1⟩

theorem graph_short (F : Type) [Field F] {q : ℕ} (hd : 8 ≤ D) (a : Agenda G H (room q) D)
    (hc : Fintype.card G = Fintype.card H) (hg : 2 < Fintype.card G) :
    Short F (Port.Forbidden G H) q D :=
  compile_agenda F (by omega) a (Port.Forbidden G H)
    (fun o hw hw' => graph_view F o hw hw' hc hg hd)

end PersistentTrace.RO
