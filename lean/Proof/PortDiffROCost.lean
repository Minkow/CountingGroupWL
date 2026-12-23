module
public import Proof.PortDiffRORows

@[expose] public section

/-! Explicit polynomial line budget for the Boolean calculation. For m
bounding each table order there are at most (p-1) log_p m stages, with
at most m² new basis rows at each stage. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System Module
open scoped Classical

def stage (x m : ℕ) :=
  (m*m) * queryCost x m (sumCost m (pairCost x m) + (sumCost m 0 + 1) + 3 + 1)

def last (x m : ℕ) :=
  finishCost x m (sumCost m 0 + (sumCost m (pairCost x m) + 1) + 3)

def budget (x m p : ℕ) := ((p-1)*Nat.log p m) * stage x m + last x m

theorem polynomial (x m p : ℕ) :
    budget x m p ≤ ((p-1)*m) * stage x m + last x m :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.log_le_self p m))) _

variable {G H A B X F : Type} [Field F] [Fintype X]
    [Group G] [Group H] [Fintype H] [Fintype G] [AddCommGroup A] [AddCommGroup B]
    {D : ℕ} {S : Pool X F} {C : RO.System X F}
    {c : G} {d : H} {g : Finset (G × H)}
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] [Fintype B]

omit [Fintype X] in
theorem charge (T : Extension S) {f : Fn X F} {n k : ℕ}
    (h : T.val.card ≤ S.card + k) (hp : C.Cost T.val n f) :
    C.Cost S (k+n) f := by
  obtain ⟨E,he,hf⟩ := hp
  have hi := Finset.card_sdiff_add_card_eq_card T.property
  refine ⟨(T.val \ S) ∪ E, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [← Finset.union_assoc, Finset.union_sdiff_of_subset T.property]
  exact hf

theorem chart_card (P : Chart c A) :
    Fintype.card P.group ≤ Fintype.card G :=
  Fintype.card_le_of_injective _ (Subtype.val_injective : Function.Injective
    (Subtype.val : P.group → G))

theorem chart_log (P : Chart c A) {m : ℕ} (h : Fintype.card G ≤ m) :
    finrank (ZMod p) A ≤ Nat.log p m := by
  apply Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt
  let e := (finBasis (ZMod p) A).equivFun
  have he := Fintype.card_le_of_surjective (e ∘ P.q) (e.surjective.comp P.onto)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at he
  exact he.trans ((chart_card P).trans h)

theorem rank_cost (V : View G H C S D) (P : Chart c A) (Q : Chart d B)
    (hv : room p ≤ C.width) (hd : 5 ≤ D) (hc : (c,d) ∈ g) (hg : g.card + 3 ≤ D)
    (hr : finrank (ZMod p) B < finrank (ZMod p) A)
    {m : ℕ} (h₁ : Fintype.card G ≤ m) (h₂ : Fintype.card H ≤ m) :
    C.Cost S (budget (Fintype.card X) m p) (V.guard g) := by
  have hv' : room (Fintype.card (ZMod p)) ≤ C.width := by rwa [ZMod.card]
  let T := rows P Q hd hc (compare V P Q hv' hd hc hg)
  let U : Extension S := ⟨S,Finset.Subset.refl _⟩
  obtain ⟨J,hJ,hrow⟩ := T.rank_collapse P.additive P.onto hr U 1
  have hf := finish (grow V J) (K := ZMod p) (n := T.lastCost) hv'
    (g := g) (by omega) hrow
  have hA := (chart_card P).trans h₁
  have hB := (Fintype.card_le_of_surjective Q.q Q.onto).trans ((chart_card Q).trans h₂)
  have hstage : T.stageCost ≤ stage (Fintype.card X) m := by
    change (Fintype.card P.group * Fintype.card B) * queryCost _ (Fintype.card H)
      (sumCost (Fintype.card P.group) (pairCost (Fintype.card X) (Fintype.card H)) +
        (sumCost (Fintype.card B) 0 + 1) + 3 + 1) ≤ _
    unfold stage pairCost queryCost sumCost
    gcongr
  have hlast : finishCost (Fintype.card X) (Fintype.card H) T.lastCost ≤ last (Fintype.card X) m := by
    change finishCost _ _ (sumCost (Fintype.card B) 0 +
      (sumCost (Fintype.card P.group) (pairCost (Fintype.card X) (Fintype.card H)) + 1) + 3) ≤ _
    unfold last finishCost pairCost queryCost sumCost
    gcongr
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left (p-1) (chart_log (p := p) P h₁)) hstage
  exact charge J (hJ.trans (Nat.add_le_add_left hs S.card)) (hf.mono hlast)

end PersistentTrace.Differences.Programs
