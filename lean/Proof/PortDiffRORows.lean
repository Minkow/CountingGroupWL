module
public import Proof.PortDiffROEngine

@[expose] public section

/-! Each local two-row test asks exactly two images, with a single
temporary image in the translation rule. The queries use the same
coordinates of the original Boolean cube throughout the calculation. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System
open scoped Classical

variable {K G H A B X F : Type} [Field K] [Fintype K] [Field F] [Fintype X]
    [Group G] [Group H] [Fintype H] [AddCommGroup A] [AddCommGroup B]
    {D : ℕ} {S : Pool X F} {C : RO.System X F}
    {c : G} {d : H} {g : Finset (G × H)}
    (V : View G H C S D) (P : Chart c A) (Q : Chart d B)

def pairCost (x h : ℕ) := queryCost x h (queryCost x h (branchCost x))

omit [Fintype K] in
theorem selected {r : Finset (G × H)} {u : X → Bool} (hu : V.Selected r u)
    {a : G} {b : H} (ha : (a,b) ∈ r) (w : H → K) :
    linear V.index a w (bit K u) = w b := by
  rw [linear_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [bit, hu a b ha b]
  · intro z _ hz
    simp [bit, hu a b ha z, hz]

theorem pair (hv : room (Fintype.card K) ≤ C.width) (hg : g.card + 2 ≤ D)
    (a a' : G) (w w' : H → K)
    (he : ∀ r : Finset (G × H), Live TableBad D r → g ⊆ r →
      ∀ b b', (a,b) ∈ r → (a',b') ∈ r → w b = w' b') :
    C.Cost S (pairCost (Fintype.card X) (Fintype.card H))
      (V.guard g * reject F (linear V.index a w - linear V.index a' w')) := by
  have h := (room_bound _).1.trans hv
  apply V.remove a (reject_width _ _) h
  intro b
  apply V.remove a' (reject_width _ _) h
  intro b'
  apply V.branch ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans hg)) (reject_width _ _) (by omega)
  intro hl u hu
  let r := insert (a',b') (insert (a,b) g)
  have ha : (a,b) ∈ r := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ha' : (a',b') ∈ r := Finset.mem_insert_self _ _
  have e := he r hl ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) b b' ha ha'
  simp [reject, accepts, selected V hu ha w, selected V hu ha' w', e]

theorem compare (hv : room (Fintype.card K) ≤ C.width) (hd : 5 ≤ D) (hc : (c,d) ∈ g)
    (hg : g.card + 3 ≤ D) :
    Compare P Q V.index g D (pairCost (Fintype.card X) (Fintype.card H))
      (engine (K := K) V P Q hv hd hc hg) := by
  intro T t a a' w w' he
  apply enlarge (pair V hv _ a a' w w' he) T
  rcases t with _ | ⟨x,y⟩
  · change g.card + 2 ≤ D
    omega
  · exact (Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans hg

def finishCost (x h n : ℕ) := n + queryCost x h (branchCost x) + 1

theorem finish {n : ℕ} (hv : room (Fintype.card K) ≤ C.width) (hg : g.card + 1 ≤ D)
    (hr : C.Cost S n (V.guard g * reject F (linear V.index (1:G) (fun _ => (1:K))))) :
    C.Cost S (finishCost (Fintype.card X) (Fintype.card H) n) (V.guard g) := by
  have h := (room_bound _).1.trans hv
  let L := linear V.index (1:G) (fun _ => (1:K))
  let f := accepts F (fun u => L (bit K u))
  have hf : C.Cost S (queryCost (Fintype.card X) (Fintype.card H) (branchCost (Fintype.card X)))
      (V.guard g * f) := by
    apply V.remove 1 (test_width _ L) (by omega)
    intro b
    apply V.branch ((Finset.card_insert_le _ _).trans hg) (test_width _ L) (by omega)
    intro _ u hu
    have hb := Finset.mem_insert_self (1,b) g
    simp [L, accepts, selected V hu hb]
  have he : V.guard g * reject F L + V.guard g * f = V.guard g := by
    change V.guard g * (1-f) + V.guard g * f = _
    rw [mul_sub, mul_one, sub_add_cancel]
  have hout := hr.add hf (by rw [he]; exact (V.guard_width g).mono C.positive)
  rw [he] at hout
  exact hout

end PersistentTrace.Differences.Programs
