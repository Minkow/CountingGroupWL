module
public import Proof.PortDiffPCView

@[expose] public section

/-! The finite-difference contradiction from ordinary, unmodified PC.
A proof over the prime field is interpreted coefficientwise in any field
of the same characteristic. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open MvPolynomial Fourier Tests Module
open scoped Classical
universe u
variable {K G H U V A B : Type} {F : Type u} [Field K] [Field F]
    [Fintype U] [Fintype V] [Group G] [Group H] [Fintype H]
    [AddCommGroup A] [AddCommGroup B]
    {D : ℕ} {bad : Finset (U × V) → Prop}
    {c : G} {d : H} {g : Finset (G × H)}

namespace PCIndex
variable (I : PCIndex G H F bad D) (σ : K →+* F) (P : Chart c A) (Q : Chart d B)

def engine (hd : 5 ≤ D) (hc : (c,d) ∈ g) (hg : g.card + 3 ≤ D) :
    Engine K P.group Q.group (LinearRow K (U × V)) Unit where
  cost _ _ t r := I.proved σ (guarded P Q g t) r
  size _ := 0
  removeCost _ := 0
  mono h _ := h
  zero _ _ := by
    unfold proved
    rw [map_zero, mul_zero]
    exact (I.row 1).zero
  add h k := by
    unfold proved at *
    rw [map_add, mul_add]
    exact h.add k
  scale a h := by
    unfold proved at *
    rw [poly_scale, mul_left_comm]
    exact h.scale _
  weaken h b hx := I.weaken σ (by omega) (h.val,b.val) _ hx
  remove h hr := by
    apply I.remove σ (show g.card + 2 ≤ D by omega) h.val
    intro y
    by_cases hy : y ∈ Q.group
    · exact hr ⟨y,hy⟩
    have hcard := Finset.card_insert_le (h.val,y) g
    apply I.proved_of_exclusion σ _ (by omega)
    exact exclude_of_live (by omega) (fun hs => hy (membership P Q hs hd
      (Finset.mem_insert_of_mem hc) (Finset.mem_insert_self _ _)))
  batch _ _ _ _ _ h := ⟨(), Nat.zero_le _, h⟩

theorem compare (hd : 5 ≤ D) (hc : (c,d) ∈ g) (hg : g.card + 3 ≤ D) :
    Compare P Q I.index g D 0 (I.engine σ P Q hd hc hg) := by
  intro _ t a a' w w' he
  apply I.pair σ _ a a' w w' he
  rcases t with _ | ⟨x,y⟩
  · change g.card + 2 ≤ D
    omega
  · exact (Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans hg

theorem finish (hg : g.card + 3 ≤ D)
    (hr : I.proved σ g (linear I.index (1:G) (fun _ => 1))) :
    Derive bad D (I.guard g) := by
  let q := fun b => I.index (1,b)
  have hr' : Derive bad D (I.guard g * ∑ b, X (q b)) := by
    unfold proved at hr
    simpa only [q, poly_linear, Function.comp_def, map_one, form_one] using hr
  have h₁ := (I.row 1).times_assignment (g.image I.index)
    ((Nat.add_le_add Finset.card_image_le (degree_sum_sub_one q)).trans (by omega))
  rw [mul_sub, mul_one] at h₁
  unfold guard q at *
  simpa using hr'.sub h₁

variable [Fintype G] [Fintype B] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]

theorem rank (σ : ZMod p →+* F) (P : Chart c A) (Q : Chart d B) (hd : 5 ≤ D) (hc : (c,d) ∈ g) (hg : g.card + 3 ≤ D)
    (hr : finrank (ZMod p) B < finrank (ZMod p) A) :
    Derive bad D (I.guard g) := by
  let T := rows P Q hd hc (I.compare σ P Q hd hc hg)
  obtain ⟨_,_,h⟩ := T.rank_collapse P.additive P.onto hr () 1
  exact I.finish σ hg h

end PCIndex

variable [Fintype G] [Fintype A] [Fintype B] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]

/-- Both orientations use the same variables. The degree includes the
five slots for central-line membership, and at most three slots above
the original guard for the difference calculation. -/
theorem pc_rank (F : Type u) [Field F] [CharP F p] (P : Chart c A) (Q : Chart d B)
    (hc : (c,d) ∈ g) (hd : 5 ≤ D) (hg : g.card + 3 ≤ D)
    (hr : finrank (ZMod p) A ≠ finrank (ZMod p) B) :
    Derive TableBad D (assignPoly F g) := by
  let σ := ZMod.castHom (dvd_refl p) F
  rcases lt_or_gt_of_ne hr with hr|hr
  · let I := PCIndex.backward G H F (D := D) (by omega)
    have h := I.rank σ Q P hd (mem_flip.mpr hc) (by simpa only [flip_card]) hr
    change Derive TableBad D (assignPoly F (flip (flip g))) at h
    rwa [Tests.flip_flip] at h
  · let I := PCIndex.forward G H F (D := D) (by omega)
    have h := I.rank σ P Q hd hc hg hr
    change Derive TableBad D (assignPoly F (g.image id)) at h
    rwa [Finset.image_id] at h

end PersistentTrace.Differences
