module
public import Proof.Marked

@[expose] public section

/-! The bridge from local linear action data to the simultaneous replacement
game on uncolored groups. -/
noncomputable section
namespace PersistentTrace.LocalData
set_option autoImplicit false
open Game Encoding
open scoped Classical
variable {K V W n t : Type} [Field K] [Fintype n] [Fintype t] [DecidableEq n]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : t → Matrix n n K} {i : n} {B k m : ℕ} {b d : Form K V W}
variable (L : LocalData A i B b d) (h : Data (delta A) cost)
local notation "P" => t → Matrix n n K

def paired (S : Position b.Point d.Point) : Prop :=
  ∃ U : P, Compatible L.readPoint h i (S.image Prod.fst) U ∧ ∀ p ∈ S, L.act U p.1 = p.2

theorem start (hd : 33 < Fintype.card n) : L.paired h ∅ := by
  obtain ⟨U, hu⟩ := exists_compatible L.readPoint h i (B := B) (fun x => L.bound x.x)
    (S := ∅) (by simp; omega)
  exact ⟨U, by simpa using hu, by simp⟩

theorem shrink {R S : Position b.Point d.Point} (hrs : R ⊆ S) (hs : L.paired h S) :
    L.paired h R := by
  obtain ⟨U, hu, hU⟩ := hs
  exact ⟨U, compatible_mono L.readPoint hu (Finset.image_mono _ hrs),
    fun p hp => hU p (hrs hp)⟩

theorem realize {S : Position b.Point d.Point} (hd : 33 < Fintype.card n)
    (hs : L.paired h S) : Realized S := by
  obtain ⟨U, hu, hU⟩ := hs
  obtain ⟨H, hm, hp⟩ := L.good_multiplication hd hu
  exact ⟨L.act U, H, fun p h' => ⟨hm _ (Finset.mem_image_of_mem _ h'), hU p h'⟩, hp⟩

/-- The orbit-wise maps are glued into one bijection of the whole group.
Its second coordinate is the identity, including any extra central factor. -/
theorem extend {S : Position b.Point d.Point}
    (hs : 48 * ((S.card + 1) * B) < Fintype.card n) (hg : L.paired h S) :
    ∃ f : b.Point ≃ d.Point, (∀ p ∈ S, f p.1 = p.2) ∧
      ∀ x, L.paired h (insert (x, f x) S) := by
  obtain ⟨U, hu, hU⟩ := hg
  let T : (t → Matrix n n K) → Equiv.Perm b.Point := fun u => pointMap b b (L.T u)
  have hinv (u : P) (a : b.Point) : L.readPoint (T u a) = L.readPoint a := L.inv u a.x
  have hfix (u v : P) (a : b.Point) (he : L.readPoint a u = L.readPoint a v) :
      T u a = T v a := Form.Point.ext (L.fixed u v a.x he) rfl
  obtain ⟨g, keep, fit⟩ := simultaneous L.readPoint h i (B := B) (fun x => L.bound x.x)
    T hinv hfix hu (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_right Finset.card_image_le 1))) hs)
  let e := b.pointEquiv.trans d.pointEquiv.symm
  refine ⟨g.trans e, ?_, ?_⟩
  · intro p hp
    exact (congrArg e (keep _ (Finset.mem_image_of_mem _ hp))).trans (hU p hp)
  · intro x
    obtain ⟨u, hv, hx, hy⟩ := fit x
    refine ⟨u, ?_, ?_⟩
    · rw [Finset.image_insert]
      exact hv
    · intro p hp
      obtain rfl | hp := Finset.mem_insert.mp hp
      · exact congrArg e hx
      · exact (congrArg e (hy _ (Finset.mem_image_of_mem _ hp))).trans (hU p hp)

def strategy (hd : 33 < Fintype.card n) (hk : 48 * (k * B) < Fintype.card n) :
    GroupStrategy b.Point d.Point k where
  good := L.paired h
  start := L.start h hd
  shrink := L.shrink h
  extend S hs hg := by
    obtain ⟨f, _, hf⟩ := L.extend h
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)) hk) hg
    exact ⟨f, hf⟩
  realize _ _ hg := L.realize h hd hg

theorem cutoff {d k B : ℕ} (hb : 0 < B) (hm : 0 < k) (hk : k ≤ d / (64 * B)) :
    33 < d ∧ 48 * (k * B) < d := by
  have h' := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hb)).mp hk
  rw [Nat.mul_left_comm k] at h'
  have := Nat.mul_pos hm hb
  omega

include L h in
/-- The concrete bound of the paper, including arbitrarily many rounds. -/
theorem group_wl (hb : 0 < B) (hm : m + 1 ≤ Fintype.card n / (64 * B)) :
    Indistinguishable (Marked (G := b.Point) (H := d.Point) (m := m)) ∧
    Indistinguishable (Atomic (G := b.Point) (H := d.Point) (m := m)) := by
  obtain ⟨hd, hk⟩ := cutoff hb (Nat.succ_pos _) hm
  exact (L.strategy h hd hk).groupWL le_rfl

end PersistentTrace.LocalData
