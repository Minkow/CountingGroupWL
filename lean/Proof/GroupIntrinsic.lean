module
public import Proof.GroupFrame

@[expose] public section

/-!
# Reading the private tags from an uncoloured multiplication table

The index of the radical of the commutator on `J c` equals the number
of distinct rows of its commutator table. Counting these rows avoids
introducing coordinates on a quotient that is only used for its order.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open scoped commutatorElement

section Intrinsic
variable {G H : Type} [Group G] [Group H]

def J (c a : G) : Prop := ∀ d : G, ∃ n : ℕ, ⁅a,d⁆ = c ^ n
def Fib (c : G) := {a : G // J c a}
def row (c : G) (a d : Fib c) : G := ⁅a.val, d.val⁆
def rowCount (c : G) : ℕ := Nat.card (Set.range (row c))

theorem J_one (c : G) : J c 1 := by
  intro d
  exact ⟨0, by simp [commutatorElement_def]⟩

instance (c : G) : Nonempty (Fib c) := ⟨⟨1, J_one c⟩⟩

theorem J_map (f : G ≃* H) {c a : G} (h : J c a) : J (f c) (f a) := by
  intro d
  obtain ⟨x,rfl⟩ := f.surjective d
  obtain ⟨n,e⟩ := h x
  exact ⟨n, by rw [← map_commutatorElement, e, map_pow]⟩

theorem J_iff (f : G ≃* H) (c a : G) : J (f c) (f a) ↔ J c a := by
  refine ⟨fun h => ?_, J_map f⟩
  simpa using J_map f.symm h

def fibEquiv (f : G ≃* H) (c : G) : Fib c ≃ Fib (f c) where
  toFun a := ⟨f a.val, J_map f a.property⟩
  invFun d := ⟨f.symm d.val, by simpa using J_map f.symm d.property⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

theorem rowCount_map (f : G ≃* H) (c : G) : rowCount (f c) = rowCount c := by
  let e := fibEquiv f c
  let r := Equiv.arrowCongr e f.toEquiv
  have h : r ∘ row c = row (f c) ∘ e := by
    funext a d
    obtain ⟨b, rfl⟩ := e.surjective d
    change f (row c a (e.symm (e b))) = ⁅f a.val, f b.val⁆
    rw [e.symm_apply_apply]
    exact map_commutatorElement f _ _
  have eq : r '' Set.range (row c) = Set.range (row (f c)) := by
    rw [← Set.range_comp, h, e.surjective.range_comp]
  unfold rowCount
  rw [← eq]
  exact (Nat.card_congr (r.image _)).symm

theorem rowCount_trivial (c : G)
    (h : ∀ a d, J c a → J c d → ⁅a,d⁆ = 1) : rowCount c = 1 := by
  have e : row c = fun _ _ => 1 := by
    funext a d
    exact h _ _ a.property d.property
  rw [rowCount, e, Set.range_const]
  exact Nat.card_unique

/-- A group-intrinsic direction. The point may differ by an element of
the private subgroup from an element centralizing that subgroup. -/
def direction (c a : G) : Prop := ∃ b : G, J c b ∧ ∀ d, J c d → ⁅a*b,d⁆ = 1

theorem direction_map (f : G ≃* H) {c a : G} (h : direction c a) :
    direction (f c) (f a) := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨_, J_map f hb, ?_⟩
  intro d hd
  obtain ⟨x,rfl⟩ := f.surjective d
  rw [← map_mul, ← map_commutatorElement, he _ ((J_iff f c x).mp hd), map_one]
end Intrinsic

namespace Frame
open Module
variable {K I D X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l : Label K X D} [DecidableEq I]

omit [Module K Y] in
theorem axis_injective (i : I) :
    Function.Injective (axis (D := D) Y i : K → Output K I D Y) := by
  intro r s h
  simpa [axis] using congrArg (fun c : Output K I D Y => c.1 i) h

omit [Module K Y] in
theorem axis_index {i j : I} {r s : K} (hr : r ≠ 0)
    (h : axis (D := D) Y i r = axis (D := D) Y j s) : i = j := by
  by_contra hn
  have e := congrArg (fun c : Output K I D Y => c.1 i) h
  simp [axis, Pi.single_eq_of_ne hn, hr] at e

theorem axis_forced {i : I} {r : K} (hr : r ≠ 0) {u : Output K I D Y}
    {a : K} (e : axis Y i r = a • u) : ∃ s : K, s ≠ 0 ∧ u = axis Y i s := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, axis_eq_zero] at e
    exact hr e
  refine ⟨a⁻¹ * r, mul_ne_zero (inv_ne_zero ha) hr, ?_⟩
  rw [← axis_smul, e, inv_smul_smul₀ ha]

variable [NeZero (2 : K)]
omit [DecidableEq I] in
theorem J_read {c a : F.G Y l} (ha : J c a) (v : F.Input) :
    ∃ r : K, (F.form Y l).pair a.x v = r • c.c := by
  obtain ⟨n,e⟩ := ha ⟨v,0⟩
  rw [Form.comm_eq, Form.pow_formula] at e
  exact ⟨n, congrArg Form.Point.c e⟩

theorem J_no_X {c a : F.G Y l} (ha : J c a) : a.x.1 = 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := F.full
  apply LinearMap.ext
  intro u
  change a.x.1 u = 0
  by_contra hu
  obtain ⟨r,hr⟩ := J_read ha (F.atF i ⟨u, by rw [hi]; trivial⟩)
  obtain ⟨s,hs⟩ := J_read ha (F.atF j ⟨u, by rw [hj]; trivial⟩)
  rw [pair_F] at hr hs
  obtain ⟨_,hr',er⟩ := axis_forced hu hr
  obtain ⟨_,_,es⟩ := axis_forced hu hs
  exact hij (axis_index hr' (er.symm.trans es))

theorem J_tag {c a : F.G Y l} (ha : J c a) {i : I} (hi : a.x.2.2 i ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ c.c = axis Y i s := by
  have h : ∃ v, Plane.ω (a.x.2.2 i) v ≠ 0 := by
    by_contra! hn
    exact hi (Plane.radical _ hn)
  obtain ⟨v,hv⟩ := h
  obtain ⟨r,hr⟩ := J_read ha (F.atH i v)
  rw [pair_H] at hr
  exact axis_forced hv hr

def Supported (F : Frame K I X) (i : I) (x : F.Input) : Prop :=
  x.1 = 0 ∧ ∀ j, j ≠ i → (x.2.1 j = 0 ∧ x.2.2 j = 0)

theorem J_supported {c a : F.G Y l} (ha : J c a) {i : I} {r : K}
    (hc : c.c = axis Y i r) : F.Supported i a.x := by
  refine ⟨J_no_X ha, ?_⟩
  intro j hj
  constructor
  · apply Subtype.ext
    change (a.x.2.1 j).val = 0
    by_contra hn
    obtain ⟨φ,hφ⟩ := Projective.exists_dual_ne_zero K hn
    obtain ⟨s,e⟩ := J_read ha (F.atX φ)
    rw [hc, axis_smul] at e
    have k := congrArg (fun z : Output K I D Y => z.1 j) e
    simp [pair_eq, priv, atX, axis, Pi.single_eq_of_ne hj, hφ] at k
  · by_contra hn
    obtain ⟨_,hs,e⟩ := J_tag ha hn
    exact hj (axis_index hs (e.symm.trans hc))

omit [NeZero (2 : K)] in
theorem supported_pair {i : I} {x : F.Input} (hx : F.Supported i x) (y : F.Input) :
    (F.form Y l).pair x y = axis Y i (F.priv x y i) := by
  rw [pair_eq]
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j; simp [axis]
    · simp [axis, Pi.single_eq_of_ne h, priv, hx.1, (hx.2 _ h).1, (hx.2 _ h).2]
  · simp [axis, hx.1]

theorem J_of_supported (hK : Form.NaturalScalars K) {c a : F.G Y l} (hz : c.x = 0)
    {i : I} {r : K} (hr : r ≠ 0) (hc : c.c = axis Y i r)
    (ha : F.Supported i a.x) : J c a := by
  intro d
  obtain ⟨n,hn⟩ := hK (F.priv a.x d.x i / r)
  refine ⟨n, ?_⟩
  rw [Form.comm_eq, Form.pow_formula, hz, hc, smul_zero, axis_smul, hn,
    div_mul_cancel₀ _ hr, supported_pair ha]
  rfl

theorem J_internal {c a d : F.G Y l} (ha : J c a) (hd : J c d)
    {i : I} {r : K} (hc : c.c = axis Y i r) :
    ⁅a,d⁆ = (F.form Y l).central (axis Y i (Plane.ω (a.x.2.2 i) (d.x.2.2 i))) := by
  rw [Form.comm_eq, supported_pair (J_supported ha hc)]
  simp [priv, J_no_X ha, J_no_X hd]

theorem rowCount_other {c : F.G Y l}
    (h : ∀ i r, r ≠ 0 → c.c ≠ axis Y i r) : rowCount c = 1 := by
  apply rowCount_trivial
  intro a d ha hd
  have hh (i : I) : a.x.2.2 i = 0 := by
    by_contra hn
    obtain ⟨r,hr,e⟩ := J_tag ha hn
    exact h i r hr e
  rw [Form.comm_eq_one, pair_eq]
  have hp : F.priv a.x d.x = 0 := by
    ext i
    simp [priv, J_no_X ha, J_no_X hd, hh]
  rw [hp, J_no_X ha, Label.zero_wedge]
  rfl

omit [NeZero (2 : K)] in
theorem atH_supported (i : I) (v : Plane K (F.tag i)) : F.Supported i (F.atH i v) := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp [atH, Pi.single_eq_of_ne hj]

omit [NeZero (2 : K)] in
theorem atF_supported (i : I) (v : F.U i) : F.Supported i (F.atF i v) := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp [atF, Pi.single_eq_of_ne hj]

theorem rowCount_axis (hK : Form.NaturalScalars K) {c : F.G Y l} (hz : c.x = 0)
    {i : I} {r : K} (hr : r ≠ 0) (hc : c.c = axis Y i r) :
    rowCount c = Nat.card K ^ (2 * F.tag i) := by
  let H : Fib c → Plane K (F.tag i) := fun a => a.val.x.2.2 i
  have hs : Function.Surjective H := by
    intro v
    exact ⟨⟨⟨F.atH i v, 0⟩, J_of_supported hK hz hr hc (atH_supported i v)⟩,
      by simp [H, atH]⟩
  let g : Plane K (F.tag i) → Fib c → F.G Y l :=
    fun v a => (F.form Y l).central (axis Y i (Plane.ω v (H a)))
  have he : row c = g ∘ H := by
    funext a d
    exact J_internal a.property d.property hc
  have hi : Function.Injective g := by
    intro v w h
    apply Plane.nondegenerate
    intro z
    obtain ⟨a,rfl⟩ := hs z
    exact axis_injective (D := D) (Y := Y) i
      ((F.form Y l).central_injective (congrFun h a))
  rw [rowCount, he, hs.range_comp, ← Nat.card_congr (Equiv.ofInjective g hi)]
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add, two_mul]

variable [Finite K]

theorem rowCount_eq (hK : Form.NaturalScalars K) {c : F.G Y l} (hz : c.x = 0) (i : I) :
    rowCount c = Nat.card K ^ (2 * F.tag i) ↔ ∃ r, r ≠ 0 ∧ c.c = axis Y i r := by
  refine ⟨fun he => ?_, fun ⟨_,hr,hc⟩ => rowCount_axis hK hz hr hc⟩
  by_cases h : ∃ j r, r ≠ 0 ∧ c.c = axis Y j r
  · obtain ⟨j,r,hr,hc⟩ := h
    have e := (rowCount_axis hK hz hr hc).symm.trans he
    have m := Nat.pow_right_injective (show 2 ≤ Nat.card K from Finite.one_lt_card) e
    have hj : j = i := F.tag_inj (by omega)
    subst j
    exact ⟨r,hr,hc⟩
  push Not at h
  rw [rowCount_other h] at he
  have hh := F.tag_pos i
  exact False.elim ((Nat.one_lt_pow (show 2 * F.tag i ≠ 0 by omega)
    (Finite.one_lt_card (α := K))).ne he)

variable {l' : Label K X D}
theorem private_map (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')
    (i : I) {r : K} (hr : r ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ f ((F.form Y l).central (axis Y i r)) =
      (F.form Y l').central (axis Y i s) := by
  let c := (F.form Y l).central (axis Y i r)
  have hz : (f c).x = 0 := by
    apply (F.center_eq Y l' _).mp
    apply Subgroup.mem_center_iff.mpr
    intro b
    obtain ⟨a,rfl⟩ := f.surjective b
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp ((F.form Y l).central_mem _)) a]
  have e := (rowCount_map f c).trans (rowCount_axis hK (c := c) rfl hr rfl)
  obtain ⟨s,hs,he⟩ := (rowCount_eq hK hz i).mp e
  exact ⟨s,hs,Form.Point.ext hz he⟩

omit [Finite K] in
theorem direction_iff (hK : Form.NaturalScalars K) {c : F.G Y l} (hz : c.x = 0)
    {i : I} {r : K} (hr : r ≠ 0) (hc : c.c = axis Y i r) (a : F.G Y l) :
    direction c a ↔ a.x.1 ∈ (F.U i).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨b,hb,he⟩ u hu
    let d : F.G Y l := ⟨F.atF i ⟨u,hu⟩,0⟩
    have e := he d (J_of_supported hK hz hr hc (atF_supported _ _))
    rw [Form.comm_eq_one, Form.x_mul] at e
    change (F.form Y l).pair (a.x + b.x) (F.atF i ⟨u,hu⟩) = 0 at e
    rw [pair_F, axis_eq_zero, Prod.fst_add, J_no_X hb, add_zero] at e
    exact e
  · intro h
    let b : F.G Y l := ⟨F.atH i (-a.x.2.2 i), 0⟩
    have hb : J c b := J_of_supported hK hz hr hc (atH_supported _ _)
    refine ⟨b, hb, fun d hd => ?_⟩
    rw [Form.comm_eq_one, ← (F.form Y l).alt.neg, supported_pair (J_supported hd hc)]
    have hx : (a * b).x.1 = a.x.1 := by simp [b, atH]
    have hh : (a * b).x.2.2 i = 0 := by simp [b, atH]
    rw [neg_eq_zero, axis_eq_zero]
    simp only [priv, hx, J_no_X hd, hh, Plane.ω_zero, LinearMap.zero_apply,
      h _ (d.x.2.1 i).property, sub_zero, add_zero]

theorem map_direction (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')
    (i : I) (a : F.G Y l) (ha : a.x.1 ∈ (F.U i).dualAnnihilator) :
    (f a).x.1 ∈ (F.U i).dualAnnihilator := by
  let c := (F.form Y l).central (axis Y i 1)
  have hc := (direction_iff hK (c := c) rfl (i := i) one_ne_zero rfl a).mpr ha
  obtain ⟨s,hs,e⟩ := private_map hK f i one_ne_zero
  have h := direction_map f hc
  change direction (f ((F.form Y l).central (axis Y i 1))) (f a) at h
  rw [e] at h
  exact (direction_iff hK rfl hs rfl (f a)).mp h

theorem map_no_X (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')
    {a : F.G Y l} (ha : a.x.1 = 0) : (f a).x.1 = 0 := by
  obtain ⟨i, _, _, hi, _⟩ := F.full
  have h := map_direction hK f i a (by rw [ha]; exact Submodule.zero_mem _)
  apply LinearMap.ext
  intro u
  exact (Submodule.mem_dualAnnihilator _).mp h u (by rw [hi]; trivial)

variable [Fintype I]
theorem map_private_span (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')
    (c : I → K) : ∃ d : I → K,
    f ((F.form Y l).central (c,0,0)) = (F.form Y l').central (d,0,0) := by
  apply F.axis_induction Y l (fun a => ∃ d : I → K, f a = (F.form Y l').central (d,0,0))
  · exact ⟨0, map_one _⟩
  · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u + v, ?_⟩
    rw [map_mul, hu, hv, ← Form.central_add]
    simp
  · intro i r
    by_cases hr : r = 0
    · subst r
      rw [axis_zero, Form.central_zero]
      exact ⟨0, map_one _⟩
    obtain ⟨s,_,e⟩ := private_map hK f i hr
    exact ⟨Pi.single i s, e⟩

omit [Finite K] [Fintype I] [DecidableEq I] in
theorem label_iff [Nontrivial D] (a : F.G Y l) :
    (∀ b, ∃ c : I → K, ⁅a,b⁆ = (F.form Y l).central (c,0,0)) ↔
      a.x.1 ∈ l.dir.dualAnnihilator := by
  rw [← Label.wedge_radical]
  constructor
  · intro h φ
    obtain ⟨c,e⟩ := h ⟨F.atX φ,0⟩
    rw [Form.comm_eq] at e
    exact congrArg (fun w : Output K I D Y => w.2.1) ((F.form Y l).central_injective e)
  · intro h b
    exact ⟨F.priv a.x b.x, by rw [Form.comm_eq, pair_eq, h]⟩

theorem map_label [Nontrivial D] (hK : Form.NaturalScalars K) (f : F.G Y l ≃* F.G Y l')
    (a : F.G Y l) (ha : a.x.1 ∈ l.dir.dualAnnihilator) :
    (f a).x.1 ∈ l'.dir.dualAnnihilator := by
  apply (label_iff (f a)).mp
  intro b
  obtain ⟨d, rfl⟩ := f.surjective b
  obtain ⟨c,e⟩ := (label_iff a).mpr ha d
  rw [← map_commutatorElement, e]
  exact map_private_span hK f c

end Frame
end PersistentTrace.Encoding
