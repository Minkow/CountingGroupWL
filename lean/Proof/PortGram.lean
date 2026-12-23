module
public import Proof.PortDirections

@[expose] public section

/-! The direct Gram test. Select the images of a basis of the private
symplectic plane. Every entry of the resulting Gram matrix is certified
by a commutator-power word test. Nondegeneracy then forces an injective
linear map. The two directions give equality of tags. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier Encoding Module
open scoped Classical commutatorElement

section Gram
variable {K J : Type} [Field K] {m n : ℕ}

def omegaL (z : Plane K n) : Module.Dual K (Plane K n) where
  toFun x := Plane.ω x z
  map_add' x y := Plane.ω_add x y z
  map_smul' a x := Plane.ω_smul a x z

/-- A nonzero scalar multiple of the source Gram matrix cannot be
realized in a plane of smaller dimension. -/
theorem gram_bound (β : Basis J K (Plane K n)) (w : J → Plane K m) {r : K}
    (hr : r ≠ 0)
    (h : ∀ i j, Plane.ω (w i) (w j) = r * Plane.ω (β i) (β j)) : n ≤ m := by
  let f := β.constr K w
  have he (j : J) : (omegaL (w j)).comp f = r • omegaL (β j) := by
    apply β.ext
    intro i
    change Plane.ω (f (β i)) (w j) = r * Plane.ω (β i) (β j)
    rw [show f (β i) = w i from β.constr_basis K w i, h]
  have hfi : Function.Injective f := by
    intro x y hxy
    have hk : omegaL x = omegaL y := by
      apply β.ext
      intro j
      change Plane.ω (β j) x = Plane.ω (β j) y
      rw [Plane.ω_swap (β j), Plane.ω_swap (β j)]
      apply congrArg Neg.neg
      apply mul_left_cancel₀ hr
      have hx : Plane.ω (f x) (w j) = r * Plane.ω x (β j) := LinearMap.congr_fun (he j) x
      have hy : Plane.ω (f y) (w j) = r * Plane.ω y (β j) := LinearMap.congr_fun (he j) y
      rw [← hx, ← hy, hxy]
    apply Plane.nondegenerate
    intro z
    rw [Plane.ω_swap x, Plane.ω_swap y]
    exact congrArg Neg.neg (LinearMap.congr_fun hk z)
  have hd := LinearMap.finrank_le_finrank_of_injective hfi
  simp only [Plane, finrank_prod, finrank_pi, Fintype.card_fin] at hd
  omega

end Gram

variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I]

def axisPoint (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) (i : I) (r : K) : F.G Y l :=
  (F.form Y l).central (Frame.axis Y i r)

def tagPoint (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) (i : I) (u : Plane K (F.tag i)) : F.G Y l :=
  ⟨F.atH i u, 0⟩

variable [NeZero (2 : K)]
variable {w : ℕ} {s : Finset (F.G Y l × F.G Y l')} {i j : I} {r r' : K}

theorem tag_J (hK : Form.NaturalScalars K) (hr : r ≠ 0) (u : Plane K (F.tag i)) :
    Encoding.J (axisPoint F Y l i r) (tagPoint F Y l i u) :=
  Frame.J_of_supported hK rfl hr rfl (Frame.atH_supported i u)

theorem tag_comm (u v : Plane K (F.tag i)) :
    ⁅tagPoint F Y l i u, tagPoint F Y l i v⁆ = axisPoint F Y l i (Plane.ω u v) := by
  rw [Form.comm_eq]
  exact congrArg (F.form Y l).central (F.pair_HH Y l i u v)

omit [NeZero (2 : K)] in
theorem axis_pow (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) (i : I) (r : K) (n : ℕ) :
    (axisPoint F Y l i r)^n = axisPoint F Y l i ((n : K)*r) := by
  rw [Form.pow_formula]
  apply Form.Point.ext
  · change (n : K) • (0 : F.Input) = 0
    exact smul_zero _
  · exact Frame.axis_smul Y i (n : K) r

namespace Live

/-- Any partner of a nonzero private central element lies on some private
axis. Two private witnesses already detect this, before comparing ranks. -/
theorem axis_candidate (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (hs : Live TableBad w s) {z : F.G Y l'} (hr : r ≠ 0)
    (hc : (axisPoint F Y l i r,z) ∈ s) :
    ∃ j : I, ∃ t : K, t ≠ 0 ∧ z = axisPoint F Y l' j t := by
  have hz : z.x = 0 := (F.center_eq Y l' z).mp ((hs.central (by omega) hc).mp
    ((F.form Y l).central_mem _))
  obtain ⟨u,v,hω⟩ := Plane.hit (F.tag_pos i) r
  let a := tagPoint F Y l i u
  let b := tagPoint F Y l i v
  have ha : ⁅a,b⁆ ≠ 1 := by
    unfold a b
    rw [ne_eq, tag_comm, hω, axisPoint, Form.central_eq_one, Frame.axis_eq_zero]
    exact hr
  have ht := hs.restrict (Finset.singleton_subset_iff.mpr hc)
  obtain ⟨a',ht₁⟩ := ht.extend_row (by rw [Finset.card_singleton]; omega) a
  obtain ⟨b',ht₂⟩ := ht₁.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) b
  have hc' : (axisPoint F Y l i r,z) ∈ ({(b,b'),(a,a'),(axisPoint F Y l i r,z)} : Finset _) := by simp
  have ha' : Encoding.J z a' := (ht₂.J_test hd hc'
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).mp (tag_J hK hr _)
  have hb' : Encoding.J z b' := (ht₂.J_test hd hc'
    (Finset.mem_insert_self _ _)).mp (tag_J hK hr _)
  have hne : ⁅a',b'⁆ ≠ 1 := fun he => ha ((ht₂.comm_one (by omega)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)).mpr he)
  have hm : ∃ j, a'.x.2.2 j ≠ 0 := by
    by_contra! h
    apply hne
    rw [Form.comm_eq_one, Frame.pair_eq]
    have hp : F.priv a'.x b'.x = 0 := by
      ext j
      simp [Frame.priv, Frame.J_no_X ha', Frame.J_no_X hb', h]
    rw [hp, Frame.J_no_X ha', Label.zero_wedge]
    rfl
  obtain ⟨j,hj⟩ := hm
  obtain ⟨t,ht',he⟩ := Frame.J_tag ha' hj
  exact ⟨j,t,ht',Form.Point.ext hz he⟩

private theorem gram_entry (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (hs : Live TableBad w s) (hr : r ≠ 0)
    (hc : (axisPoint F Y l i r,axisPoint F Y l' j r') ∈ s)
    {u v : Plane K (F.tag i)} {a b : F.G Y l'}
    (ha : (tagPoint F Y l i u,a) ∈ s) (hb : (tagPoint F Y l i v,b) ∈ s) :
    Plane.ω (a.x.2.2 j) (b.x.2.2 j) = (r⁻¹ * r') * Plane.ω u v := by
  have ha' := (hs.J_test hd hc ha).mp (tag_J hK hr u)
  have hb' := (hs.J_test hd hc hb).mp (tag_J hK hr v)
  obtain ⟨n,hn⟩ := hK (Plane.ω u v / r)
  have hx := (hs.comm_power hd ha hb hc n).mp (by
    rw [tag_comm, axis_pow, hn, div_mul_cancel₀ _ hr])
  rw [Frame.J_internal ha' hb' (i := j) (r := r') rfl, axis_pow] at hx
  have he := Frame.axis_injective (D := D) (Y := Y) j ((F.form Y l').central_injective hx)
  rw [he, hn, div_eq_mul_inv]
  ring

/-- Expanding all basis witnesses costs exactly 2·tag slots beyond the
one central pair. Each individual matrix entry uses an independent
bounded word test and can discard the other witnesses. -/
theorem axis_le (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (hs : Live TableBad w s) (hi : 1 + 2 * F.tag i ≤ w)
    (hr : r ≠ 0) (hr' : r' ≠ 0)
    (hc : (axisPoint F Y l i r,axisPoint F Y l' j r') ∈ s) :
    F.tag i ≤ F.tag j := by
  let P := Plane K (F.tag i)
  let β := finBasis K P
  let v := fun k => tagPoint F Y l i (β k)
  let C := (axisPoint F Y l i r,axisPoint F Y l' j r')
  have h₀ := hs.restrict (Finset.singleton_subset_iff.mpr hc)
  have hn : Fintype.card (Fin (finrank K P)) = 2 * F.tag i := by
    simp only [P, Plane, finrank_prod, finrank_pi, Fintype.card_fin, two_mul]
  obtain ⟨u, hu⟩ := h₀.extend_rows (I := Fin (finrank K P))
    (by rw [Finset.card_singleton, hn]; exact hi) v
  let W := fun k => (u k).x.2.2 j
  have ht (k) : (tagPoint F Y l i (β k), u k) ∈
      ({C} : Finset _) ∪ Finset.univ.image (fun t => (v t, u t)) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  apply gram_bound β W (mul_ne_zero (inv_ne_zero hr) hr')
  intro k t
  exact hu.gram_entry hK hd hr (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (ht k) (ht t)

theorem private_axis (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hs : Live TableBad w s)
    {z : F.G Y l'} (hr : r ≠ 0) (hc : (axisPoint F Y l i r,z) ∈ s) :
    ∃ t : K, t ≠ 0 ∧ z = axisPoint F Y l' i t := by
  obtain ⟨j,t,ht,rfl⟩ := hs.axis_candidate hK hd hr hc
  have h₁ := hs.axis_le hK hd (htag i) hr ht hc
  have h₂ := hs.reverseTable.axis_le hK hd (htag j) ht hr (mem_flip.mpr hc)
  have hji := F.tag_inj (le_antisymm h₂ h₁)
  subst j
  exact ⟨t,ht,rfl⟩

end Live
end PersistentTrace.Tests
