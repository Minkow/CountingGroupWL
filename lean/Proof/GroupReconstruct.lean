module
public import Proof.GroupDecision

@[expose] public section

/-! # Reconstruction correctness for every permitted choice of generators -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Frame
open Recognition Module
open scoped commutatorElement
variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l : Label K X D} [DecidableEq I]

def axes (c : I → F.G Y l) : Prop :=
  ∀ i, ∃ r : K, r ≠ 0 ∧ c i = (F.form Y l).central (axis Y i r)

def canonical (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) (i : I) : F.G Y l :=
  (F.form Y l).central (axis Y i 1)

theorem canonical_axes : axes (F.canonical Y l) := fun _ => ⟨1,one_ne_zero,rfl⟩

theorem axis_power (hK : Form.NaturalScalars K) (i : I) {r : K} (hr : r ≠ 0) (s : K) :
    ∃ m : ℕ, (F.form Y l).central (axis Y i r) ^ m = (F.form Y l).central (axis Y i s) := by
  obtain ⟨m,hm⟩ := hK (s/r)
  refine ⟨m,?_⟩
  rw [Form.pow_formula, Form.x_central, Form.c_central, smul_zero, axis_smul, hm,
    div_mul_cancel₀ _ hr]
  rfl

omit [DecidableEq I] in
def privateCenters (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) : Subgroup (F.G Y l) where
  carrier := {a | ∃ v : I → K, a = (F.form Y l).central (v,0,0)}
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w, by rw [← Form.central_add]; simp⟩
  inv_mem' := by
    rintro _ ⟨v,rfl⟩
    refine ⟨-v, ?_⟩
    apply Form.Point.ext <;> simp

variable {c : I → F.G Y l} (hK : Form.NaturalScalars K)

include hK in
theorem generate [Fintype I] (hc : axes c) :
    Subgroup.closure (Set.range c) = F.privateCenters Y l := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨r,_,e⟩ := hc i
    exact ⟨Pi.single i r,e⟩
  · rintro _ ⟨v,rfl⟩
    let H := Subgroup.closure (Set.range c)
    apply F.axis_induction Y l (· ∈ H) H.one_mem (fun _ _ ha hb => H.mul_mem ha hb)
    intro i s
    obtain ⟨r,hr,e⟩ := hc i
    obtain ⟨m,hm⟩ := axis_power (F := F) (Y := Y) (l := l) hK i hr s
    rw [← hm, ← e]
    exact H.pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) m

variable [NeZero (2 : K)]
include hK in
theorem candidate_iff [Finite K] (i : I) (a : F.G Y l) :
    candidate (Nat.card K) (F.tag i) a ↔
      ∃ r : K, r ≠ 0 ∧ a = (F.form Y l).central (axis Y i r) := by
  constructor
  · rintro ⟨ha,_,h⟩
    have hz := (F.center_eq Y l a).mp ha
    obtain ⟨r,hr,e⟩ := (rowCount_eq hK hz i).mp h
    exact ⟨r,hr,Form.Point.ext hz e⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨(F.form Y l).central_mem _,?_,rowCount_axis hK rfl hr rfl⟩
    rw [ne_eq,Form.central_eq_one,axis_eq_zero]
    exact hr

include hK in
theorem axes_direction (hc : axes c) (i : I) (a : F.G Y l) :
    direction (c i) a ↔ a.x.1 ∈ (F.U i).dualAnnihilator := by
  obtain ⟨r,hr,e⟩ := hc i
  rw [e]
  exact direction_iff hK rfl hr rfl a

include hK in
theorem axes_label [Fintype I] [Nontrivial D] (hc : axes c) (a : F.G Y l) :
    labelDir c a ↔ a.x.1 ∈ l.dir.dualAnnihilator := by
  rw [labelDir, generate hK hc, ← label_iff]
  exact Iff.rfl

include hK in
theorem axes_full (hc : axes c) {f : I} (hf : F.U f = ⊤) (a : F.G Y l) :
    direction (c f) a ↔ a.x.1 = 0 := by
  rw [axes_direction hK hc, hf, Submodule.dualAnnihilator_top, Submodule.mem_bot]

include hK in
theorem axes_valid [Finite K] [Fintype I] [Nontrivial D] {f : I} (hf : F.U f = ⊤) :
    valid (Nat.card K) F.tag f c ↔ axes c := by
  constructor
  · exact fun h i => (candidate_iff hK i _).mp (h.1 i)
  · intro hc
    refine ⟨fun i => (candidate_iff hK i _).mpr (hc i), ?_, ?_⟩
    · intro i d hd
      obtain ⟨s,_,rfl⟩ := (candidate_iff hK i d).mp hd
      obtain ⟨r,hr,e⟩ := hc i
      rw [e]
      exact axis_power hK i hr s
    · intro a ha
      have hx := (axes_full hK hc hf a).mp ha
      exact ⟨fun i => (axes_direction hK hc i a).mpr (by rw [hx]; exact Submodule.zero_mem _),
        (axes_label hK hc a).mpr (by rw [hx]; exact Submodule.zero_mem _)⟩

variable {f : I} (hc : axes c) (hf : F.U f = ⊤)

/-- The quotient-dual coordinates are obtained by ordinary evaluation. -/
def evaluations (hK : Form.NaturalScalars K) (hc : axes c) (hf : F.U f = ⊤) :
    X →ₗ[K] coeff K (direction (c f)) where
  toFun x := ⟨fun a => a.x.1 x,
    fun _ _ => rfl, fun a ha => by change a.x.1 x = 0; rw [(axes_full hK hc hf a).mp ha]; rfl⟩
  map_add' x y := by
    apply Subtype.ext
    funext a
    exact map_add a.x.1 x y
  map_smul' k x := by
    apply Subtype.ext
    funext a
    exact map_smul a.x.1 k x

theorem evaluations_inj : Function.Injective (evaluations hK hc hf) := by
  intro x y e
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val e) (F.liftX Y l φ))

def recover [FiniteDimensional K X] :
    X ≃ₗ[K] coeff K (direction (c f)) :=
  LinearEquiv.ofBijective (evaluations hK hc hf) ⟨evaluations_inj hK hc hf, by
    intro u
    obtain ⟨T,hT⟩ := factor_X hK u.val u.property.1 fun a ha =>
      u.property.2 a ((axes_full hK hc hf a).mpr ha)
    obtain ⟨x,rfl⟩ := (evalEquiv K X).surjective T
    exact ⟨x, Subtype.ext (funext fun a => (hT a).symm)⟩⟩

variable [FiniteDimensional K X]

theorem recover_mem {E : F.G Y l → Prop} (U : Submodule K X)
    (he : ∀ a, E a ↔ a.x.1 ∈ U.dualAnnihilator) (x : X) :
    recover hK hc hf x ∈ restricted K (direction (c f)) E ↔ x ∈ U := by
  rw [mem_restricted, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro h φ hφ
    exact h (F.liftX Y l φ) ((he _).mpr hφ)
  · intro h a ha
    exact h a.x.1 ((he _).mp ha)

variable [Finite K] [Fintype I] [Nontrivial D]
include hK hf in
theorem recognition (q t : I) :
    accepts K F.tag f q t (F.G Y l) ↔ gap F.U l.dir q t := by
  have eq (v : I → F.G Y l) (hv : axes v) :
      gap F.U l.dir q t ↔
      gap (fun i => restricted K (direction (v f)) (direction (v i)))
        (restricted K (direction (v f)) (labelDir v)) q t := by
    let e := recover hK hv hf
    let _ : FiniteDimensional K (coeff K (direction (v f))) :=
      Module.Finite.equiv e
    exact gap_equiv q t e (fun i => recover_mem hK hv hf _ (axes_direction hK hv i))
      (recover_mem hK hv hf _ (axes_label hK hv))
  constructor
  · rintro ⟨v,hv,ht⟩
    exact (eq v ((axes_valid hK hf).mp hv)).mpr ht
  · intro h
    exact ⟨F.canonical Y l, (axes_valid hK hf).mpr canonical_axes,
      (eq _ canonical_axes).mp h⟩

end PersistentTrace.Encoding.Frame
