module
public import Proof.GroupNormal

@[expose] public section

/-! # Trace transport, nonisomorphism and the singular separator -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Matrix
variable {K n t : Type} [Field K] [DecidableEq t] [Fintype n] [Fintype t]
variable {A : t → Matrix n n K} {b : t} {E : Matrix n n K} {η τ : K} {r : Normal K n t}

theorem transport_vec (hf : ∀ x, read A (r.F x) = 0)
    (hc : (label A b E η).Carries (label A b E τ) r.act) (x : Vec K n) :
    boundary A r.U *ᵥ x = (τ * r.α - η * r.δ) • (E *ᵥ x) := by
  have h := hc _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))
  obtain ⟨z,hz,_,⟨y,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have ep := congrArg (fun w : Ambient K n t => w.2.2.1 (b,false)) e
  have hy : y = r.α • x := by
    simp only [label_v, Normal.act_apply, Prod.snd_add, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, p₀_left] at ep
    change a • (0 : Vec K n) + y = _ at ep
    simpa using ep
  have eq := congrArg (fun w : Ambient K n t => read A w.2.2.2) e
  simp only [label_v, Normal.act_apply, Prod.snd_add, Prod.smul_snd] at eq
  change read A (a • (0 : Blocks K n t) + sigma b (τ • (E *ᵥ y))) = _ at eq
  rw [smul_zero, zero_add, read_sigma, map_add, map_add, map_smul,
    read_sigma, hf, add_zero, output, hy, Matrix.mulVec_smul] at eq
  rw [sub_smul, mul_smul, mul_smul, smul_comm η r.δ, eq, add_sub_cancel_left]

variable [DecidableEq n]

theorem transport (hf : ∀ x, read A (r.F x) = 0)
    (hc : (label A b E η).Carries (label A b E τ) r.act) :
    boundary A r.U = (τ * r.α - η * r.δ) • E := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [smul_mulVec, transport_vec hf hc]

theorem trace_transport {i : n} (hf : ∀ x, read A (r.F x) = 0)
    (hc : (label A b (single i i 1) η).Carries (label A b (single i i 1) τ) r.act) :
    τ * r.α = η * r.δ :=
  sub_eq_zero.mp (trace_zero A r.U _ i (transport hf hc))

omit [Fintype t] in
theorem alpha_ne_zero (b : t) (i : n) (hs : Function.Surjective r.act) : r.α ≠ 0 := by
  intro hz
  obtain ⟨w,hw⟩ := hs (p (b,false) (Pi.single i 1))
  have h := congrArg (fun w : Ambient K n t => w.2.2.1 (b,false) i) hw
  simp [Normal.act_apply, p_apply, hz] at h

/-- The two label values give nonisomorphic uncoloured groups, even
after adjoining an arbitrary fixed elementary abelian central factor. -/
theorem noniso [Finite K] [NeZero (2 : K)] (hK : Form.NaturalScalars K)
    (Y : Type) [AddCommGroup Y] [Module K Y] (hA : Data (delta A) cost) (b : t) (i : n) :
    IsEmpty ((frame A b).G Y (label A b (single i i 1) 1) ≃*
      (frame A b).G Y (label A b (single i i 1) 0)) := by
  classical
  let _ : Nonempty n := ⟨i⟩
  constructor
  intro f
  obtain ⟨r,hf,he⟩ := (normal_iff hA).mp (Frame.dualIso_preserves hK f)
  have hc := Frame.dualIso_carries hK f
  have hs : Function.Surjective (Frame.dualIso hK f).toLinearMap :=
    (Frame.dualIso hK f).surjective
  rw [he] at hc hs
  apply alpha_ne_zero b i hs
  simpa using trace_transport hf hc

/-- The singular endomorphism condition from the one-table test, on
the dual side of the recovered quotient. -/
def separates (A : t → Matrix n n K) (b : t) (i : n) (η : K) : Prop :=
  let l := label A b (single i i 1) η
  ∃ g : Ambient K n t →ₗ[K] Ambient K n t,
    (frame A b).Fixes g ∧ l.Carries l g ∧
    (∀ w ∈ Q (b,false), g w = 0) ∧ ∃ w ∈ T (b,false), g w ∉ Q (b,false)

omit [Fintype t] in
theorem delta_eq_zero (b : t) (i : n) (h : ∀ w ∈ Q (b,false), r.act w = 0) : r.δ = 0 := by
  have e := h _ (show q (b,false) (Pi.single i 1) ∈ Q (b,false) from
    LinearMap.mem_range_self _ _)
  rw [r.act_q] at e
  simpa [q_apply] using congrArg (fun w : Ambient K n t => w.2.2.2 (b,false) i) e

omit [Fintype t] [DecidableEq n] in
theorem alpha_eq_zero (b : t) (h : r.α = 0) :
    ∀ w ∈ T (b,false), r.act w ∈ Q (b,false) := by
  intro w hw
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add, r.act_p, r.act_q, h, zero_smul, map_zero, zero_add, ← map_add]
  exact LinearMap.mem_range_self _ _

theorem separator_iff (hA : Data (delta A) cost) (b : t) (i : n) (η : K) :
    separates A b i η ↔ η = 0 := by
  constructor
  · rintro ⟨g,hg,hc,hq,w,hw,hne⟩
    obtain ⟨r,hf,rfl⟩ := (normal_iff hA).mp hg
    have hα : r.α ≠ 0 := fun e => hne (alpha_eq_zero b e _ hw)
    have e := trace_transport hf hc
    rw [delta_eq_zero b i hq, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hα
  · rintro rfl
    let s : Normal K n t := ⟨1, LinearMap.id, 1, 0, 0, 0⟩
    let l := label A b (single i i 1) 0
    refine ⟨s.act, s.preserves A b (by intro x; simp [s]), ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨_,hu,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hz : s.act l.z = l.z := by
        change s.act (putZ 1) = putZ 1
        rw [s.act_Z]; simp [s]
      have hv : s.act (l.v x) = l.v x := by
        simp [l, label_v, Normal.act_apply, s]
        ext j y
        simp
      rw [map_add, map_smul, hz, hv]
      exact hw
    · rintro _ ⟨x,rfl⟩
      rw [s.act_q]
      simp [s]
    · refine ⟨p (b,false) (Pi.single i 1), Submodule.mem_sup_left
        (LinearMap.mem_range_self _ _), ?_⟩
      rintro ⟨x,hx⟩
      have e := congrArg (fun w : Ambient K n t => w.2.2.1 (b,false) i) hx
      simp [p_apply, q_apply, Normal.act_apply, s] at e

end PersistentTrace.Encoding.Pattern
