module
public import Proof.GroupCost
public import Proof.Extension

@[expose] public section

/-!
# The additive extension obstruction

This argument accepts an arbitrary target set and any predicate implying
the certified directions. It therefore also applies to bits of a larger
table under a guard. No candidate outside that predicate is used.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Module Matrix
variable {K X D I Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]

section Adjoints
variable [FiniteDimensional K X]

def adj (T : Dual K X →ₗ[K] Dual K X) : X →ₗ[K] X :=
  (evalEquiv K X).symm.toLinearMap ∘ₗ T.dualMap ∘ₗ (evalEquiv K X).toLinearMap

theorem adj_eval (T : Dual K X →ₗ[K] Dual K X) (x : X) (φ : Dual K X) :
    φ (adj T x) = T φ x := by
  change evalEquiv K X ((evalEquiv K X).symm (T.dualMap (evalEquiv K X x))) φ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem adj_maps (T : Dual K X →ₗ[K] Dual K X) (U W : Submodule K X) :
    (∀ x ∈ U, adj T x ∈ W) ↔
    (∀ φ ∈ W.dualAnnihilator, T φ ∈ U.dualAnnihilator) := by
  constructor
  · intro h φ hφ
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    rw [← adj_eval]
    exact (Submodule.mem_dualAnnihilator _).mp hφ _ (h x hx)
  · intro h x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    rw [adj_eval]
    exact (Submodule.mem_dualAnnihilator _).mp (h φ hφ) _ hx
end Adjoints

namespace Frame
variable {F : Frame K I X} {l l' : Label K X D} {B : Type}

def projection (a : F.G Y l) : Dual K X := a.x.1
@[simp] theorem projection_mul (a c : F.G Y l) : projection (a*c) = projection a + projection c := rfl

def liftX (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X D) (φ : Dual K X) : F.G Y l := ⟨F.atX φ,0⟩

@[simp] theorem projection_lift (φ : Dual K X) :
    projection (F.liftX Y l φ) = φ := rfl

theorem factor_X {L : Type} [AddCommGroup L] [Module K L]
    (hK : Form.NaturalScalars K) (u : F.G Y l → L)
    (hm : ∀ a c, u (a*c) = u a + u c) (hz : ∀ a, a.x.1 = 0 → u a = 0) :
    ∃ T : Dual K X →ₗ[K] L, ∀ a, u a = T a.x.1 := by
  have equal (a c : F.G Y l) (e : a.x.1 = c.x.1) : u a = u c := by
    calc
      u a = u (a*c⁻¹*c) := by rw [inv_mul_cancel_right]
      _ = u c := by
        rw [hm, hz _ (by simp [e]), zero_add]
  let f : Dual K X →+ L :=
    { toFun := fun φ => u (F.liftX Y l φ)
      map_zero' := hz _ rfl
      map_add' := fun φ ψ => (equal (F.liftX Y l (φ + ψ)) (F.liftX Y l φ * F.liftX Y l ψ) rfl).trans (hm _ _) }
  let T : Dual K X →ₗ[K] L :=
    { f with
      map_smul' := by
        intro r x
        obtain ⟨m,rfl⟩ := hK r
        simp only [RingHom.id_apply, Nat.cast_smul_eq_nsmul]
        exact map_nsmul f m x }
  exact ⟨T, fun a => equal a (F.liftX Y l a.x.1) rfl⟩

variable (ok : F.G Y l → B → Prop) (π : B → Dual K X)
def respects (l' : Label K X D) : Prop := ∀ a b, ok a b →
    (∀ i, a.x.1 ∈ (F.U i).dualAnnihilator ↔ π b ∈ (F.U i).dualAnnihilator) ∧
    (a.x.1 ∈ l.dir.dualAnnihilator ↔ π b ∈ l'.dir.dualAnnihilator)

theorem span_restrict {u : F.G Y l → Dual K X} (hu : Extension.Solution K ok π u)
    (a : F.G Y l) (U : Submodule K X) (h : ∀ b, ok a b → π b ∈ U.dualAnnihilator) :
    u a ∈ U.dualAnnihilator := by
  have hp : Extension.Allowed K ok π a ≤ U.dualAnnihilator := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact h b hb
  exact hp (hu.1 a)

theorem forward_directions {u : F.G Y l → Dual K X} (hu : Extension.Solution K ok π u)
    (ho : respects ok π l') (a : F.G Y l) (i : I) (ha : a.x.1 ∈ (F.U i).dualAnnihilator) :
    u a ∈ (F.U i).dualAnnihilator :=
  span_restrict ok π hu a _ (fun b hb => ((ho a b hb).1 i).mp ha)

theorem solution_map [FiniteDimensional K X] (hK : Form.NaturalScalars K)
    {u : F.G Y l → Dual K X} (hu : Extension.Solution K ok π u) (ho : respects ok π l') :
    ∃ T : Dual K X →ₗ[K] Dual K X,
      (∀ a, u a = T a.x.1) ∧ F.Fixes (adj T) ∧ l'.Carries l (adj T) := by
  have hz (a : F.G Y l) (ha : a.x.1 = 0) : u a = 0 := by
    obtain ⟨i,_,_,hi,_⟩ := F.full
    have h := forward_directions ok π hu ho a i (by rw [ha]; exact Submodule.zero_mem _)
    apply LinearMap.ext
    intro x
    exact (Submodule.mem_dualAnnihilator _).mp h x (by rw [hi]; trivial)
  obtain ⟨T,hT⟩ := factor_X hK u hu.2 hz
  refine ⟨T,hT,?_,?_⟩
  · intro i
    apply (adj_maps T (F.U i) (F.U i)).mpr
    intro φ hφ
    have h := forward_directions ok π hu ho (F.liftX Y l φ) i hφ
    rw [hT] at h
    exact h
  · apply (adj_maps T l'.dir l.dir).mpr
    intro φ hφ
    let a := F.liftX Y l φ
    have h := span_restrict ok π hu a l'.dir (fun b hb => (ho a b hb).2.mp hφ)
    rw [hT] at h
    exact h

end Frame

namespace Pattern
variable {n t B : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
    (A : t → Matrix n n K) (b : t) (i : n)
local notation "E₀" => Matrix.single i i (1 : K)
local notation "G₀" => Form.Point (form A b Y E₀ 0)
variable (ok : (form A b Y (Matrix.single i i 1) 0).Point → B → Prop)
    (π : B → Dual K (Ambient K n t))

def qName (b : t) : Name b := .inr (.inl ((b,false),true))

theorem forced_zeroQ (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (ho : Frame.respects ok π (label A b E₀ 1)) {u : G₀ → Dual K (Ambient K n t)}
    (hu : Extension.Solution K ok π u) (a : G₀) : u a ∈ (Q (b,false)).dualAnnihilator := by
  obtain ⟨T,hT,hfix,hc⟩ := Frame.solution_map ok π hK hu ho
  obtain ⟨r,hf,e⟩ := (normal_iff hA).mp hfix
  rw [e] at hc
  have hd : r.δ = 0 := by simpa using (trace_transport hf hc).symm
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨x,rfl⟩
  rw [hT, ← adj_eval, e, r.act_q, hd, zero_smul, map_zero, map_zero]

theorem distinguishing_row : ∃ a : G₀, a.x.1 ∉ (Q (b,false)).dualAnnihilator := by
  let x : Vec K n := Pi.single i 1
  have hn : q (b,false) x ≠ 0 := by
    intro h
    have e := congrArg (fun w : Ambient K n t => w.2.2.2 (b,false) i) h
    simp [q_apply, x] at e
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_ne_zero K hn
  refine ⟨(frame A b).liftX Y (label A b E₀ 0) φ, ?_⟩
  intro h
  exact hφ ((Submodule.mem_dualAnnihilator _).mp h _ (LinearMap.mem_range_self _ x))

/-- Every assignment still allowed in one explicit row is impossible
in the additive extension system. -/
theorem extension_obstruction (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (ho : Frame.respects ok π (label A b E₀ 1)) :
    ∃ a, ∀ d, ok a d → ¬ ∃ u, Extension.Solution K ok π u ∧ u a = π d := by
  obtain ⟨a,ha⟩ := distinguishing_row (Y := Y) A b i
  refine ⟨a, ?_⟩
  rintro d hd ⟨u, hu, he⟩
  apply ha
  apply ((ho a d hd).1 (qName b)).mpr
  rw [← he]
  exact forced_zeroQ A b i ok π hK hA ho hu a

end Pattern
end PersistentTrace.Encoding
