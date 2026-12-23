module
public import Proof.Indexing
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The numbered subspaces

The first five constructors are the separated line, its complementary
summand, the output check, and two copies of the whole space. Each
subsequent pair is indexed by a Boolean, with false for the P condition
and true for the Q condition. The final entries impose paired shears.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Matrix
variable {K n t : Type} [Field K] [DecidableEq t]

abbrev Name (b : t) := Fin 5 ⊕ (Block t × Bool) ⊕
  ({i : Block t // i ≠ (b,false)} × Bool) ⊕ (t × Bool) ⊕ t

def T (i : Block t) : Submodule K (Ambient K n t) :=
  LinearMap.range (p i) ⊔ LinearMap.range (q i)
def Q (i : Block t) : Submodule K (Ambient K n t) :=
  LinearMap.range (q i)

def graphP (i j : Block t) (B : Vec K n →ₗ[K] Vec K n) :
    Submodule K (Ambient K n t) :=
  LinearMap.range (p i + p j ∘ₗ B) ⊔ (Q i ⊔ Q j)
def graphQ (i j : Block t) (B : Vec K n →ₗ[K] Vec K n) :
    Submodule K (Ambient K n t) :=
  LinearMap.range (q i + q j ∘ₗ B)
def diagonal (i : t) : Submodule K (Ambient K n t) :=
  LinearMap.range (p (i,false) + p (i,true)) ⊔ LinearMap.range (q (i,false) + q (i,true))

variable [Fintype t] [Fintype n] (A : t → Matrix n n K) (b : t)
def check : Submodule K (Ambient K n t) :=
  LinearMap.range putX ⊔ (LinearMap.ker (read A)).map putQ

def space : Name b → Submodule K (Ambient K n t)
  | .inl 0 => LinearMap.range putZ
  | .inl 1 => LinearMap.ker takeZ
  | .inl 2 => check A
  | .inl _ => ⊤
  | .inr (.inl (i,false)) => T i
  | .inr (.inl (i,true)) => Q i
  | .inr (.inr (.inl (i,false))) => graphP (b,false) i.val LinearMap.id
  | .inr (.inr (.inl (i,true))) => graphQ (b,false) i.val LinearMap.id
  | .inr (.inr (.inr (.inl (i,false)))) => graphP (b,false) (b,true) (A i).mulVecLin
  | .inr (.inr (.inr (.inl (i,true)))) => graphQ (b,false) (b,true) (A i).mulVecLin
  | .inr (.inr (.inr (.inr i))) => diagonal i

theorem card_name : Fintype.card (Name b) = 11 * Fintype.card t + 3 := by
  have hs : Fintype.card {i : Block t // i ≠ (b,false)} = Fintype.card (Block t) - 1 := by
    simp
  have hp : 0 < Fintype.card t := Fintype.card_pos_iff.mpr ⟨b⟩
  simp only [Name, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
  omega

/-- Reserve the first three tags for one full space, Q₁ and T₁.
The labels are numbered from one. The program works with offsets 0, 1, 2. -/
def numbering : Name b ≃ Fin (11 * Fintype.card t + 3) :=
  Index.put (Fintype.equivFinOfCardEq (card_name b))
    (.inl 3) (.inr (.inl ((b,false),true))) (.inr (.inl ((b,false),false)))
    ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩

theorem numbering_spec : numbering b (.inl 3) = ⟨0,by omega⟩ ∧
    numbering b (.inr (.inl ((b,false),true))) = ⟨1,by omega⟩ ∧
    numbering b (.inr (.inl ((b,false),false))) = ⟨2,by omega⟩ := by
  apply Index.spec <;> simp

def frame : Frame K (Name b) (Ambient K n t) where
  U := space A b
  tag i := (numbering b i).val + 1
  tag_pos _ := Nat.zero_lt_succ _
  tag_inj := by
    intro i j e
    exact (numbering b).injective (Fin.ext (Nat.add_right_cancel e))
  full := ⟨.inl 3, .inl 4, by simp, rfl, rfl⟩

theorem tag_bound (i : Name b) : (frame A b).tag i ≤ 11 * Fintype.card t + 3 := by
  exact (numbering b i).isLt

def Preserves (g : Ambient K n t →ₗ[K] Ambient K n t) (L : Submodule K (Ambient K n t)) :=
  ∀ x ∈ L, g x ∈ L

structure Conditions (g : Ambient K n t →ₗ[K] Ambient K n t) : Prop where
  line : Preserves g (LinearMap.range putZ)
  star : Preserves g (LinearMap.ker takeZ)
  out : Preserves g (check A)
  ts : ∀ i, Preserves g (T i)
  qs : ∀ i, Preserves g (Q i)
  idP : ∀ j, j ≠ (b,false) → Preserves g (graphP (b,false) j LinearMap.id)
  idQ : ∀ j, j ≠ (b,false) → Preserves g (graphQ (b,false) j LinearMap.id)
  matP : ∀ i, Preserves g (graphP (b,false) (b,true) (A i).mulVecLin)
  matQ : ∀ i, Preserves g (graphQ (b,false) (b,true) (A i).mulVecLin)
  diag : ∀ i, Preserves g (diagonal i)

theorem fixes_iff (g : Ambient K n t →ₗ[K] Ambient K n t) :
    (frame A b).Fixes g ↔ Conditions A b g := by
  constructor
  · intro h
    exact ⟨h (.inl 0), h (.inl 1), h (.inl 2),
      fun i => h (.inr (.inl (i,false))), fun i => h (.inr (.inl (i,true))),
      fun i hi => h (.inr (.inr (.inl (⟨i,hi⟩,false)))),
      fun i hi => h (.inr (.inr (.inl (⟨i,hi⟩,true)))),
      fun i => h (.inr (.inr (.inr (.inl (i,false))))),
      fun i => h (.inr (.inr (.inr (.inl (i,true))))),
      fun i => h (.inr (.inr (.inr (.inr i))))⟩
  · intro h i
    rcases i with i | ⟨i, _|_⟩ | ⟨i, _|_⟩ | ⟨i, _|_⟩ | i
    · fin_cases i
      · exact h.line
      · exact h.star
      · exact h.out
      · exact fun _ _ => Submodule.mem_top
      · exact fun _ _ => Submodule.mem_top
    · exact h.ts i
    · exact h.qs i
    · exact h.idP i i.property
    · exact h.idQ i i.property
    · exact h.matP i
    · exact h.matQ i
    · exact h.diag i

omit [Fintype t] [Fintype n] in
theorem graphP_rel {i j : Block t} (hij : j ≠ i) {B : Vec K n →ₗ[K] Vec K n}
    {w : Ambient K n t} (hw : w ∈ graphP i j B) :
    w.2.2.1 j = B (w.2.2.1 i) := by
  obtain ⟨_, ⟨v,rfl⟩, z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨_, ⟨u,rfl⟩, _, ⟨x,rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
  simp [p_apply, q_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]

omit [Fintype t] [Fintype n] in
theorem graphQ_rel {i j : Block t} (hij : j ≠ i) {B : Vec K n →ₗ[K] Vec K n}
    {w : Ambient K n t} (hw : w ∈ graphQ i j B) :
    w.2.2.2 j = B (w.2.2.2 i) := by
  obtain ⟨v,rfl⟩ := hw
  simp [q_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]

omit [Fintype t] [Fintype n] in
theorem diagonal_rel {i : t} {w : Ambient K n t} (hw : w ∈ diagonal i) :
    w.2.2.2 (i,false) = w.2.2.2 (i,true) := by
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  simp [p_apply, q_apply]

namespace Normal
variable (g : Normal K n t)
omit [Fintype t] in
theorem fixes_Q (i : Block t) : Preserves g.act (Q i) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_, (g.act_q i x).symm⟩

omit [Fintype t] in
theorem fixes_T (i : Block t) : Preserves g.act (T i) := by
  intro w hw
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add, act_p, act_q, add_assoc, ← map_add]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

omit [Fintype t] in
theorem fixes_graphP (i j : Block t) (B : Vec K n →ₗ[K] Vec K n) :
    Preserves g.act (graphP i j B) := by
  intro w hw
  obtain ⟨_,⟨x,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  refine Submodule.mem_sup.mpr ⟨_, ⟨g.α • x, rfl⟩, _,
    Submodule.add_mem_sup (show q i (g.U i.1 *ᵥ x + g.δ • y) ∈ Q i from
      LinearMap.mem_range_self _ _) (show q j (g.U j.1 *ᵥ B x + g.δ • z) ∈ Q j from
      LinearMap.mem_range_self _ _), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, act_p, act_q, B.map_smul]
  abel

omit [Fintype t] in
theorem fixes_graphQ (i j : Block t) (B : Vec K n →ₗ[K] Vec K n) :
    Preserves g.act (graphQ i j B) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨g.δ • x, ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, act_q, B.map_smul]

omit [Fintype t] in
theorem fixes_diag (i : t) : Preserves g.act (diagonal i) := by
  intro w hw
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  refine Submodule.mem_sup.mpr ⟨_, ⟨g.α • x, rfl⟩, _, ⟨g.U i *ᵥ x + g.δ • y, rfl⟩, ?_⟩
  simp only [LinearMap.add_apply, map_add, act_p, act_q]
  abel

theorem preserves (hf : ∀ x, read A (g.F x) = 0) : (frame A b).Fixes g.act := by
  rw [fixes_iff]
  refine ⟨?_, ?_, ?_, g.fixes_T, g.fixes_Q, fun j _ => g.fixes_graphP _ _ _,
    fun j _ => g.fixes_graphQ _ _ _, fun i => g.fixes_graphP _ _ _,
    fun i => g.fixes_graphQ _ _ _, g.fixes_diag⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, (g.act_Z x).symm⟩
  · intro x hx
    change x.1 = 0 at hx
    change g.ζ * x.1 = 0
    rw [hx, mul_zero]
  · intro w hw
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add, act_X, act_Q, add_assoc, ← map_add]
    refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) ⟨_, ?_, rfl⟩
    change read A y = 0 at hy
    change read A (g.F x + g.δ • y) = 0
    rw [map_add, map_smul, hf, hy, smul_zero, zero_add]

end Normal
end PersistentTrace.Encoding.Pattern
