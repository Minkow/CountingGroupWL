module
public import Proof.GroupQuotient

@[expose] public section

/-! # From the table algorithm to the quotient formulation on every promised input -/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Recognition.Central
open Module
variable {G I : Type} [Group G] [Finite G] (h : Central G) (p : ℕ) [Fact p.Prime]

def rowRank (c : G) :=
  Nat.log p ((Subgroup.centralizer (h.internal c : Set G)).relIndex (h.internal c))

def rankCandidate (j : ℕ) (c : G) :=
  c ∈ Subgroup.center G ∧ c ≠ 1 ∧ h.rowRank p c = 2*j

theorem row_power (hp : ∀ x : G, x ^ p = 1) (c : G) :
    rowCount c = p ^ (h.rowRank p c) := by
  have g : IsPGroup p G := fun x => ⟨1, by rw [pow_one,hp]⟩
  have q := (g.to_subgroup (h.internal c)).to_quotient (h.rowHom c).ker
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp q
  have he : rowCount c = p^n := by
    rw [← h.index_eq]
    change ((Subgroup.centralizer (h.internal c : Set G)).subgroupOf (h.internal c)).index = _
    rw [← h.row_ker,Subgroup.index_eq_card,hn]
  rw [rowRank,h.index_eq,he,Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem rankCandidate_iff (hp : ∀ x : G, x ^ p = 1) (j : ℕ) (c : G) :
    h.rankCandidate p j c ↔ candidate p j c := by
  rw [rankCandidate,candidate,h.row_power p hp]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt).eq_iff.symm

variable (tag : I → ℕ) (f q t : I)

def checks (c : I → G) : Prop :=
  (∀ i, h.rankCandidate p (tag i) (c i)) ∧
  (∀ i d, h.rankCandidate p (tag i) d → Subgroup.zpowers (c i) = Subgroup.zpowers d) ∧
  (∀ i, h.D (c f) ≤ h.D (c i)) ∧ h.D (c f) ≤ h.labels c

theorem checks_iff (hp : ∀ x : G, x ^ p = 1) (c : I → G) :
    h.checks p tag f c ↔ valid p tag f c := by
  simp only [checks,rankCandidate_iff _ _ hp,valid]
  constructor
  · rintro ⟨hc,hl,hi,hs⟩
    refine ⟨hc,fun i d hd => (line_iff hp (hc i).2.1 hd.2.1).mpr (hl i d hd),?_⟩
    intro x hx
    have he := (h.mem_D _ _).mpr hx
    exact ⟨fun i => (h.mem_D _ _).mp (hi i he),hs he⟩
  · rintro ⟨hc,hl,hx⟩
    refine ⟨hc,fun i d hd => (line_iff hp (hc i).2.1 hd.2.1).mp (hl i d hd),?_,?_⟩
    · intro i x hxf
      exact (h.mem_D _ _).mpr ((hx x ((h.mem_D _ _).mp hxf)).1 i)
    · intro x hxf
      exact (hx x ((h.mem_D _ _).mp hxf)).2

variable {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Finite A]

theorem dimensions [Fintype G] (c : I → G) (C : Coordinates (direction (c f)) A) :
    primalGap (fun i => C.image (p := p) (h.D (c i))) (C.image (h.labels c)) q t ↔
      gap (fun i => restricted (ZMod p) (direction (c f)) (direction (c i)))
        (restricted (ZMod p) (direction (c f)) (labelDir c)) q t := by
  rw [primal_iff]
  let _ : FiniteDimensional (ZMod p) A := Module.Finite.of_finite
  exact gap_equiv q t C.pullEquiv (fun i => C.pull_mem (h.mem_D (c i)))
    (C.pull_mem (D := h.labels c) (fun _ => Iff.rfl))

/-- This statement uses subgroup indices, equality of central lines,
the elementary abelian quotient, and endomorphisms of that quotient.
The two spaces compared here have the membership characterizations
primary_iff and secondary_iff. -/
def quotientTest : Prop :=
  ∃ c : I → G, h.checks p tag f c ∧
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (ZMod p) A) (_ : Finite A)
        (C : Coordinates (direction (c f)) A),
      primalGap (fun i => C.image (p := p) (h.D (c i))) (C.image (h.labels c)) q t

theorem formulation (hp : ∀ x : G, x ^ p = 1) :
    h.quotientTest p tag f q t ↔ accepts (ZMod p) tag f q t G := by
  let _ := Fintype.ofFinite G
  rw [accepts,Nat.card_zmod]
  constructor
  · rintro ⟨c,hc,V,gv,mv,fv,C,ht⟩
    exact ⟨c,(h.checks_iff p tag f hp c).mp hc,(h.dimensions p f q t c C).mp ht⟩
  · rintro ⟨c,hc,ht⟩
    obtain ⟨V,gv,mv,fv,⟨C⟩⟩ := h.quotient_exists hp (c f)
    exact ⟨c,(h.checks_iff p tag f hp c).mpr hc,V,gv,mv,fv,C,
      (h.dimensions p f q t c C).mpr ht⟩
end PersistentTrace.Encoding.Recognition.Central
