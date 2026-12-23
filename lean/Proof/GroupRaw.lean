module
public import Proof.GroupEndomorph

@[expose] public section

/-! # Eliminating quotient bases from the rank comparison -/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Module

section Extension
variable {K X I : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (E : I → Submodule K X) (S : Submodule K X) (f q t : I)

def conditions (g : End K X) : Prop :=
  (∀ i, ∀ v ∈ E f ⊓ E i, g v ∈ E f ⊓ E i) ∧
  (∀ v ∈ E f ⊓ S, g v ∈ E f ⊓ S) ∧
  (∀ v ∈ E f ⊓ E q, g v = 0)

/-- We may search over all ambient matrices. Every solution on E_f
extends linearly, and the condition at f ensures restriction in the
other direction. Extending a map is not a step of the algorithm. -/
theorem ambient_gap :
    gap (fun i => (E i).comap (E f).subtype) (S.comap (E f).subtype) q t ↔
      ∃ g : End K X, conditions E S f q g ∧
        ∃ v ∈ E f ⊓ E t, g v ∉ E f ⊓ E q := by
  rw [gap_iff]
  constructor
  · rintro ⟨a,⟨ha,hs,hq⟩,x,hx,hn⟩
    obtain ⟨g,hg⟩ := ((E f).subtype.comp a).exists_extend
    have he (u : E f) : g u.val = (a u).val := LinearMap.congr_fun hg u
    refine ⟨g,⟨?_,?_,?_⟩,x.val,⟨x.property,hx⟩,?_⟩
    · intro i v hv
      let u : E f := ⟨v,hv.1⟩
      change g u.val ∈ _
      rw [he]
      exact ⟨(a u).property,ha i u hv.2⟩
    · intro v hv
      let u : E f := ⟨v,hv.1⟩
      change g u.val ∈ _
      rw [he]
      exact ⟨(a u).property,hs u hv.2⟩
    · intro v hv
      let u : E f := ⟨v,hv.1⟩
      change g u.val = 0
      rw [he,hq u hv.2]; rfl
    · rw [he]
      exact fun h => hn h.2
  · rintro ⟨g,⟨hg,hs,hq⟩,v,hv,hn⟩
    have h₀ (z : X) (hz : z ∈ E f) : g z ∈ E f := (hg f z ⟨hz,hz⟩).1
    let a : End K (E f) := g.restrict h₀
    refine ⟨a,⟨?_,?_,?_⟩,⟨v,hv.1⟩,hv.2,?_⟩
    · exact fun i x hx => (hg i x.val ⟨x.property,hx⟩).2
    · exact fun x hx => (hs x.val ⟨x.property,hx⟩).2
    · exact fun x hx => Subtype.ext (hq x.val ⟨x.property,hx⟩)
    · exact fun h => hn ⟨h₀ _ hv.1,h⟩
end Extension

namespace Row
variable {G K : Type} [Group G] (e : Listing G)

def raw (D E : G → Bool) : List (Row G K) :=
  ((e.seq ×ˢ e.seq).map fun z =>
    sub (var (z.1 * z.2)) (add (var z.1) (var z.2))) ++
  (e.seq.map fun a => if D a || E a then var a else zero)

theorem raw_length (D E : G → Bool) :
    (raw (K := K) e D E).length = e.seq.length^2 + e.seq.length := by
  simp [raw,List.length_product,pow_two]

theorem raw_weight (D E : G → Bool) :
    ∀ r ∈ raw (K := K) e D E, r.weight ≤ 5 := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    simp [weight]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    split <;> simp [weight]

variable [Field K]
theorem raw_sol (D E : G → Bool) :
    sol (raw (K := K) e D E) = coeff K (fun x => D x) ⊓ coeff K (fun x => E x) := by
  ext v
  rw [Submodule.mem_inf,mem_sol]
  constructor
  · intro h
    have hadd (a b : G) : v (a*b) = v a + v b := by
      have hz := h (sub (var (a*b)) (add (var a) (var b))) (List.mem_append_left _
        (List.mem_map.mpr ⟨(a,b), List.mem_product.mpr ⟨e.full a,e.full b⟩, rfl⟩))
      simpa [eval,sub_eq_zero] using hz
    have hw (a : G) (ha : D a || E a) : v a = 0 := by
      have hz := h (if D a || E a then var a else zero)
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,e.full a,rfl⟩))
      simpa [ha,eval] using hz
    exact ⟨⟨hadd,fun a h => hw a (by simp [h])⟩,⟨hadd,fun a h => hw a (by simp [h])⟩⟩
  · rintro ⟨⟨h,hD⟩,_,hE⟩ r hr
    rcases List.mem_append.mp hr with h'|h'
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h'
      simp [eval,h]
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h'
      split
      next ha =>
        have ho : D a ∨ E a := by simpa using ha
        rcases ho with hx|hx
        · exact hD _ hx
        · exact hE _ hx
      · rfl
end Row
end PersistentTrace.Encoding.Recognition
