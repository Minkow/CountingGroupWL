module
public import Proof.FourierVerifyInput

@[expose] public section

/-!
Enumeration of precisely the two permitted instance-specific axiom sets.
The verifier is parameterized by the given table operations or graph
adjacency decisions. Repeated coordinates in a triple are allowed.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape
open Fourier

variable {A B : Type} [DecidableEq A] [DecidableEq B] (o : Order (A × B))

section
variable [Group A] [Group B]

def triplesBad : List (Finset (A × B)) :=
  ((o.vars ×ˢ (o.vars ×ˢ o.vars)).filter (fun z =>
    decide (¬ (z.1.1 * z.2.1.1 = z.2.2.1 ↔ z.1.2 * z.2.1.2 = z.2.2.2)))).map
    (fun z => {z.1,z.2.1,z.2.2})

theorem triplesBad_iff (s : Finset (A × B)) : s ∈ triplesBad o ↔ TableBad s := by
  simp only [triplesBad, List.mem_map, List.mem_filter, Prod.exists, List.mem_product,
    o.complete, and_self, true_and, decide_eq_true_eq, TableBad]
  constructor
  · rintro ⟨a,b,c,d,e,f,h,rfl⟩
    exact ⟨a,b,c,d,e,f,by ext; simp,h⟩
  · rintro ⟨a,b,c,d,e,f,rfl,h⟩
    exact ⟨a,b,c,d,e,f,h,by ext; simp⟩

def tableBook (w : ℕ) := inputs o w (triplesBad o)

theorem tableBook_size (w : ℕ) : (tableBook o w).length ≤
    1 + 2*o.vars.length + o.vars.length^2 + o.vars.length^3 := by
  refine (inputs_size _ _ _).trans (Nat.add_le_add_left ?_ _)
  rw [triplesBad, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_product, List.length_product]; ring_nf; exact le_rfl)

variable [Fintype A] [Fintype B] (F : Type) [Field F] {w : ℕ}
theorem tableBook_exact (hw : 1 ≤ w) (hw' : 2 ≤ w) :
    Inputs (permutation F o w hw TableBad) (tableBook o w) :=
  inputs_exact _ _ _ hw' (triplesBad_iff _)
end

section
variable (G : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel H.Adj]

def pairsBad : List (Finset (A × B)) :=
  ((o.vars ×ˢ o.vars).filter (fun z =>
    decide (¬ (G.Adj z.1.1 z.2.1 ↔ H.Adj z.1.2 z.2.2)))).map (fun z => {z.1,z.2})

theorem pairsBad_iff (s : Finset (A × B)) : s ∈ pairsBad o G H ↔ GraphBad G H s := by
  simp only [pairsBad, List.mem_map, List.mem_filter, Prod.exists, List.mem_product,
    o.complete, and_self, true_and, decide_eq_true_eq, GraphBad]
  constructor
  · rintro ⟨a,b,c,d,h,rfl⟩
    exact ⟨a,b,c,d,by ext; simp,h⟩
  · rintro ⟨a,b,c,d,rfl,h⟩
    exact ⟨a,b,c,d,h,by ext; simp⟩

def graphBook (w : ℕ) := inputs o w (pairsBad o G H)

theorem graphBook_size (w : ℕ) : (graphBook o G H w).length ≤
    1 + 2*o.vars.length + o.vars.length^2 + o.vars.length^2 := by
  refine (inputs_size _ _ _).trans (Nat.add_le_add_left ?_ _)
  rw [pairsBad, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_product, sq])

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (F : Type) [Field F] {w : ℕ}
theorem graphBook_exact (hw : 1 ≤ w) (hw' : 2 ≤ w) :
    Inputs (permutation F o w hw (GraphBad G H)) (graphBook o G H w) :=
  inputs_exact _ _ _ hw' (pairsBad_iff _ _ _)
end

section
variable {X F : Type} [Field F] [Fintype X] [DecidableEq F] {L : ℕ}
    {C : System X F} {l : List (Fn X F)}

/-- No cost assumption on a general system's axiom predicate is needed
to serialize a script. For the actual instances the preceding explicit
books guarantee polynomial-size input lists as well. -/
theorem script_bits (h : C.Script l) (hl : l.length ≤ L) :
    ∃ (book : List (Word X C.width)) (c : Files X C.width L)
      (bits : Bits (proofBits C.order.vars.length C.width L)),
      Inputs C book ∧ verify C book c.val = true ∧ lines C c.val = l ∧
      ∀ d : Files X C.width L,
        (serialize C.order C.width L d = bits ↔ d = c) := by
  classical
  let S := Finset.univ.filter fun u : Word X C.width => C.ax (value F C.order u)
  have hb : Inputs C S.toList := by
    intro c
    simp only [Finset.mem_toList, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hc => ⟨_, hc, rfl⟩, fun ⟨u,hu,e⟩ => e ▸ hu⟩
  obtain ⟨b, c, ⟨he,hv,hc⟩, _⟩ := (serialized_script hb hl).mp h
  exact ⟨_, c, b, hb, hv, hc, fun d => by rw [← he]; exact (serialize _ _ _).injective.eq_iff⟩
end

end PersistentTrace.RO.Tape
