module
public import Proof.GroupRaw

@[expose] public section

/-!
# The two rank checks without hidden coordinate choices

The rows before substitution use only the multiplication table and
the computed membership bits. The two final systems have the same
m² variables. Their difference consists precisely of the block
imposing g(T) ⊆ Q.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Module
variable {G I K : Type} [Group G] [Field K] [DecidableEq G] [DecidableEq K]

structure Phase (G K : Type) where
  rows : List (Row (G × G) K)
  prep : ℕ

namespace Phase
def pack (ps : List (Phase G K)) : Phase G K :=
  ⟨ps.flatMap Phase.rows, (ps.map Phase.prep).sum⟩

omit [Group G] [DecidableEq G] [DecidableEq K] in
theorem pack_iff (ps : List (Phase G K)) (x : G × G → K) :
    x ∈ Row.sol (pack ps).rows ↔ ∀ p ∈ ps, x ∈ Row.sol p.rows := by
  simp only [pack,Row.mem_sol,List.mem_flatMap]
  constructor
  · exact fun h p hp r hr => h _ ⟨p,hp,hr⟩
  · rintro h _ ⟨p,hp,hr⟩
    exact h _ hp _ hr
end Phase

structure Comparison where
  first : ℕ
  second : ℕ
  work : ℕ
  deriving Repr

namespace RawTest
variable (e : Listing G) (d : Listing I)

def part (source target : List (Row G K)) : Phase G K :=
  let P := Elim.run e source
  let out := (e.seq ×ˢ target).map fun z => Row.plug (Row.output e (P.col z.1)) z.2
  let work := P.work + 10 * (source.length + target.length) +
    out.length * ((3 * e.seq.length + 1) * 5 + 1)
  ⟨out,work⟩

def number (D : I → G → Bool) (f i : I) : List (Row G K) :=
  Row.raw e (D f) (D i)

variable (D : I → G → Bool) (L : G → Bool) (f q t : I)

def keep (i : I) : Phase G K := part e (number e D f i) (number e D f i)

def keepLabel : Phase G K :=
  part e (Row.raw e (D f) L) (Row.raw e (D f) L)

def kill : Phase G K :=
  part e (number e D f q) (Row.wipe e)

def extra : Phase G K :=
  part e (number e D f t) (number e D f q)

def main : Phase G K :=
  Phase.pack (keepLabel e D L f :: kill e D f q :: d.seq.map (keep e D f))

def compare (K : Type) [Field K] [DecidableEq K] : Comparison :=
  let base := main (K := K) e d D L f q
  let add := extra (K := K) e D f q t
  let both := base.rows ++ add.rows
  let pairs := e.prod e
  let r := Elim.run pairs base.rows
  let s := Elim.run pairs both
  ⟨r.rank, s.rank, base.prep + add.prep + r.work + s.work + both.length + pairs.seq.length + 1⟩

noncomputable abbrev space (K : Type) [Field K] (D : G → Bool) :=
  coeff K (fun x => D x)

variable [Fintype G]

omit [Group G] in
theorem part_iff (source target : List (Row G K)) (x : G × G → K) :
    x ∈ Row.sol (part e source target).rows ↔
      ∀ v ∈ Row.sol source, Row.matrix x v ∈ Row.sol target :=
  Row.force_iff e source target x

theorem main_iff (x : G × G → K) :
    x ∈ Row.sol (main e d D L f q).rows ↔
      conditions (fun i => space K (D i)) (space K L) f q (Row.matrix x) := by
  simp only [main,Phase.pack_iff,List.forall_mem_cons,List.forall_mem_map,
    keepLabel,kill,keep,part_iff,number,Row.raw_sol,Row.sol_wipe,Submodule.mem_bot]
  constructor
  · rintro ⟨hL,hq,hD⟩
    exact ⟨fun i => hD i (d.full i), hL,hq⟩
  · rintro ⟨hD,hL,hq⟩
    exact ⟨hL,hq,fun i _ => hD i⟩

theorem extra_iff (x : G × G → K) :
    x ∈ Row.sol (extra e D f q t).rows ↔
      ∀ v ∈ space K (D f) ⊓ space K (D t),
        Row.matrix x v ∈ space K (D f) ⊓ space K (D q) := by
  rw [extra,part_iff,number,number,Row.raw_sol,Row.raw_sol]

theorem compare_iff (K : Type) [Field K] [DecidableEq K] :
    (compare e d D L f q t K).first < (compare e d D L f q t K).second ↔
      gap (fun i => restricted K (fun x => D f x) (fun x => D i x))
        (restricted K (fun x => D f x) (fun x => L x)) q t := by
  have hg := ambient_gap (fun i => space K (D i)) (space K L) f q t
  change _ ↔ gap (fun i => (space K (D i)).comap (space K (D f)).subtype)
    ((space K L).comap (space K (D f)).subtype) q t
  simp only [compare,Elim.rank_compare,main_iff,extra_iff,hg]
  constructor
  · rintro ⟨x,hx,hn⟩
    push Not at hn
    exact ⟨Row.matrix x,hx,hn⟩
  · rintro ⟨g,hg,v,hv,hn⟩
    obtain ⟨x,rfl⟩ := Row.matrix_surjective g
    exact ⟨x,hg,fun h => hn (h _ hv)⟩
end RawTest
end PersistentTrace.Encoding.Recognition
