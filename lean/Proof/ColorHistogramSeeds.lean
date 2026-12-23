module
public import Proof.ColorHistogramCore
public import Proof.LatinWL

@[expose] public section

/-!
Shared initial colors. The two atomic colors are truth tables on tuple
positions. The marked color is the set of word equations true of the
tuple. It determines the marked subgroup up to isomorphism, even when
the two ambient groups have different underlying types.
-/
noncomputable section
namespace PersistentTrace.Game.WL
set_option autoImplicit false
open scoped Classical
variable {G H X Y : Type} [Group G] [Group H] {m : ℕ}

/-- Version I records equality and the ternary multiplication relation. -/
def atomicSeed (x : Fin m → G) :
    (Fin m → Fin m → Prop) × (Fin m → Fin m → Fin m → Prop) :=
  (fun i j => x i = x j, fun i j k => x i * x j = x k)

theorem atomic_iff (x : Fin m → G) (y : Fin m → H) :
    Atomic x y ↔ atomicSeed x = atomicSeed y := by
  simp only [Atomic, atomicSeed, Prod.mk.injEq, funext_iff, eq_iff_iff]

/-- Graph WL starts with the equality and adjacency matrices. -/
def graphSeed (A : SimpleGraph X) (x : Fin m → X) :
    (Fin m → Fin m → Prop) × (Fin m → Fin m → Prop) :=
  (fun i j => x i = x j, fun i j => A.Adj (x i) (x j))

theorem graph_iff (A : SimpleGraph X) (B : SimpleGraph Y)
    (x : Fin m → X) (y : Fin m → Y) :
    GraphAtomic A B x y ↔ graphSeed A x = graphSeed B y := by
  simp only [GraphAtomic, graphSeed, Prod.mk.injEq, funext_iff, eq_iff_iff]

/-- Formal group words with m named generators. -/
inductive Word (m : ℕ)
  | var (i : Fin m)
  | one
  | mul (u v : Word m)
  | inv (u : Word m)

def value (x : Fin m → G) : Word m → generated x
  | .var i => gen x i
  | .one => 1
  | .mul u v => value x u * value x v
  | .inv u => (value x u)⁻¹

theorem value_surjective (x : Fin m → G) : Function.Surjective (value x) := by
  rintro ⟨a, ha⟩
  suffices h : ∃ w, (value x w).val = a by
    obtain ⟨w,hw⟩ := h
    exact ⟨w, Subtype.ext hw⟩
  change a ∈ Subgroup.closure (Set.range x) at ha
  induction ha using Subgroup.closure_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨.var i,rfl⟩
  | one => exact ⟨.one,rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨.mul u v,rfl⟩
  | inv a _ ha =>
    obtain ⟨u,rfl⟩ := ha
    exact ⟨.inv u,rfl⟩

theorem value_map {x : Fin m → G} {y : Fin m → H}
    (e : generated x ≃* generated y) (he : ∀ i, e (gen x i) = gen y i)
    (w : Word m) : e (value x w) = value y w := by
  induction w with
  | var i => exact he i
  | one => exact map_one e
  | mul u v hu hv => rw [value, value, map_mul, hu, hv]
  | inv u hu => rw [value, value, map_inv, hu]

/-- One ambient-group-independent alphabet for Version II. Only finitely
many colors occur in the histogram of any particular finite group. -/
def markedSeed (x : Fin m → G) : Set (Word m × Word m) :=
  {p | value x p.1 = value x p.2}

/-- Equal word relations induce a well-defined map on the generated
subgroups. Every word evaluates to corresponding elements under this map. -/
theorem marked_iff (x : Fin m → G) (y : Fin m → H) :
    Marked x y ↔ markedSeed x = markedSeed y := by
  constructor
  · rintro ⟨e,he⟩
    apply Set.ext
    rintro ⟨u,v⟩
    change value x u = value x v ↔ value y u = value y v
    rw [← e.injective.eq_iff, value_map e he u, value_map e he v]
  · intro h
    have law (u v : Word m) : value x u = value x v ↔ value y u = value y v :=
      Set.ext_iff.mp h (u,v)
    choose rep hrep using value_surjective x
    let f : generated x → generated y := fun a => value y (rep a)
    have hv (w : Word m) : f (value x w) = value y w :=
      (law _ _).mp (hrep _)
    have hm (a b : generated x) : f (a*b) = f a * f b := by
      obtain ⟨u,rfl⟩ := value_surjective x a
      obtain ⟨v,rfl⟩ := value_surjective x b
      rw [hv u, hv v]
      exact hv (.mul u v)
    have hi : Function.Injective f := by
      intro a b hab
      exact (hrep a).symm.trans (((law _ _).mpr hab).trans (hrep b))
    have hs : Function.Surjective f := by
      intro b
      obtain ⟨w,rfl⟩ := value_surjective y b
      exact ⟨_, hv w⟩
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hm) ⟨hi,hs⟩, fun i => hv (.var i)⟩

variable [Fintype G] [Fintype H] [Fintype X] [Fintype Y]

theorem marked_round (r : ℕ) (x : Fin m → G) (y : Fin m → H) :
    Round Marked r x y ↔ color markedSeed r x = color markedSeed r y :=
  round_iff marked_iff r x y

theorem atomic_round (r : ℕ) (x : Fin m → G) (y : Fin m → H) :
    Round Atomic r x y ↔ color atomicSeed r x = color atomicSeed r y :=
  round_iff atomic_iff r x y

theorem graph_round (A : SimpleGraph X) (B : SimpleGraph Y) (r : ℕ)
    (x : Fin m → X) (y : Fin m → Y) :
    Round (GraphAtomic A B) r x y ↔ color (graphSeed A) r x = color (graphSeed B) r y :=
  round_iff (graph_iff A B) r x y

def markedHistogram (G : Type) [Group G] [Fintype G] (m r : ℕ) :=
  histogram (markedSeed (G := G) (m := m)) r

def atomicHistogram (G : Type) [Group G] [Fintype G] (m r : ℕ) :=
  histogram (atomicSeed (G := G) (m := m)) r

def graphHistogram (A : SimpleGraph X) (m r : ℕ) :=
  histogram (graphSeed (m := m) A) r

theorem marked_histograms (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (m : ℕ) :
    Indistinguishable (Marked (G := G) (H := H) (m := m)) ↔
      ∀ r, markedHistogram G m r = markedHistogram H m r :=
  indistinguishable_iff marked_iff

theorem atomic_histograms (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (m : ℕ) :
    Indistinguishable (Atomic (G := G) (H := H) (m := m)) ↔
      ∀ r, atomicHistogram G m r = atomicHistogram H m r :=
  indistinguishable_iff atomic_iff

theorem graph_histograms (A : SimpleGraph X) (B : SimpleGraph Y) (m : ℕ) :
    Indistinguishable (GraphAtomic (m := m) A B) ↔
      ∀ r, graphHistogram A m r = graphHistogram B m r :=
  indistinguishable_iff (graph_iff A B)

end PersistentTrace.Game.WL
