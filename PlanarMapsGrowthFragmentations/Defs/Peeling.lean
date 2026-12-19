/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Process.Stopping
public import PlanarMapsGrowthFragmentations.Defs.Maps

/-!
# Triangulations with holes and branching peeling explorations

The exploration takes place inside a fixed triangulation `T`. A triangulation with holes `𝐡 ⊂ T` is
given by its faces, which are faces of `T`, and by its cycles. A cycle is the list of its darts,
which are darts of `T` with the hole on their left; its first dart is the distinguished one. An edge
`e` of `T` split into two edges that enclose a hole of perimeter `2` is the cycle `[d, T.edge d]`,
with `d` and `T.edge d` the two orientations of `e`.

Two triangulations with holes, inside two triangulations, are the same if there is an isomorphism
between them, which ignores the inside of the holes: see `WithHoles.Same`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations

/-! ## Triangulations with holes -/

/-- A triangulation with holes inside `T`. Those used below are obtained by peeling. -/
structure WithHoles (T : RootedMap) where
  /-- The cycles, each with its darts in order, the hole being on their left. -/
  holes : List (List T.Dart)
  /-- The faces, the external face included. -/
  faces : Set T.Face

namespace WithHoles

variable {T T' : RootedMap}

/-- The darts of `T` with a face of `𝐡` on their left. -/
def sides (h : WithHoles T) : Set T.Dart := {d | T.leftFace d ∈ h.faces}

/-- The vertices of `𝐡`. -/
def vertices (h : WithHoles T) : Set T.Vertex := T.origin '' h.sides

/-- `|𝐡|`, the number of inner vertices of `𝐡`: those that are not on the boundary of `T`. They may
belong to cycles. -/
noncomputable def innerVertices (h : WithHoles T) : ℕ := (h.vertices \ T.boundaryVertices).ncard

/-- The boundary of `T`, with a single hole. -/
noncomputable def start (T : RootedMap) : WithHoles T := ⟨[T.boundary], {T.externalFace}⟩

/-- The cycles that replace the cycle `d :: c` when `d` is peeled.
* Event `𝖵`: the hole is filled with the trivial triangulation, that is `c = [T.edge d]`. The hole
  is closed and no cycle replaces it.
* Otherwise the face on the left of `d` is a triangle, with darts `d`, `a`, `b` in this order, and
  its third vertex is the origin of `b`.
  - Event `𝖦`: the third vertex is on the cycle. Then `c = c₁ ++ c₂`, where `c₁` goes from the end
    of `d` to the third vertex and `c₂` from there to the origin of `d`; either may be empty. The
    new cycles are `T.edge a :: c₁` and `T.edge b :: c₂`.
  - Event `𝖢`: it is not. The new cycle is `T.edge b :: T.edge a :: c`. -/
noncomputable def peelHole (d : T.Dart) (c : List T.Dart) : List (List T.Dart) :=
  let a := T.face d
  let b := T.face a
  if c = [T.edge d] then []
  else if ∃ e ∈ d :: c, T.origin e = T.origin b then
    [T.edge a :: c.takeWhile (T.origin · ≠ T.origin b),
      T.edge b :: c.dropWhile (T.origin · ≠ T.origin b)]
  else [T.edge b :: T.edge a :: c]

/-- The list `c` up to rotation, started from its element `d`, without `d`. -/
noncomputable def after (d : T.Dart) (c : List T.Dart) : List T.Dart :=
  (c.rotate (c.idxOf d)).tail

/-- The triangulation with holes obtained by peeling the dart `d`, which belongs to one of the
cycles. (In the event `𝖵`, the face on the left of `d` is already in `𝐡`.) -/
noncomputable def peel (h : WithHoles T) (d : T.Dart) : WithHoles T where
  holes := h.holes.flatMap fun c => if d ∈ c then peelHole d (after d c) else [c]
  faces := insert (T.leftFace d) h.faces

/-- The triangulations with holes obtained from the boundary of `T` by peeling. -/
inductive Reachable : WithHoles T → Prop
  | start : Reachable (start T)
  | peel (h : WithHoles T) (d : T.Dart) :
      Reachable h → (∃ c ∈ h.holes, d ∈ c) → Reachable (h.peel d)

/-- The map induced by `f : T.Dart → T'.Dart` on the darts of the cycles: a dart of a cycle has a
face of `𝐡` on its right, so `f` is applied to the opposite dart. -/
def across (f : T.Dart → T'.Dart) (d : T.Dart) : T'.Dart := T'.edge (f (T.edge d))

/-- `f` is an isomorphism between the triangulations with holes `𝐡 ⊂ T` and `𝐡' ⊂ T'`. It is a
bijection between the sides of their faces which preserves the root, the faces, the pairs of sides
glued together (two sides of an edge of a cycle are not), and the cycles, with their enumeration and
their distinguished darts. -/
structure IsIso (f : T.Dart → T'.Dart) (h : WithHoles T) (h' : WithHoles T') : Prop where
  bijOn : BijOn f h.sides h'.sides
  root : f (T.edge T.root) = T'.edge T'.root
  face : ∀ d ∈ h.sides, f (T.face d) = T'.face (f d)
  edge : ∀ d ∈ h.sides, (∀ c ∈ h.holes, T.edge d ∉ c) → f (T.edge d) = T'.edge (f d)
  holes : h'.holes = h.holes.map (List.map (across f))

/-- `𝐡 = 𝐡'` as triangulations with holes. -/
def Same (h : WithHoles T) (h' : WithHoles T') : Prop := ∃ f, IsIso f h h'

end WithHoles

open WithHoles

/-! ## Peeling algorithms -/

/-- A (deterministic) peeling algorithm: it chooses an edge of a cycle of each triangulation with
holes `𝐡`, or `none`, the cemetery point `†`, to stop. The edge is given by its dart with the hole
on its left. The choice depends on `𝐡` only, and not on the triangulation `T` in which `𝐡` is
explored. This is asked for the `𝐡` that arise from peeling. -/
structure PeelingAlgorithm where
  /-- The edge to peel. -/
  next : (T : Triangulation) → WithHoles T.toRootedMap → Option T.Dart
  mem_hole : ∀ T h d, next T h = some d → ∃ c ∈ h.holes, d ∈ c
  next_eq : ∀ (T T' : Triangulation) (h : WithHoles T.toRootedMap) (h' : WithHoles T'.toRootedMap)
    (f : T.Dart → T'.Dart), h.Reachable → h'.Reachable → IsIso f h h' →
      next T' h' = (next T h).map (across f)

/-- The first `n` with the property `P`; `⊤`, that is `∞`, if there is none. -/
noncomputable def firstTime (P : ℕ → Prop) : WithTop ℕ :=
  if h : ∃ n, P n then (Nat.find h : ℕ) else ⊤

namespace PeelingAlgorithm

variable (A : PeelingAlgorithm)

/-- The branching peeling exploration `ℋ_0(T) ⊂ ℋ_1(T) ⊂ ⋯ ⊂ T`. -/
noncomputable def explore (T : Triangulation) : ℕ → WithHoles T.toRootedMap
  | 0 => start T.toRootedMap
  | n + 1 =>
    match A.next T (explore T n) with
    | some d => (explore T n).peel d
    | none => explore T n

/-- `ℋ_t(T)` for a time `t` which may be infinite, with the value `ℋ_0(T)` at `t = ∞`. -/
noncomputable def exploreAt (T : Triangulation) (t : WithTop ℕ) : WithHoles T.toRootedMap :=
  A.explore T (t.untopD 0)

/-- The time when the exploration stops; `∞` if it does not. -/
noncomputable def stopTime (T : Triangulation) : WithTop ℕ :=
  firstTime fun n => A.next T (A.explore T n) = none

/-- The filtration `(ℱ_n)` of the exploration, `ℱ_n` being generated by `ℋ_0, …, ℋ_n`: an event `S`
belongs to `ℱ_n` if it is measurable and if `ℋ_0(T), …, ℋ_n(T)` determine whether `T ∈ S`. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace Triangulation) where
  seq n :=
    { MeasurableSet' := fun S => MeasurableSet S ∧ ∀ T T' : Triangulation,
        (∀ i ≤ n, (A.explore T i).Same (A.explore T' i)) → (T ∈ S ↔ T' ∈ S)
      measurableSet_empty := ⟨.empty, fun _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun _ h => ⟨h.1.compl, fun T T' e => not_congr (h.2 T T' e)⟩
      measurableSet_iUnion := fun _ h => ⟨.iUnion fun i => (h i).1, fun T T' e => by
        simp only [mem_iUnion]
        exact exists_congr fun i => (h i).2 T T' e⟩ }
  mono' := fun _ _ hmn _ h => ⟨h.1, fun T T' e => h.2 T T' fun i hi => e i (hi.trans hmn)⟩
  le' := fun _ _ h => h.1

end PeelingAlgorithm

/-- The filtration `(ℱ_{τ_n})_n` for nondecreasing stopping times `τ_0 ≤ τ_1 ≤ ⋯`. -/
def stoppedFiltration {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℕ m}
    {τ : ℕ → Ω → WithTop ℕ} (hτ : ∀ n, IsStoppingTime F (τ n)) (hmono : Monotone τ) :
    Filtration ℕ m where
  seq n := (hτ n).measurableSpace
  mono' := fun i j hij => (hτ i).measurableSpace_mono (hτ j) (hmono hij)
  le' := fun n => (hτ n).measurableSpace_le

/-! ## The inside of a cycle -/

namespace RootedMap

variable (T : RootedMap)

/-- The faces of `T` inside the hole bounded by the cycle `c`: those reached from the faces on the
left of `c` without crossing an edge of `c`. There is none if the hole is filled with the trivial
triangulation, `c = [d, T.edge d]`. -/
def inside (c : List T.Dart) : Set T.Face :=
  {F | ∃ d ∈ c, T.edge d ∉ c ∧ Relation.ReflTransGen
    (fun F G => ∃ e, leftFace e = F ∧ leftFace (T.edge e) = G ∧ e ∉ c ∧ T.edge e ∉ c)
    (leftFace d) F}

/-- The number of inner vertices of the triangulation that fills the hole bounded by `c`: the
vertices of the faces inside `c` that are not on `c`. The value is `0` if it is infinite. -/
noncomputable def volumeInside (c : List T.Dart) : ℕ :=
  ({x | ∃ d, T.leftFace d ∈ T.inside c ∧ origin d = x} \ {x | ∃ d ∈ c, origin d = x}).ncard

/-- The triangulation `t` fills the hole of `T` bounded by the cycle `c`, the root of `t` being the
first dart of `c`: there is a map `g` from the darts of `t` to those of `T` which sends the boundary
of `t` to `c`, is a bijection from the sides of the inner faces of `t` to those of the faces inside
`c`, and preserves the faces and the inner edges. -/
def IsFilling (c : List T.Dart) (t : Triangulation) : Prop :=
  let inner : Set t.Dart := {d | leftFace d ≠ t.externalFace}
  ∃ g : t.Dart → T.Dart, t.boundary.map g = c ∧ BijOn g inner {d | T.leftFace d ∈ T.inside c} ∧
    ∀ d ∈ inner, g (t.face d) = T.face (g d) ∧ (t.edge d ∈ inner → g (t.edge d) = T.edge (g d))

end RootedMap

/-! ## Weights, transitions and martingales -/

/-- `f(p) = C(p) / Z(p)`. -/
noncomputable def cycleWeight (p : ℕ) : ℝ := C p / Z p

/-- `g(1) = 1 + 2 / √3` and `g(p) = (2p - 3) (2p - 1) / 3` for `p ≥ 2`. -/
noncomputable def volumeWeight (p : ℕ) : ℝ :=
  if p = 1 then 1 + 2 / √3 else (2 * p - 3) * (2 * p - 1) / 3

namespace PeelingAlgorithm

variable (A : PeelingAlgorithm)

/-- The cycle martingale `M_n = ∑_i f(ℓ_i(n))`, with `ℓ_i(n)` the perimeters of the cycles of
`ℋ_n`. -/
noncomputable def M (n : ℕ) (T : Triangulation) : ℝ :=
  ((A.explore T n).holes.map fun c => cycleWeight c.length).sum

/-- The volume martingale `V_n = |ℋ_n| + ∑_i g(ℓ_i(n))`. -/
noncomputable def V (n : ℕ) (T : Triangulation) : ℝ :=
  (A.explore T n).innerVertices +
    ((A.explore T n).holes.map fun c => volumeWeight c.length).sum

end PeelingAlgorithm

/-- `b_{-1}^{(m)} = (12 √3)^{-1} Z(m + 1) / Z(m)`, the probability of the event `𝖢` when an edge of
a cycle of perimeter `m` is peeled. -/
noncomputable def bNew (m : ℕ) : ℝ := criticalWeight * Z (m + 1) / Z m

/-- `b_k^{(m)} = Z(k + 1) Z(m - k) / Z(m)`, the probability of the event `𝖦_k`, for `k < m`. The new
cycles have perimeters `k + 1` and `m - k`. -/
noncomputable def bSplit (m k : ℕ) : ℝ := Z (k + 1) * Z (m - k) / Z m

/-- `b_∅^{(2)} = 1 / Z(2)`, the probability of the event `𝖵` for a cycle of perimeter `2`. -/
noncomputable def bClose : ℝ := 1 / Z 2

end PlanarMapsGrowthFragmentations
