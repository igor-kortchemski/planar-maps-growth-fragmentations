/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Peeling

/-!
# Balls, peeling by layers, cutoff, and the genealogy of the cycles

Heights are distances in `T` to the boundary of `T`. In this file a cycle is either a list of darts
(a cycle that appears in an exploration) or, for the balls, the set of its darts.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations

open WithHoles

/-! ## Balls -/

namespace RootedMap

variable (T : RootedMap)

/-- The faces of the ball `B_r(T)`: those with a vertex at height less than `r`, and the external
face. For `r = 0` this is the external face alone. -/
def ballFaces (r : ℕ) : Set T.Face :=
  insert T.externalFace {F | ∃ d, leftFace d = F ∧ T.height (origin d) < r}

/-- The darts of the cycles of `B_r(T)`, with the hole on their left: `d` has a face of the ball on
its right and, on its left, either a face outside the ball, or a face of the ball if both ends of
`d` are at height `r`. In the second case the edge is split into two edges that enclose a `2`-gon,
with darts `d` and `T.edge d`. -/
def ballDarts (r : ℕ) : Set T.Dart :=
  {d | leftFace (T.edge d) ∈ T.ballFaces r ∧
    (leftFace d ∉ T.ballFaces r ∨ T.height (origin d) = r ∧ T.height (target d) = r)}

/-- The dart that follows `d` on its cycle of `B_r(T)`: the other dart of the edge if the edge is
split; otherwise the first dart of a cycle met when turning clockwise around the end of `d`, from
`T.edge d`, through faces outside the ball. (The value is `d` if there is none.) -/
noncomputable def ballNext (r : ℕ) (d : T.Dart) : T.Dart :=
  if T.edge d ∈ T.ballDarts r then T.edge d
  else if h : ∃ k : ℕ, (T.vertex ^ k) (T.face d) ∈ T.ballDarts r
    then (T.vertex ^ Nat.find h) (T.face d) else d

/-- The cycles of `B_r(T)`, also called the cycles at height `r`, as sets of darts. The perimeter of
a cycle `c` is `c.ncard`. -/
def ballCycles (r : ℕ) : Set (Set T.Dart) :=
  {c | ∃ d ∈ T.ballDarts r, c = {e | ∃ k : ℕ, (T.ballNext r)^[k] d = e}}

/-- The distance between two cycles; `∞` if one of them is empty. -/
noncomputable def cycleDist (c c' : List T.Dart) : ℕ∞ :=
  ⨅ (d ∈ c) (e ∈ c'), T.graph.edist (origin d) (origin e)

/-- The Hausdorff distance between two sets of vertices, for the graph distance. -/
noncomputable def hausdorffDist (A B : Set T.Vertex) : ℕ∞ :=
  max (⨆ x ∈ A, ⨅ y ∈ B, T.graph.edist x y) (⨆ y ∈ B, ⨅ x ∈ A, T.graph.edist x y)

/-- The lost cycles at height `r` for the triangulation with holes `𝐡 ⊂ T`: the cycles at height `r`
that are equal to a cycle `c` of `𝐡` or descend from it, which means that their edges are on `c` or
inside `c`. -/
def lostCycles (h : WithHoles T) (r : ℕ) : Set (Set T.Dart) :=
  {c' ∈ T.ballCycles r | ∃ c ∈ h.holes, ∀ d ∈ c', d ∈ c ∨ T.edge d ∈ c ∨ leftFace d ∈ T.inside c}

end RootedMap

/-! ## Peeling by layers -/

namespace PeelingAlgorithm

variable (A : PeelingAlgorithm)

/-- `A` is a peeling by layers frozen below level `c`. Call a cycle active if its perimeter is at
least `c`, and let `r` be the smallest height of a vertex of an active cycle. At each step, `A`
peels an edge of an active cycle whose vertices have heights `(r + 1, r)` in clockwise order. If
there is none, it peels an edge of an active cycle with heights `(r, r)`. It stops when no cycle is
active. The choice among the possible edges is left free.

A dart of a cycle has the hole on its left, so it is read counterclockwise and the heights of its
origin and of its end are `r` and `r + 1` in the first case. -/
def IsLayersFrozenBelow (c : ℝ) : Prop :=
  ∀ (T : Triangulation) (n : ℕ),
    let active := (A.explore T n).holes.filter fun h => c ≤ h.length
    match A.next T (A.explore T n) with
    | none => active = []
    | some d => d ∈ active.flatten ∧
        (∀ e ∈ active.flatten, T.height (T.origin d) ≤ T.height (T.origin e)) ∧
        (T.height (T.target d) = T.height (T.origin d) + 1 ∨
          T.height (T.target d) = T.height (T.origin d) ∧
            ∀ e ∈ active.flatten, T.height (T.origin e) = T.height (T.origin d) →
              T.height (T.target e) ≠ T.height (T.origin d) + 1)

/-- `A` is a peeling by layers: no cycle is frozen. -/
def IsLayers : Prop := A.IsLayersFrozenBelow 0

/-- `θ_r`: the first time when all the vertices of all the cycles have height at least `r`. -/
noncomputable def theta (r : ℕ) (T : Triangulation) : WithTop ℕ :=
  firstTime fun n => ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)

/-- The triangulation with holes obtained when the exploration stops. For a peeling by layers frozen
below level `c` and a finite `T`, this is `𝖢𝗎𝗍(T, c)`. -/
noncomputable def final (T : Triangulation) : WithHoles T.toRootedMap :=
  A.exploreAt T (A.stopTime T)

/-! ## The genealogy of the cycles

A cycle that appears in the exploration is recorded as a pair `(n, c)`, with `c` a cycle of `ℋ_n`.
-/

/-- The children of the cycle `(n, c)`, the largest first: the cycles created when an edge of `c` is
peeled, at the first time after `n` when this happens. There are two after an event `𝖦`, one after
an event `𝖢` and none after an event `𝖵`. If two children have the same perimeter, the first one is
the first in `peelHole`. If no edge of `c` is ever peeled, the only child is `(n, c)` itself. -/
noncomputable def children (T : Triangulation) (x : ℕ × List T.Dart) : List (ℕ × List T.Dart) :=
  if h : ∃ m, x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d then
    ((peelHole (Nat.find_spec h).2.choose (after (Nat.find_spec h).2.choose x.2)).mergeSort
      fun c c' => c'.length ≤ c.length).map fun c => (Nat.find h + 1, c)
  else [x]

/-- The left-twig which starts from the cycle `x`: its `k`-th cycle, for `k = 0, 1, …`, is the
largest child of the previous one. The value is `none` after the last cycle. -/
noncomputable def twigFrom (T : Triangulation) (x : ℕ × List T.Dart) : ℕ → Option (ℕ × List T.Dart)
  | 0 => some x
  | k + 1 => (twigFrom T x k).bind fun y => (A.children T y)[0]?

/-- The daughter born at step `k` of the left-twig which starts from `x`: the second child of its
`k`-th cycle; `none` if there is only one child or none. -/
noncomputable def daughterAt (T : Triangulation) (x : ℕ × List T.Dart) (k : ℕ) :
    Option (ℕ × List T.Dart) :=
  (A.twigFrom T x k).bind fun y => (A.children T y)[1]?

/-- The daughters of the left-twig which starts from `x`, in decreasing order of their perimeters at
birth and, for equal perimeters, in increasing order of their births. A daughter of perimeter `1` is
counted. The list is empty if the left-twig is infinite, which happens only if `T` is infinite or if
the exploration stops before the end. -/
noncomputable def daughters (T : Triangulation) (x : ℕ × List T.Dart) : List (ℕ × List T.Dart) :=
  ((List.range ((firstTime fun k => A.twigFrom T x k = none).untopD 0)).filterMap
    (A.daughterAt T x)).mergeSort fun y y' => y'.2.length ≤ y.2.length

/-- The first cycle of the left-twig labelled by the node `u` of the Ulam tree; `none` if there is
no such left-twig. The word `(u₁, …, uₙ)` is the list `[uₙ, …, u₁]`, so `j :: u` is the daughter of
`u` of rank `j`, with `j = 0, 1, …`. -/
noncomputable def twigStart (T : Triangulation) : List ℕ → Option (ℕ × List T.Dart)
  | [] => some (0, T.boundary)
  | j :: u => (twigStart T u).bind fun x => (A.daughters T x)[j]?

/-- The `k`-th cycle, `k = 0, 1, …`, of the left-twig `u`; the empty list, of length `0`, after the
last cycle or if there is no left-twig `u`. For `u = []` these are the locally largest cycles
`𝒞*(0), 𝒞*(1), …`, with `[]` for the cemetery point `†`. -/
noncomputable def cycle (T : Triangulation) (u : List ℕ) (k : ℕ) : List T.Dart :=
  (((A.twigStart T u).bind fun x => A.twigFrom T x k).map Prod.snd).getD []

/-- The perimeter at birth of the daughter born at step `k` of the left-twig `u`; `0` if there is
none. -/
noncomputable def daughterSize (T : Triangulation) (u : List ℕ) (k : ℕ) : ℕ :=
  (((A.twigStart T u).bind fun x => A.daughterAt T x k).map fun y => y.2.length).getD 0

/-- The perimeter of the first cycle of the left-twig `u` with the property `P`; `0` if there is
none. -/
noncomputable def firstLength (T : Triangulation) (u : List ℕ) (P : List T.Dart → Prop) : ℕ :=
  if h : ∃ k, P (A.cycle T u k) then (A.cycle T u (Nat.find h)).length else 0

/-! ## The processes attached to the left-twigs -/

/-- `L̃_u(t)`: the size of the left-twig `u` at age `t`, when the exploration of its `k`-th cycle
takes the time `e k`. It is the perimeter of the cycle `k` such that
`e 0 + ⋯ + e (k - 1) ≤ t < e 0 + ⋯ + e k`. (If there is no such `k`, the value is the initial
perimeter; this has probability `0` for independent exponential variables.) -/
noncomputable def sizeAtAge (T : Triangulation) (u : List ℕ) (e : ℕ → ℝ) (t : ℝ) : ℕ :=
  (A.cycle T u (sInf {k | t < ∑ i ∈ Finset.range (k + 1), e i})).length

/-- `ℒ_u(r)`: the perimeter of the first cycle of the left-twig `u` whose vertices are all at
distance at least `r` from the first cycle of `u`; `0` if there is none. For `u = []` this is
`L(r)`, the perimeter at height `r` of the locally largest cycle. -/
noncomputable def relativeSize (T : Triangulation) (u : List ℕ) (r : ℕ) : ℕ :=
  A.firstLength T u fun c => r ≤ T.cycleDist c (A.cycle T u 0)

/-- `h_u`: the distance between the first cycle of the left-twig `u` and that of its mother; `∞` if
there is no left-twig `u`, and `h_∅ = 0`. -/
noncomputable def birthHeight (T : Triangulation) : List ℕ → ℕ∞
  | [] => 0
  | j :: u => T.cycleDist (A.cycle T (j :: u) 0) (A.cycle T u 0)

/-- `L_u(r)`: the perimeter of the cycle of `B_r(T)` which belongs to the left-twig `u`; `0` if
there is none. -/
noncomputable def sizeAtHeight (T : Triangulation) (u : List ℕ) (r : ℕ) : ℕ :=
  A.firstLength T u fun c => {d | d ∈ c} ∈ T.ballCycles r

/-- `H_n`: the minimal height of a vertex of the locally largest cycle `𝒞*(n)`; `∞` if
`𝒞*(n) = †`. -/
noncomputable def minHeight (T : Triangulation) (n : ℕ) : ℕ∞ :=
  ⨅ d ∈ A.cycle T [] n, (T.height (T.origin d) : ℕ∞)

end PeelingAlgorithm

/-! ## The chain of the locally largest cycle -/

/-- The transition probabilities of the marked chain of the locally largest cycle. From the
perimeter `p`, the new perimeter and the perimeter of the daughter, `0` if there is none, are
* `(p + 1, 0)` with probability `b_{-1}^{(p)}`;
* `(0, 0)` with probability `b_∅^{(2)}`, if `p = 2`;
* `(max (k + 1) (p - k), min (k + 1) (p - k))` with probability `b_k^{(p)}`, for `0 ≤ k < p`.

The state `0` is absorbing. -/
noncomputable def markedKernel (p : ℕ) (x : ℕ × ℕ) : ℝ :=
  if p = 0 then if x = (0, 0) then 1 else 0
  else (if x = (p + 1, 0) then bNew p else 0) + (if p = 2 ∧ x = (0, 0) then bClose else 0) +
    ∑ k ∈ Finset.range p, if x = (max (k + 1) (p - k), min (k + 1) (p - k)) then bSplit p k else 0

/-- The transition probability `𝐛(p, q)` of the chain of the perimeters of the locally largest
cycles. For `p ≥ 1` it is `b_{-1}^{(p)}` if `q = p + 1`, `2 b_k^{(p)}` if `q = p - k` with
`0 ≤ k < (p - 1) / 2`, and `b_m^{(p)}` if `p = 2m + 1` and `q = m + 1`; moreover
`𝐛(2, 0) = b_∅^{(2)}` and `𝐛(0, 0) = 1`. -/
noncomputable def kernel (p q : ℕ) : ℝ := ∑ d ∈ Finset.range (p + 2), markedKernel p (q, d)

/-- `Π^{(p)}`, the law of `ln (L̃^{(p)}(1) / p)`, where `L̃^{(p)}` is the chain with transition
probabilities `𝐛` started from `p`. The mass `𝐛(2, 0)` at `-∞` is omitted. -/
noncomputable def logStepLaw (p : ℕ) : Measure ℝ :=
  ∑ q ∈ Finset.Icc 1 (p + 1), ENNReal.ofReal (kernel p q) • Measure.dirac (Real.log (q / p))

end PlanarMapsGrowthFragmentations
