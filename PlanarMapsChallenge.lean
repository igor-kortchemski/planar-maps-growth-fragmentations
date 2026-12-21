/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
/-!
# Challenge: main entry
-/
@[expose] public section
set_option autoImplicit false
set_option linter.auxLemma false
namespace PlanarMapsGrowthFragmentations
section Maps
open MeasureTheory Filter Set Topology
open scoped ENNReal
/-- A rooted map, finite or infinite: connected, with finite vertex degrees. Loops … -/
structure RootedMap where
  /-- The darts, or oriented edges. -/
  Dart : Type
  /-- The same edge with the opposite orientation. -/
  edge : Equiv.Perm Dart
  /-- The next dart clockwise around the origin. -/
  vertex : Equiv.Perm Dart
  /-- The root edge, which is oriented. -/
  root : Dart
  edge_edge : ∀ d, edge (edge d) = d
  edge_ne : ∀ d, edge d ≠ d
  connected : ∀ d, ∃ g ∈ Subgroup.closure {edge, vertex}, g root = d
  locallyFinite : ∀ d, {e | vertex.SameCycle d e}.Finite
namespace RootedMap
variable (T : RootedMap)
/-- The next dart along the face on the left. -/
def face : Equiv.Perm T.Dart := T.edge.trans T.vertex
/-- The vertices: the orbits of `vertex`. -/
def Vertex : Type := Quotient (Equiv.Perm.SameCycle.setoid T.vertex)
/-- The edges: the orbits of `edge`. -/
def Edge : Type := Quotient (Equiv.Perm.SameCycle.setoid T.edge)
/-- The faces: the orbits of `face`. -/
def Face : Type := Quotient (Equiv.Perm.SameCycle.setoid T.face)
variable {T} in
/-- The origin of a dart. -/
def origin (d : T.Dart) : T.Vertex := Quotient.mk _ d
variable {T} in
/-- The end of a dart. -/
def target (d : T.Dart) : T.Vertex := origin (T.edge d)
variable {T} in
/-- The face on the left of a dart. The face on its right is `leftFace (T.edge d)`. -/
def leftFace (d : T.Dart) : T.Face := Quotient.mk _ d
/-- The graph of `T`, without its loops and multiplicities, which do not change the … -/
def graph : SimpleGraph T.Vertex :=
  SimpleGraph.fromRel fun x y => ∃ d : T.Dart, origin d = x ∧ target d = y
/-- `T` and `T'` agree up to distance `r` from the root: there is a bijection `f` … -/
def AgreeUpTo (r : ℕ) (T T' : RootedMap) : Prop :=
  let near (T : RootedMap) : Set T.Dart := {d | T.graph.dist (origin T.root) (origin d) ≤ r}
  ∃ f : T.Dart → T'.Dart, BijOn f (near T) (near T') ∧ f T.root = T'.root ∧
    (∀ d ∈ near T, f (T.vertex d) = T'.vertex (f d)) ∧
    ∀ d ∈ near T, ∀ e ∈ near T, T.edge d = e ↔ T'.edge (f d) = f e
/-- A finite map is planar if `V + F = E + 2`. -/
def IsFinitePlanar : Prop :=
  Finite T.Dart ∧ Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2
/-- A map, finite or infinite, is planar if for every `r` it agrees up to distance … -/
def IsPlanar : Prop := ∀ r, ∃ T' : RootedMap, T'.IsFinitePlanar ∧ AgreeUpTo r T T'
/-- The external face: the face on the right of the root edge. -/
def externalFace : T.Face := leftFace (T.edge T.root)
/-- The length of the external face; `0` if it is infinite. -/
noncomputable def perimeter : ℕ := {d : T.Dart | leftFace d = T.externalFace}.ncard
/-- The boundary: the darts of the external face followed from the root, with the … -/
noncomputable def boundary : List T.Dart :=
  List.iterate (fun d => T.vertex.symm (T.edge d)) T.root T.perimeter
/-- The vertices of the boundary. -/
def boundaryVertices : Set T.Vertex := {x | ∃ d, origin d = x ∧ leftFace d = T.externalFace}
/-- The number of inner vertices, those that are not on the boundary; `0` if it is … -/
noncomputable def innerVertices : ℕ := T.boundaryVerticesᶜ.ncard
/-- The height of a vertex: its distance to the boundary. -/
noncomputable def height (x : T.Vertex) : ℕ := ⨅ y : T.boundaryVertices, T.graph.dist x y
end RootedMap
/-- A triangulation, finite or infinite, with a simple boundary: a planar map whose … -/
structure Triangulation extends RootedMap where
  perimeter_pos : 0 < toRootedMap.perimeter
  simple : InjOn toRootedMap.origin {d | toRootedMap.leftFace d = toRootedMap.externalFace}
  triangle : ∀ d, toRootedMap.leftFace d ≠ toRootedMap.externalFace →
    {e | toRootedMap.leftFace e = toRootedMap.leftFace d}.ncard = 3
  planar : toRootedMap.IsPlanar
namespace Triangulation
/-- Two triangulations are isomorphic if there is a bijection between their darts … -/
def Iso (T T' : Triangulation) : Prop := ∃ f : T.Dart ≃ T'.Dart, f T.root = T'.root ∧
    ∀ d, f (T.edge d) = T'.edge (f d) ∧ f (T.vertex d) = T'.vertex (f d)
/-- Isomorphism is an equivalence relation. -/
instance isoSetoid : Setoid Triangulation where
  r := Iso
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, rfl, fun _ => ⟨rfl, rfl⟩⟩
      symm := by
        rintro T T' ⟨f, h0, h⟩
        refine ⟨f.symm, by rw [← h0, f.symm_apply_apply], fun d => ?_⟩
        constructor <;> apply f.injective
        · rw [(h _).1, f.apply_symm_apply, f.apply_symm_apply]
        · rw [(h _).2, f.apply_symm_apply, f.apply_symm_apply]
      trans := by
        rintro T T' T'' ⟨f, f0, hf⟩ ⟨g, g0, hg⟩
        refine ⟨f.trans g, by simp [f0, g0], fun d => ?_⟩
        simp [(hf d).1, (hf d).2, (hg (f d)).1, (hg (f d)).2] }
/-- The Borel σ-algebra of the local topology: it is generated by the events "the … -/
instance : MeasurableSpace Triangulation := MeasurableSpace.generateFrom
    {S | ∃ (r : ℕ) (T₀ : Triangulation),
      S = {T | RootedMap.AgreeUpTo r T₀.toRootedMap T.toRootedMap}}
end Triangulation
open Triangulation
/-- `𝒯_{n,p}`: the finite triangulations of the `p`-gon with `n` inner vertices, up … -/
def triangulations (n p : ℕ) : Set (Quotient isoSetoid) :=
  Quotient.mk _ '' {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}
/-- The critical weight `1 / (12 √3)` of an inner vertex. -/
noncomputable def criticalWeight : ℝ := 1 / (12 * √3)
/-- The partition function `Z(p) = ∑_n (12 √3)^{-n} #𝒯_{n,p}`. -/
noncomputable def Z (p : ℕ) : ℝ := ∑' n, criticalWeight ^ n * (triangulations n p).ncard
/-- The constant `C(p) = 3^{p-2} p (2p)! / (4 √(2π) (p!)²)` in `#𝒯_{n,p} ∼ C(p) (12` … -/
noncomputable def C (p : ℕ) : ℝ :=
  3 ^ ((p : ℤ) - 2) * p * (2 * p).factorial / (4 * √(2 * Real.pi) * (p.factorial : ℝ) ^ 2)
/-- The measure which gives mass `1` to each isomorphism class of `𝒯_{n,p}`. -/
noncomputable def countingLaw (n p : ℕ) : Measure Triangulation :=
  Measure.sum fun t : triangulations n p => Measure.dirac (Quotient.out (t : Quotient isoSetoid))
/-- The law of `T_n^{(p)}`, uniform on `𝒯_{n,p}`. -/
noncomputable def uniformLaw (n p : ℕ) : Measure Triangulation :=
  ((triangulations n p).ncard : ℝ≥0∞)⁻¹ • countingLaw n p
/-- The Boltzmann law `ℙ^{(p)}`: each finite triangulation of the `p`-gon with `n` … -/
noncomputable def boltzmann (p : ℕ) : Measure Triangulation :=
  Measure.sum fun n => ENNReal.ofReal (criticalWeight ^ n / Z p) • countingLaw n p
/-- `μ` is the law `ℙ_∞^{(p)}` of the UIPT of the `p`-gon: the limit in distribution … -/
def IsUIPT (p : ℕ) (μ : Measure Triangulation) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (r : ℕ) (T₀ : Triangulation),
    let S := {T : Triangulation | RootedMap.AgreeUpTo r T₀.toRootedMap T.toRootedMap}
    Tendsto (fun n => uniformLaw n p S) atTop (𝓝 (μ S))
end Maps
section Peeling
open MeasureTheory Set
open scoped ENNReal Classical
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
/-- `|𝐡|`, the number of inner vertices of `𝐡`: those that are not on the boundary … -/
noncomputable def innerVertices (h : WithHoles T) : ℕ := (h.vertices \ T.boundaryVertices).ncard
/-- The boundary of `T`, with a single hole. -/
noncomputable def start (T : RootedMap) : WithHoles T := ⟨[T.boundary], {T.externalFace}⟩
/-- The cycles that replace the cycle `d :: c` when `d` is peeled. Event `𝖵`: the … -/
noncomputable def peelHole (d : T.Dart) (c : List T.Dart) : List (List T.Dart) := let a := T.face d
  let b := T.face a
  if c = [T.edge d] then []
  else if ∃ e ∈ d :: c, T.origin e = T.origin b then
    [T.edge a :: c.takeWhile (T.origin · ≠ T.origin b),
      T.edge b :: c.dropWhile (T.origin · ≠ T.origin b)]
  else [T.edge b :: T.edge a :: c]
/-- The list `c` up to rotation, started from its element `d`, without `d`. -/
noncomputable def after (d : T.Dart) (c : List T.Dart) : List T.Dart := (c.rotate (c.idxOf d)).tail
/-- The triangulation with holes obtained by peeling the dart `d`, which belongs to … -/
noncomputable def peel (h : WithHoles T) (d : T.Dart) : WithHoles T where
  holes := h.holes.flatMap fun c => if d ∈ c then peelHole d (after d c) else [c]
  faces := insert (T.leftFace d) h.faces
/-- The triangulations with holes obtained from the boundary of `T` by peeling. -/
inductive Reachable : WithHoles T → Prop
  | start : Reachable (start T)
  | peel (h : WithHoles T) (d : T.Dart) :
      Reachable h → (∃ c ∈ h.holes, d ∈ c) → Reachable (h.peel d)
/-- The map induced by `f : T.Dart → T'.Dart` on the darts of the cycles: a dart of … -/
def across (f : T.Dart → T'.Dart) (d : T.Dart) : T'.Dart := T'.edge (f (T.edge d))
/-- `f` is an isomorphism between the triangulations with holes `𝐡 ⊂ T` and `𝐡' ⊂` … -/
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
/-- A (deterministic) peeling algorithm: it chooses an edge of a cycle of each … -/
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
/-- Exact interface of the union proof used by `filtration`. -/
theorem filtration._proof_2 : ∀ (A : PeelingAlgorithm) (n : ℕ)
    (x : ℕ → Set Triangulation) (h : ∀ i, MeasurableSet (x i) ∧
      ∀ T T' : Triangulation,
        (∀ i ≤ n, (A.explore T i).Same (A.explore T' i)) → (T ∈ x i ↔ T' ∈ x i)),
    ∀ T T' : Triangulation, (∀ i ≤ n, (A.explore T i).Same (A.explore T' i)) →
      (T ∈ ⋃ i, x i ↔ T' ∈ ⋃ i, x i) := by sorry
/-- The filtration `(ℱ_n)` of the exploration, `ℱ_n` being generated by `ℋ_0, …` … -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace Triangulation) where
  seq n :=
    { MeasurableSet' := fun S => MeasurableSet S ∧ ∀ T T' : Triangulation,
        (∀ i ≤ n, (A.explore T i).Same (A.explore T' i)) → (T ∈ S ↔ T' ∈ S)
      measurableSet_empty := ⟨.empty, fun _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun _ h => ⟨h.1.compl, fun T T' e => not_congr (h.2 T T' e)⟩
      measurableSet_iUnion := fun x h => ⟨.iUnion fun i => (h i).1, fun T T' e =>
        _root_.PlanarMapsGrowthFragmentations.PeelingAlgorithm.filtration._proof_2
          A n x h T T' e⟩ }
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
namespace RootedMap
variable (T : RootedMap)
/-- The faces of `T` inside the hole bounded by the cycle `c`: those reached from … -/
def inside (c : List T.Dart) : Set T.Face := {F | ∃ d ∈ c, T.edge d ∉ c ∧ Relation.ReflTransGen
    (fun F G => ∃ e, leftFace e = F ∧ leftFace (T.edge e) = G ∧ e ∉ c ∧ T.edge e ∉ c)
    (leftFace d) F}
/-- The number of inner vertices of the triangulation that fills the hole bounded by … -/
noncomputable def volumeInside (c : List T.Dart) : ℕ :=
  ({x | ∃ d, T.leftFace d ∈ T.inside c ∧ origin d = x} \ {x | ∃ d ∈ c, origin d = x}).ncard
/-- The triangulation `t` fills the hole of `T` bounded by the cycle `c`, the root … -/
def IsFilling (c : List T.Dart) (t : Triangulation) : Prop :=
  let inner : Set t.Dart := {d | leftFace d ≠ t.externalFace}
  ∃ g : t.Dart → T.Dart, t.boundary.map g = c ∧ BijOn g inner {d | T.leftFace d ∈ T.inside c} ∧
    ∀ d ∈ inner, g (t.face d) = T.face (g d) ∧ (t.edge d ∈ inner → g (t.edge d) = T.edge (g d))
end RootedMap
/-- `f(p) = C(p) / Z(p)`. -/
noncomputable def cycleWeight (p : ℕ) : ℝ := C p / Z p
theorem volumeWeight._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem volumeWeight._proof_2 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] volumeWeight._proof_1 volumeWeight._proof_2
/-- `g(1) = 1 + 2 / √3` and `g(p) = (2p - 3) (2p - 1) / 3` for `p ≥ 2`. -/
noncomputable def volumeWeight (p : ℕ) : ℝ :=
  if p = 1 then 1 + 2 / √3 else (2 * p - 3) * (2 * p - 1) / 3
namespace PeelingAlgorithm
variable (A : PeelingAlgorithm)
/-- The cycle martingale `M_n = ∑_i f(ℓ_i(n))`, with `ℓ_i(n)` the perimeters of the … -/
noncomputable def M (n : ℕ) (T : Triangulation) : ℝ :=
  ((A.explore T n).holes.map fun c => cycleWeight c.length).sum
/-- The volume martingale `V_n = |ℋ_n| + ∑_i g(ℓ_i(n))`. -/
noncomputable def V (n : ℕ) (T : Triangulation) : ℝ := (A.explore T n).innerVertices +
    ((A.explore T n).holes.map fun c => volumeWeight c.length).sum
end PeelingAlgorithm
/-- `b_{-1}^{(m)} = (12 √3)^{-1} Z(m + 1) / Z(m)`, the probability of the event `𝖢` … -/
noncomputable def bNew (m : ℕ) : ℝ := criticalWeight * Z (m + 1) / Z m
/-- `b_k^{(m)} = Z(k + 1) Z(m - k) / Z(m)`, the probability of the event `𝖦_k`, for … -/
noncomputable def bSplit (m k : ℕ) : ℝ := Z (k + 1) * Z (m - k) / Z m
/-- `b_∅^{(2)} = 1 / Z(2)`, the probability of the event `𝖵` for a cycle of … -/
noncomputable def bClose : ℝ := 1 / Z 2
end Peeling
section Layers
open MeasureTheory Set
open scoped ENNReal Classical
open WithHoles
namespace RootedMap
variable (T : RootedMap)
/-- The faces of the ball `B_r(T)`: those with a vertex at height less than `r`, and … -/
def ballFaces (r : ℕ) : Set T.Face :=
  insert T.externalFace {F | ∃ d, leftFace d = F ∧ T.height (origin d) < r}
/-- The darts of the cycles of `B_r(T)`, with the hole on their left: `d` has a face … -/
def ballDarts (r : ℕ) : Set T.Dart := {d | leftFace (T.edge d) ∈ T.ballFaces r ∧
    (leftFace d ∉ T.ballFaces r ∨ T.height (origin d) = r ∧ T.height (target d) = r)}
/-- The dart that follows `d` on its cycle of `B_r(T)`: the other dart of the edge … -/
noncomputable def ballNext (r : ℕ) (d : T.Dart) : T.Dart :=
  if T.edge d ∈ T.ballDarts r then T.edge d
  else if h : ∃ k : ℕ, (T.vertex ^ k) (T.face d) ∈ T.ballDarts r
    then (T.vertex ^ Nat.find h) (T.face d) else d
/-- The cycles of `B_r(T)`, also called the cycles at height `r`, as sets of darts. … -/
def ballCycles (r : ℕ) : Set (Set T.Dart) :=
  {c | ∃ d ∈ T.ballDarts r, c = {e | ∃ k : ℕ, (T.ballNext r)^[k] d = e}}
/-- The distance between two cycles; `∞` if one of them is empty. -/
noncomputable def cycleDist (c c' : List T.Dart) : ℕ∞ :=
  ⨅ (d ∈ c) (e ∈ c'), T.graph.edist (origin d) (origin e)
/-- The Hausdorff distance between two sets of vertices, for the graph distance. -/
noncomputable def hausdorffDist (A B : Set T.Vertex) : ℕ∞ :=
  max (⨆ x ∈ A, ⨅ y ∈ B, T.graph.edist x y) (⨆ y ∈ B, ⨅ x ∈ A, T.graph.edist x y)
/-- The lost cycles at height `r` for the triangulation with holes `𝐡 ⊂ T`: the … -/
def lostCycles (h : WithHoles T) (r : ℕ) : Set (Set T.Dart) :=
  {c' ∈ T.ballCycles r | ∃ c ∈ h.holes, ∀ d ∈ c', d ∈ c ∨ T.edge d ∈ c ∨ leftFace d ∈ T.inside c}
end RootedMap
namespace PeelingAlgorithm
variable (A : PeelingAlgorithm)
/-- `A` is a peeling by layers frozen below level `c`. Call a cycle active if its … -/
def IsLayersFrozenBelow (c : ℝ) : Prop := ∀ (T : Triangulation) (n : ℕ),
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
/-- `θ_r`: the first time when all the vertices of all the cycles have height at … -/
noncomputable def theta (r : ℕ) (T : Triangulation) : WithTop ℕ :=
  firstTime fun n => ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)
/-- The triangulation with holes obtained when the exploration stops. For a peeling … -/
noncomputable def final (T : Triangulation) : WithHoles T.toRootedMap :=
  A.exploreAt T (A.stopTime T)
/-- The children of the cycle `(n, c)`, the largest first: the cycles created when … -/
noncomputable def children (T : Triangulation) (x : ℕ × List T.Dart) : List (ℕ × List T.Dart) :=
  if h : ∃ m, x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d then
    ((peelHole (Nat.find_spec h).2.choose (after (Nat.find_spec h).2.choose x.2)).mergeSort
      fun c c' => c'.length ≤ c.length).map fun c => (Nat.find h + 1, c)
  else [x]
-- Only aligns auxiliary matcher names; it does not change the kernel definition.
set_option bootstrap.genMatcherCode false in
/-- The left-twig which starts from the cycle `x`: its `k`-th cycle, for `k = 0, 1` … -/
noncomputable def twigFrom (T : Triangulation) (x : ℕ × List T.Dart) : ℕ → Option (ℕ × List T.Dart)
  | 0 => some x
  | k + 1 => (twigFrom T x k).bind fun y => (A.children T y)[0]?
/-- The daughter born at step `k` of the left-twig which starts from `x`: the second … -/
noncomputable def daughterAt (T : Triangulation) (x : ℕ × List T.Dart) (k : ℕ) :
    Option (ℕ × List T.Dart) :=
  (A.twigFrom T x k).bind fun y => (A.children T y)[1]?
/-- The daughters of the left-twig which starts from `x`, in decreasing order of … -/
noncomputable def daughters (T : Triangulation) (x : ℕ × List T.Dart) : List (ℕ × List T.Dart) :=
  ((List.range ((firstTime fun k => A.twigFrom T x k = none).untopD 0)).filterMap
    (A.daughterAt T x)).mergeSort fun y y' => y'.2.length ≤ y.2.length
/-- The first cycle of the left-twig labelled by the node `u` of the Ulam tree … -/
noncomputable def twigStart (T : Triangulation) : List ℕ → Option (ℕ × List T.Dart)
  | [] => some (0, T.boundary)
  | j :: u => (twigStart T u).bind fun x => (A.daughters T x)[j]?
/-- The `k`-th cycle, `k = 0, 1, …`, of the left-twig `u`; the empty list, of length … -/
noncomputable def cycle (T : Triangulation) (u : List ℕ) (k : ℕ) : List T.Dart :=
  (((A.twigStart T u).bind fun x => A.twigFrom T x k).map Prod.snd).getD []
/-- The perimeter at birth of the daughter born at step `k` of the left-twig `u` … -/
noncomputable def daughterSize (T : Triangulation) (u : List ℕ) (k : ℕ) : ℕ :=
  (((A.twigStart T u).bind fun x => A.daughterAt T x k).map fun y => y.2.length).getD 0
/-- The perimeter of the first cycle of the left-twig `u` with the property `P`; `0` … -/
noncomputable def firstLength (T : Triangulation) (u : List ℕ) (P : List T.Dart → Prop) : ℕ :=
  if h : ∃ k, P (A.cycle T u k) then (A.cycle T u (Nat.find h)).length else 0
/-- `L̃_u(t)`: the size of the left-twig `u` at age `t`, when the exploration of its … -/
noncomputable def sizeAtAge (T : Triangulation) (u : List ℕ) (e : ℕ → ℝ) (t : ℝ) : ℕ :=
  (A.cycle T u (sInf {k | t < ∑ i ∈ Finset.range (k + 1), e i})).length
/-- `ℒ_u(r)`: the perimeter of the first cycle of the left-twig `u` whose vertices … -/
noncomputable def relativeSize (T : Triangulation) (u : List ℕ) (r : ℕ) : ℕ :=
  A.firstLength T u fun c => r ≤ T.cycleDist c (A.cycle T u 0)
/-- `h_u`: the distance between the first cycle of the left-twig `u` and that of its … -/
noncomputable def birthHeight (T : Triangulation) : List ℕ → ℕ∞
  | [] => 0
  | j :: u => T.cycleDist (A.cycle T (j :: u) 0) (A.cycle T u 0)
/-- `L_u(r)`: the perimeter of the cycle of `B_r(T)` which belongs to the left-twig … -/
noncomputable def sizeAtHeight (T : Triangulation) (u : List ℕ) (r : ℕ) : ℕ :=
  A.firstLength T u fun c => {d | d ∈ c} ∈ T.ballCycles r
/-- `H_n`: the minimal height of a vertex of the locally largest cycle `𝒞*(n)`; `∞` … -/
noncomputable def minHeight (T : Triangulation) (n : ℕ) : ℕ∞ :=
  ⨅ d ∈ A.cycle T [] n, (T.height (T.origin d) : ℕ∞)
end PeelingAlgorithm
/-- The transition probabilities of the marked chain of the locally largest cycle. … -/
noncomputable def markedKernel (p : ℕ) (x : ℕ × ℕ) : ℝ := if p = 0 then if x = (0, 0) then 1 else 0
  else (if x = (p + 1, 0) then bNew p else 0) + (if p = 2 ∧ x = (0, 0) then bClose else 0) +
    ∑ k ∈ Finset.range p, if x = (max (k + 1) (p - k), min (k + 1) (p - k)) then bSplit p k else 0
/-- The transition probability `𝐛(p, q)` of the chain of the perimeters of the … -/
noncomputable def kernel (p q : ℕ) : ℝ := ∑ d ∈ Finset.range (p + 2), markedKernel p (q, d)
theorem logStepLaw._proof_1 : @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞
    Algebra.toSMul instSMulOfMul Algebra.toSMul := IsScalarTower.right
attribute [local instance] logStepLaw._proof_1
/-- `Π^{(p)}`, the law of `ln (L̃^{(p)}(1) / p)`, where `L̃^{(p)}` is the chain with … -/
noncomputable def logStepLaw (p : ℕ) : Measure ℝ :=
  letI : @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ Algebra.toSMul instSMulOfMul Algebra.toSMul :=
    logStepLaw._proof_1
  ∑ q ∈ Finset.Icc 1 (p + 1), ENNReal.ofReal (kernel p q) • Measure.dirac (Real.log (q / p))
end Layers
section Skorokhod
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
/-- `J₁` convergence on `[0, ∞)`: there are increasing bijections `c n` of `[0, ∞)` … -/
def J1Tendsto {E : Type*} [PseudoMetricSpace E] (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) : Prop :=
  ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
    ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T)
/-- `Φ` is continuous on `D(ℝ₊, E) × M`, with `J₁` on the first factor. Only its … -/
def J1Continuous {E M : Type*} [PseudoMetricSpace E] [TopologicalSpace M]
    (Φ : (ℝ≥0 → E) × M → ℝ) : Prop :=
  ∀ (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (x : ℕ → M) (y : M), (∀ n, IsCadlag (f n)) → IsCadlag g →
    J1Tendsto f g → Tendsto x atTop (𝓝 y) → Tendsto (fun n => Φ (f n, x n)) atTop (𝓝 (Φ (g, y)))
section Law
variable {E M ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace M]
  [MeasurableSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
  [MeasurableSpace Ω']
/-- Joint convergence in distribution, along the filter `l`, of random càdlàg paths … -/
def TendstoInLawJoint (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (S : ∀ n, Ω n → M) (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) (R : Ω' → M) : Prop :=
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  (∀ n, (∀ t, AEMeasurable (fun ω => Y n ω t) (μ n)) ∧ AEMeasurable (S n) (μ n)) ∧
    ((∀ t, AEMeasurable (fun ω => Z ω t) ν) ∧ AEMeasurable R ν) ∧
    (∀ n, ∀ᵐ ω ∂μ n, IsCadlag (Y n ω)) ∧ (∀ᵐ ω ∂ν, IsCadlag (Z ω)) ∧
    ∀ Φ : (ℝ≥0 → E) × M → ℝ, Measurable Φ → (∃ C, ∀ z, |Φ z| ≤ C) → J1Continuous Φ →
      Tendsto (fun n => ∫ ω, Φ (Y n ω, S n ω) ∂μ n) l (𝓝 (∫ ω, Φ (Z ω, R ω) ∂ν))
/-- Convergence in distribution of random càdlàg paths with values in `E`, for `J₁`. -/
def TendstoInLaw (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) : Prop :=
  TendstoInLawJoint l μ Y (fun _ _ => ()) ν Z fun _ => ()
/-- The convergence `(d)` for families of real paths indexed by a countable set `J` … -/
def TendstoInLawFamily {J : Type*} (l : Filter ι) (μ : ∀ n, Measure (Ω n))
    (Y : ∀ n, Ω n → J → ℝ≥0 → ℝ) (S : ∀ n, Ω n → J → M) (ν : Measure Ω')
    (Z : Ω' → J → ℝ≥0 → ℝ) (R : Ω' → J → M) : Prop :=
  ∀ F : Finset J, TendstoInLawJoint l μ (fun n ω t (j : F) => Y n ω j t)
    (fun n ω (j : F) => S n ω j) ν (fun ω t (j : F) => Z ω j t) fun ω (j : F) => R ω j
end Law
instance fact_one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
theorem Ell3Dec._proof_1 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] Ell3Dec._proof_1
/-- `ℓ³↓`: the sequences `x₀ ≥ x₁ ≥ ⋯ ≥ 0` with `∑ xᵢ³ < ∞`, with the distance `(∑` … -/
def Ell3Dec : Type := {x : lp (fun _ : ℕ => ℝ) 3 // Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ (x : ℕ → ℝ) i}
namespace Ell3Dec
noncomputable instance instMetricSpace : MetricSpace Ell3Dec :=
  inferInstanceAs (MetricSpace (Subtype _))
noncomputable instance : MeasurableSpace Ell3Dec := borel _
instance : BorelSpace Ell3Dec := ⟨rfl⟩
noncomputable instance instFunLikeNatReal : FunLike Ell3Dec ℕ ℝ where
  coe x := x.1
  coe_injective _ _ h := Subtype.ext (lp.ext h)
noncomputable instance instZero : Zero Ell3Dec := ⟨⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩
end Ell3Dec
/-- The family `(x_j)` of nonnegative reals ranked in nonincreasing order, with … -/
noncomputable def ranked {J : Type*} (x : J → ℝ) : Ell3Dec := open Classical in
  if h : ∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard
  then h.choose else 0
end Skorokhod
section CellSystem
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
theorem nu._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem nu._proof_2 : (4 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 4
attribute [local instance] nu._proof_1 nu._proof_2
/-- The dislocation measure `ν(dx) = (x(1 - x))^{-5/2} dx` on `[1/2, 1)`. -/
noncomputable def nu : Measure ℝ := (volume.restrict (Ico (1 / 2) 1)).withDensity
    fun x => ENNReal.ofReal ((x * (1 - x)) ^ (-5 / 2 : ℝ))
theorem Psi._proof_1 : (7 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 7
theorem Psi._proof_2 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] Psi._proof_1 Psi._proof_2
/-- `Ψ(q) = -(8/3) q + ∫ (x^q - 1 + q (1 - x)) ν(dx)`. -/
noncomputable def Psi (q : ℝ) : ℝ := -(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu
/-- `Π`, the Lévy measure of `ξ`: the image of `ν` under the logarithm. -/
noncomputable def levyMeasure : Measure ℝ := nu.map Real.log
/-- `ξ` has the law of the Lévy process with Laplace exponent `Ψ`, started from `0` … -/
structure IsXi {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ≥0 → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable fun ω => ξ ω t
  cadlag : ∀ᵐ ω ∂μ, IsCadlag (ξ ω)
  zero : ∀ᵐ ω ∂μ, ξ ω 0 = 0
  indep : HasIndepIncrements (fun t ω => ξ ω t) μ
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
    mgf (fun ω => ξ ω t - ξ ω s) μ q = Real.exp (((t : ℝ) - s) * Psi q)
/-- `∫_0^u e^{γ y(s)} ds`. -/
noncomputable def clock (γ : ℝ) (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (u : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))
/-- `∫_0^∞ e^{γ y(s)} ds`. -/
noncomputable def lifetime (γ : ℝ) (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))
/-- The Lamperti transform of `y`, started from `1` if `y(0) = 0`: `e^{y(τ(t))}` for … -/
noncomputable def lamperti (γ : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := open Classical in
  if (t : ℝ≥0∞) < lifetime γ y then Real.exp (y (sInf {u | (t : ℝ≥0∞) < clock γ y u})) else 0
/-- `𝗍_△ = √3 / (8 √π)`. -/
noncomputable def tTri : ℝ≥0 := NNReal.sqrt 3 / (8 * NNReal.sqrt NNReal.pi)
/-- `𝖺_△ = 1 / (2 √3)`. -/
noncomputable def aTri : ℝ≥0 := 1 / (2 * NNReal.sqrt 3)
/-- `X`, started from `1`, of index `-1/2`: `X(t) = e^{ξ(τ(t))}` with `τ` the … -/
noncomputable def cellX (y : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := lamperti (1 / 2) y
/-- `X̃`, started from `1`, of index `-3/2`, with the same driving path `y`. -/
noncomputable def cellXTilde (y : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := lamperti (3 / 2) y
/-- `X̄(t) = X((2 𝗍_△ / 𝖺_△) t)`. -/
noncomputable def cellXBar (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := cellX y (2 * tTri / aTri * t)
/-- The size `f(t-) - f(t)` of the downward jump of `f` at `t`. It is `0` at `t =` … -/
noncomputable def drop (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Function.leftLim f t - f t
/-- `t` is the time of the downward jump of `f` of rank `j = 0, 1, 2, …`: the jumps … -/
def IsRankedJump (f : ℝ≥0 → ℝ) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < drop f t ∧ {s | drop f t < drop f s ∨ (drop f s = drop f t ∧ s < t)}.encard = j
/-- The time of the jump of rank `j` of `f`, which is unique; `∞` if there is none. -/
noncomputable def jumpTime (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsRankedJump f j t), (t : ℝ≥0∞)
/-- The size of the jump of rank `j` of `f`; `0` if there is none, since then … -/
noncomputable def jumpSize (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ := drop f (jumpTime f j).toNNReal
/-- The Ulam tree `𝕌 = ⋃ ℕⁿ`. The word `(u₁, …, uₙ)` is the list `[uₙ, …, u₁]`, so … -/
abbrev Ulam : Type := List ℕ
/-- `𝕌_k`: the words of length at most `k` with letters among the first `k`. -/
def ulamBlock (k : ℕ) : Set Ulam := {u | u.length ≤ k ∧ ∀ j ∈ u, j < k}
/-- The size of the cell `u` as a function of its age, in the cell system driven by … -/
noncomputable def cell (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0 → ℝ
  | [], t => lamperti γ (y []) (c * t)
  | j :: u, t =>
    let x := jumpSize (cell γ c y u) j
    x * lamperti γ (y (j :: u)) (x.toNNReal ^ (-γ) * (c * t))
/-- `β_u`: the age of the mother of `u` at the birth of `u`, that is the time of the … -/
noncomputable def birthAge (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => jumpTime (cell γ c y u) j
/-- `b_u`, the birth time of `u`: the sum of `β_v` over the ancestors `v` of `u` … -/
noncomputable def birthTime (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => birthTime γ c y u + birthAge γ c y (j :: u)
/-- The size of the cell `u` at time `t`: `𝒳_u(t - b_u)` if `b_u ≤ t`, and `0` … -/
noncomputable def cellAt (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (u : Ulam) (t : ℝ≥0) : ℝ :=
  open Classical in
  if birthTime γ c y u ≤ t then cell γ c y u (t - (birthTime γ c y u).toNNReal) else 0
/-- The growth-fragmentation `t ↦ 𝐗(t)`: the sizes of the cells at time `t`, ranked … -/
noncomputable def growthFragmentation (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (t : ℝ≥0) : Ell3Dec :=
  ranked fun u => cellAt γ c y u t
/-- The extinction time: the infimum of the times at which no cell is alive; `∞` if … -/
noncomputable def extinctionTime (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∀ u, cellAt γ c y u t = 0), (t : ℝ≥0∞)
/-- The random paths `ξ u`, `u ∈ 𝕌`, are independent with the law of `ξ`. The … -/
structure IsDriving {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (μ : Measure Ω) :
    Prop where
  isXi : ∀ u, IsXi (fun ω => ξ ω u) μ
  indep : iIndepFun (fun u ω => ξ ω u) μ
end CellSystem
section Discrete
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Nat
/-- The exact count: `#𝒯_{n,p} = 4^{n-1} p (2p)! (2p + 3n - 5)!! / ((p!)² n! (2p + n` … -/
def Enumeration : Prop := ∀ n p : ℕ, 1 ≤ p → (n, p) ≠ (0, 1) →
  4 * p ! ^ 2 * n ! * (2 * p + n - 1)‼ * (triangulations n p).ncard =
    4 ^ n * p * (2 * p)! * (2 * p + 3 * n - 5)‼
/-- Exact triangulation enumeration. -/ theorem enumeration : Enumeration := by sorry
theorem PartitionFunction._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem PartitionFunction._proof_2 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
theorem PartitionFunction._proof_3 : (3 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3
theorem PartitionFunction._proof_4 : (5 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 5
theorem PartitionFunction._proof_5 : (7 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 7
attribute [local instance] PartitionFunction._proof_1 PartitionFunction._proof_2
  PartitionFunction._proof_3 PartitionFunction._proof_4 PartitionFunction._proof_5
/-- `Z(1) = (2 - √3) / 4` and `Z(p) = 6^p (2p - 5)!! / (8 √3 p!)` for `p ≥ 2`, with … -/
def PartitionFunction : Prop :=
  (∀ p, 1 ≤ p → Summable fun n => criticalWeight ^ n * ((triangulations n p).ncard : ℝ)) ∧
    Z 1 = (2 - √3) / 4 ∧ ∀ p, 2 ≤ p → Z p = 6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)
/-- Partition-function formulas. -/ theorem partitionFunction : PartitionFunction := by sorry
/-- For `p ≥ 1`, the Boltzmann law `ℙ^{(p)}` is a probability measure. -/
def BoltzmannProbability : Prop := ∀ p, 1 ≤ p → IsProbabilityMeasure (boltzmann p)
/-- Probability law. -/ theorem boltzmannProbability : BoltzmannProbability := by sorry
/-- The UIPT of the `p`-gon exists. -/
def UIPTExists : Prop := ∀ p, 1 ≤ p → ∃ μ, IsUIPT p μ
/-- UIPT existence. -/ theorem uiptExists : UIPTExists := by sorry
/-- The law of the UIPT of the `p`-gon is unique. -/
def UIPTUnique : Prop := ∀ p μ μ', IsUIPT p μ → IsUIPT p μ' → μ = μ'
/-- UIPT uniqueness. -/ theorem uiptUnique : UIPTUnique := by sorry
/-- `(12 √3)^{-N} Z(p)^{-1} ∏ Z(ℓ_i)`, with `N` the number of inner vertices of `𝐡` … -/
noncomputable def boltzmannWeight {T : RootedMap} (p : ℕ) (h : WithHoles T) : ℝ :=
  criticalWeight ^ h.innerVertices / Z p * (h.holes.map fun c => Z c.length).prod
/-- `(12 √3)^{-N} C(p)^{-1} (∏ Z(ℓ_i)) ∑ C(ℓ_j) / Z(ℓ_j)`. -/
noncomputable def uiptWeight {T : RootedMap} (p : ℕ) (h : WithHoles T) : ℝ :=
  criticalWeight ^ h.innerVertices / C p * (h.holes.map fun c => Z c.length).prod *
    (h.holes.map fun c => C c.length / Z c.length).sum
/-- The event that `ℋ_n(T) = 𝐡` and that, for each `i`, the triangulation which … -/
def fillingEvent (A : PeelingAlgorithm) (n : ℕ) {T₀ : RootedMap} (h : WithHoles T₀)
    (B : ℕ → Set Triangulation) : Set Triangulation :=
  {T | h.Same (A.explore T n) ∧
    ∀ i c, (A.explore T n).holes[i]? = some c → ∃ t ∈ B i, T.IsFilling c t}
/-- Exact interface of the list-index proof shared with the stopping-time statement. -/
theorem Proposition3._proof_2 : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)
    (i : Fin (A.explore T₀ n).holes.length), i.1 < (A.explore T₀ n).holes.length := by sorry
/-- **Proposition 3.** Let `𝐡 = ℋ_n(T₀)`, with cycles of perimeters `ℓ_1, …, ℓ_k`. … -/
def Proposition3 : Prop := ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i =>
      GetElem.getElem h.holes i (Proposition3._proof_2 A T₀ n i) |>.length
    let w : Fin h.holes.length → ℝ := fun j => C (ℓ j) / Z (ℓ j)
    let S := {T : Triangulation | h.Same (A.explore T n)}
    (boltzmann p S = ENNReal.ofReal (boltzmannWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        boltzmann p (fillingEvent A n h B) = boltzmann p S * ∏ i, boltzmann (ℓ i) (B i)) ∧
    ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
      U p S = ENNReal.ofReal (uiptWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        U p (fillingEvent A n h B) = U p S * ∑ j, ENNReal.ofReal (w j / ∑ i, w i) *
          ∏ i, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i)
/-- Proposition 3: peeling weights. -/ theorem proposition3 : Proposition3 := by sorry
/-- **Corollary 4.** The two formulas of Proposition 3 hold at a stopping time `τ` … -/
def Corollary4 : Prop := ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
  ∀ τ : Triangulation → WithTop ℕ, IsStoppingTime A.filtration τ →
  ∀ (T₀ : Triangulation) (k : ℕ),
    let h := A.explore T₀ k
    let S := {T | τ T ≠ ⊤ ∧ h.Same (A.exploreAt T (τ T))}
    (0 < boltzmann p S → boltzmann p S = ENNReal.ofReal (boltzmannWeight p h)) ∧
      ∀ μ, IsUIPT p μ → 0 < μ S → μ S = ENNReal.ofReal (uiptWeight p h)
/-- Corollary 4: stopping-time weights. -/ theorem corollary4 : Corollary4 := by sorry
/-- The law of the fillings at a stopping time `τ`. Under `ℙ^{(p)}`, given `ℋ_τ = 𝐡` … -/
def FillingsAtStoppingTime : Prop := ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
  ∀ τ : Triangulation → WithTop ℕ, IsStoppingTime A.filtration τ →
  ∀ (T₀ : Triangulation) (k : ℕ),
    let h := A.explore T₀ k
    let S := {T | τ T ≠ ⊤ ∧ h.Same (A.exploreAt T (τ T))}
    0 < boltzmann p S → ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
      boltzmann p {T ∈ S | ∀ i c, (A.exploreAt T (τ T)).holes[i]? = some c →
          ∃ t ∈ B i, T.IsFilling c t} =
        boltzmann p S * ∏ i : Fin h.holes.length,
          boltzmann (GetElem.getElem h.holes i (Proposition3._proof_2 A T₀ k i)).length (B i)
/-- Stopping-time fillings. -/ theorem fillingsAtStoppingTime : FillingsAtStoppingTime := by sorry
/-- **Proposition 5.** `g(p)` is the mean number of inner vertices of a Boltzmann … -/
def Proposition5 : Prop :=
  ∀ p, 1 ≤ p → ∫⁻ T, (T.innerVertices : ℝ≥0∞) ∂boltzmann p = ENNReal.ofReal (volumeWeight p)
/-- Proposition 5: expected inner vertices. -/ theorem proposition5 : Proposition5 := by sorry
/-- **Proposition 6.** Under `ℙ^{(p)}`, the process `(V_n)` is a nonnegative … -/
def Proposition6 : Prop := ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
    (∀ n T, 0 ≤ A.V n T) ∧ (∀ T : Triangulation, T.perimeter = p → A.V 0 T = volumeWeight p) ∧
      Martingale A.V A.filtration (boltzmann p) ∧ UniformIntegrable A.V 1 (boltzmann p)
/-- Proposition 6: volume martingale. -/ theorem proposition6 : Proposition6 := by sorry
/-- **Proposition 7.** Under `ℙ^{(p)}`, the process `(M_n)` is a nonnegative … -/
def Proposition7 : Prop := ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
    (∀ n T, 0 ≤ A.M n T) ∧ (∀ T : Triangulation, T.perimeter = p → A.M 0 T = cycleWeight p) ∧
      Martingale A.M A.filtration (boltzmann p)
/-- Proposition 7: cycle martingale. -/ theorem proposition7 : Proposition7 := by sorry
/-- **Corollary 8.** If `τ_0 ≤ τ_1 ≤ ⋯` are stopping times which are almost surely … -/
def Corollary8 : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ) (μ : Measure Triangulation), 1 ≤ p → IsUIPT p μ →
  ∀ (τ : ℕ → Triangulation → WithTop ℕ) (hτ : ∀ n, IsStoppingTime A.filtration (τ n))
    (hmono : Monotone τ), (∀ n, ∀ᵐ T ∂boltzmann p, τ n T ≠ ⊤) → (∀ n, ∀ᵐ T ∂μ, τ n T ≠ ⊤) →
    Martingale (fun n => stoppedValue A.M (τ n)) (stoppedFiltration hτ hmono) (boltzmann p)
/-- Corollary 8: stopped martingales. -/ theorem corollary8 : Corollary8 := by sorry
/-- Let the algorithm stop only when there is no hole. Under `ℙ^{(p)}`, the … -/
def LocallyLargestChain : Prop :=
  ∀ A : PeelingAlgorithm, (∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = []) →
  ∀ (p : ℕ), 1 ≤ p → ∀ (n : ℕ) (x y : ℕ → ℕ), x 0 = p →
    boltzmann p {T | (∀ i ≤ n, (A.cycle T [] i).length = x i) ∧
        ∀ i < n, A.daughterSize T [] i = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i))
/-- The locally largest chain law. -/ theorem locallyLargestChain : LocallyLargestChain := by sorry
/-- **Lemma 10**, with a corrected constant in (ii). (i) `p^{3/2} ∫ F dΠ^{(p)} → 2` … -/
def Lemma10 : Prop :=
  (∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → (∀ x, 0 ≤ F x) → F =O[𝓝 0] (fun x => x ^ 2) →
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x, F x ∂logStepLaw p) atTop
      (𝓝 (2 * tTri * ∫ x, F x ∂levyMeasure))) ∧
  Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Icc (-1) 1, x ∂logStepLaw p) atTop
    (𝓝 (-tTri * (32 * (3 * Real.pi - 7) / 9)))
/-- Lemma 10: step-law limits. -/ theorem lemma10 : Lemma10 := by sorry
/-- For every `c` there is a peeling by layers frozen below level `c`. -/
def LayersExist : Prop := ∀ c : ℝ, ∃ A : PeelingAlgorithm, A.IsLayersFrozenBelow c
/-- Peeling by layers exists. -/ theorem layersExist : LayersExist := by sorry
/-- **Equation (27)**: `B_r(T) = ℋ_{θ_r}(T)`, and `θ_r` is finite. The two … -/
def BallEqLayers : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers → ∀ (T : Triangulation) (r : ℕ), A.theta r T ≠ ⊤ ∧
    let h := A.exploreAt T (A.theta r T)
    let cycles : List (Set T.Dart) := h.holes.map fun c => {d | d ∈ c}
    h.faces = T.ballFaces r ∧ cycles.Nodup ∧ {c | c ∈ cycles} = T.ballCycles r
/-- Equation (27): balls and layers. -/ theorem ballEqLayers : BallEqLayers := by sorry
/-- **Proposition 11**, with the filtration `(ℱ_{θ_r})_{r ≥ 0}`. For the peeling by … -/
def Proposition11 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers → ∀ p, 1 ≤ p →
    ∃ (hθ : ∀ r, IsStoppingTime A.filtration (A.theta r)) (hmono : Monotone A.theta),
      Martingale (fun r => stoppedValue A.M (A.theta r)) (stoppedFiltration hθ hmono) (boltzmann p)
/-- Proposition 11: terminal holes. -/ theorem proposition11 : Proposition11 := by sorry
/-- **Lemma 14.** As `ε → 0`, uniformly in `p ≥ 1`, `p^{-3} 𝔼^{(p)}[∑` … -/
def Lemma14 : Prop := ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), (∫⁻ T,
        ENNReal.ofReal (((A (ε * p)).final T).holes.map fun c => cycleWeight c.length).sum
          ∂boltzmann p) / (p : ℝ≥0∞) ^ 3)
      (𝓝[>] 0) (𝓝 0)
/-- Lemma 14: terminal cycle weights. -/ theorem lemma14 : Lemma14 := by sorry
/-- **Proposition 15.** For every `δ > 0`, as `ε → 0`, uniformly in `p ≥ 1`, the … -/
def Proposition15 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal δ <
        ⨆ r, (∑' c : T.lostCycles ((A (ε * p)).final T) r, ((c : Set T.Dart).ncard : ℝ≥0∞) ^ 3) /
          (p : ℝ≥0∞) ^ 3})
      (𝓝[>] 0) (𝓝 0)
/-- Proposition 15: lost-cycle mass. -/ theorem proposition15 : Proposition15 := by sorry
/-- **Proposition 16.** The largest number of inner vertices in a hole filling, divided by `p²`, tends to zero in probability as `ε → 0`, uniformly in `p ≥ 1`. -/
def Proposition16 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal δ <
        ⨆ c ∈ ((A (ε * p)).final T).holes, (T.volumeInside c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 2})
      (𝓝[>] 0) (𝓝 0)
/-- Proposition 16 (maximum volume/p²). -/ theorem proposition16 : Proposition16 := by sorry
/-- **Theorem 2.** For every `δ > 0`, as `ε → 0`, uniformly in `p ≥ 1`, the … -/
def Theorem2 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal (δ * √p) ≤
        (T.hausdorffDist univ ((A (ε * p)).final T).vertices : ℝ≥0∞)})
      (𝓝[>] 0) (𝓝 0)
/-- Theorem 2 (Hausdorff distance) -/ theorem theorem2 : Theorem2 := by sorry
end Discrete
section Limit
theorem KappaFormula._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem PsiDrift._proof_3 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] KappaFormula._proof_1 PsiDrift._proof_3
universe u
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
/-- There are a probability space and independent processes `ξ u`, `u ∈ 𝕌`, with the … -/
def ExistsCellSystem : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Ulam → ℝ≥0 → ℝ),
    IsProbabilityMeasure μ ∧ IsDriving ξ μ
/-- Cell systems exist. -/ theorem existsCellSystem : ExistsCellSystem := by sorry
/-- The conventions of the definition of a cell system are never used: almost … -/
def CellRegularity : Prop := ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ᵐ ω ∂μ, ∀ u,
      0 < cell γ c (ξ ω) u 0 ∧ IsCadlag (cell γ c (ξ ω) u) ∧
      (∀ t, 0 ≤ drop (cell γ c (ξ ω) u) t) ∧
      (∃ T, 0 < T ∧ (∀ t < T, 0 < cell γ c (ξ ω) u t) ∧ (∀ t ≥ T, cell γ c (ξ ω) u t = 0) ∧
        drop (cell γ c (ξ ω) u) T = 0) ∧
      InjOn (drop (cell γ c (ξ ω) u)) {t | 0 < drop (cell γ c (ξ ω) u) t}
/-- Regularity of cell systems. -/ theorem cellRegularity : CellRegularity.{u} := by sorry
/-- The assertion of Section 4.1: for every `t ≥ 0`, almost surely, the family of … -/
def FixedTimeSummability : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ t : ℝ≥0, ∀ᵐ ω ∂μ, ∀ q ∈ Icc (2 : ℝ) 3,
      Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ q
/-- Cell summability. -/ theorem fixedTimeSummability : FixedTimeSummability.{u} := by sorry
/-- **Lemma 20**: almost surely, `sup_t ∑_{u ∉ 𝕌_k} 𝒳̄_u(t)³ → 0` as `k → ∞`. -/
def Lemma20 : Prop := ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ᵐ ω ∂μ,
      Tendsto (fun k => ⨆ t, ∑' u : ↥(ulamBlock k)ᶜ,
        ENNReal.ofReal (cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t ^ 3)) atTop (𝓝 0)
/-- Lemma 20: the deep-cell tail. -/ theorem lemma20 : Lemma20.{u} := by sorry
/-- **Corollary 3 of Bertoin**: the extinction time of `𝐗` is almost surely finite. -/
def FiniteExtinction : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      ∀ᵐ ω ∂μ, extinctionTime (1 / 2) 1 (ξ ω) < ⊤
/-- Finite extinction almost surely. -/ theorem finiteExtinction : FiniteExtinction.{u} := by sorry
end Limit
section Scaling
theorem Proposition9._proof_1 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
theorem Proposition9._proof_2 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
attribute [local instance] Proposition9._proof_1 Proposition9._proof_2
universe u v
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
/-- The first time `t` at which `f t ≤ a`, where `c t` is the time `t` in `[0, ∞]` … -/
noncomputable def entrance {ι : Type*} (a : ℝ) (f : ι → ℝ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (t : ι) (_ : f t ≤ a), c t
/-- `L` is, under `μ`, a Markov chain started from `p` with the transition … -/
def IsLargestCycleChain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (L : Ω → ℕ → ℕ) : Prop :=
  (∀ n, Measurable fun ω => L ω n) ∧ ∀ (n : ℕ) (x : ℕ → ℕ), x 0 = p →
    μ {ω | ∀ i ≤ n, L ω i = x i} = ENNReal.ofReal (∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)))
/-- **Proposition 9.** For each `p ≥ 1` let `L̃^{(p)}` be a Markov chain started … -/
def Proposition9 : Prop := ∀ (Ω : ℕ → Type u) [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (L : ∀ p, Ω p → ℕ → ℕ),
    (∀ p, IsLargestCycleChain (P p) p (L p)) →
  ∀ (Ω' : Type v) [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
    (ξ : Ω' → ℝ≥0 → ℝ), IsXi ξ μ →
    TendstoInLaw atTop P (fun p ω t => (L p ω ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) / p) μ
      fun ω t => cellXTilde (ξ ω) (2 * tTri * t)
/-- Proposition 9: the perimeter limit. -/ theorem proposition9 : Proposition9.{u, v} := by sorry
/-- For every `p` there is a Markov chain as in Proposition 9. -/
def ExistsLargestCycleChain : Prop :=
  ∀ p : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (L : Ω → ℕ → ℕ),
    IsProbabilityMeasure μ ∧ IsLargestCycleChain μ p L
/-- Cycle-chain existence. -/ theorem existsLargestCycleChain : ExistsLargestCycleChain := by sorry
/-- **Lemma 13.** Let `σ̃_ε^{(p)}` be the first time when `L̃^{(p)} ≤ εp`, and … -/
def Lemma13 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → ∀ ε : ℝ, 0 < ε →
    let σp (p : ℕ) (T : Triangulation) : ℝ≥0∞ :=
      entrance (ε * p) (fun n => ((A.cycle T [] n).length : ℝ)) fun n => n
    let Y (ω : Ω) (t : ℝ≥0) : ℝ := cellXTilde (ξ ω) (2 * tTri * t)
    let σ (ω : Ω) : ℝ≥0∞ := entrance ε (Y ω) fun t => t
    TendstoInLawJoint atTop boltzmann
      (fun p T t => let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
        (((A.cycle T [] n).length : ℝ) / p,
          ((A.minHeight T ⌊(min (n : ℝ≥0∞) (σp p T)).toReal⌋₊).toNat : ℝ) / √(p : ℝ)))
      (fun p T => σp p T / ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ))) μ
      (fun ω t => (Y ω t,
        (aTri : ℝ) * ∫ s in (0 : ℝ)..(min (t : ℝ≥0∞) (σ ω)).toReal, 1 / Y ω s.toNNReal)) σ
/-- Lemma 13: entrance-time convergence. -/ theorem lemma13 : Lemma13.{u} := by sorry
/-- **Proposition 12.** `t ↦ p^{-1} L^{(p)}(⌊√p t⌋)` converges in distribution to `t` … -/
def Proposition12 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → TendstoInLaw atTop boltzmann
      (fun p T t => (A.relativeSize T [] ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ fun ω => cellXBar (ξ ω)
/-- Proposition 12: Lamperti convergence. -/ theorem proposition12 : Proposition12.{u} := by sorry
/-- The daughter of rank `j = 0, 1, …` of a marked path `w`, whose step `k` is the … -/
noncomputable def rankedDaughter (w : ℕ → ℕ × ℕ) (j : ℕ) : ℕ :=
  sSup {m | 0 < m ∧ (j : ℕ∞) < {k | m ≤ (w k).2}.encard}
-- Only aligns auxiliary matcher names; it does not change the kernel definition.
set_option bootstrap.genMatcherCode false in
/-- The discrete cell system started from a cell of size `p`, with births marked. … -/
noncomputable def markedCell (p : ℕ) (D : Ulam → ℕ → ℕ → ℕ × ℕ) : Ulam → ℕ → ℕ × ℕ
  | [] => D [] p
  | j :: u => D (j :: u) (rankedDaughter (markedCell p D u) j)
/-- The paths `D u`, `u ∈ 𝕌`, are independent, and for every `m` the path `D u m` is … -/
structure IsMarkedDriving {Ω : Type*} [MeasurableSpace Ω] (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ)
    (μ : Measure Ω) : Prop where
  measurable : ∀ u m k, Measurable fun ω => D ω u m k
  indep : iIndepFun (fun u ω => D ω u) μ
  chain : ∀ (u : Ulam) (m n : ℕ) (x y : ℕ → ℕ), x 0 = m →
    μ {ω | (∀ i ≤ n, (D ω u m i).1 = x i) ∧ ∀ i < n, (D ω u m i).2 = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i))
/-- **Lemma 17**, with the births marked. Under `ℙ^{(p)}`, the perimeters of the … -/
def Lemma17 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers →
  (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ), IsMarkedDriving D μ →
    ∀ p, 1 ≤ p → ∀ (F : Finset Ulam) (n : ℕ) (w : Ulam → ℕ → ℕ × ℕ),
      boltzmann p {T | ∀ u ∈ F, ∀ k ≤ n, ((A.cycle T u k).length, A.daughterSize T u k) = w u k} =
        μ {ω | ∀ u ∈ F, ∀ k ≤ n, markedCell p (D ω) u k = w u k}) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop
      (fun p => (boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1))
      (fun p z u t => (A.sizeAtAge z.1 u (fun k => z.2 (u, k)) ((p : ℝ) ^ (3 / 2 : ℝ) * t) : ℝ) / p)
      (fun _ _ _ => ()) μ (fun ω => cell (3 / 2) (2 * tTri) (ξ ω)) fun _ _ => ()
/-- Lemma 17: marked driving paths. -/ theorem lemma17 : Lemma17.{u} := by sorry
/-- The discrete marked driving paths exist. -/
def ExistsMarkedDriving : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ),
    IsProbabilityMeasure μ ∧ IsMarkedDriving D μ
/-- Marked driving paths exist. -/ theorem existsMarkedDriving : ExistsMarkedDriving := by sorry
/-- **Corollary 18.** `((p^{-1} ℒ_u(√p ·), p^{-1/2} h_u) : u ∈ 𝕌)` converges in … -/
def Corollary18 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop boltzmann
      (fun p T u t => (A.relativeSize T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p)
      (fun p T u => (A.birthHeight T u : ℝ≥0∞) / ENNReal.ofReal √(p : ℝ)) μ
      (fun ω => cell (1 / 2) (2 * tTri / aTri) (ξ ω))
      fun ω => birthAge (1 / 2) (2 * tTri / aTri) (ξ ω)
/-- Corollary 18: cells and heights. -/ theorem corollary18 : Corollary18.{u} := by sorry
/-- **Corollary 19.** `(p^{-1} L_u(√p ·) : u ∈ 𝕌)` converges in distribution to … -/
def Corollary19 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop boltzmann
      (fun p T u t => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) (fun _ _ _ => ()) μ
      (fun ω => cellAt (1 / 2) (2 * tTri / aTri) (ξ ω)) fun _ _ => ()
/-- Corollary 19: cell processes. -/ theorem corollary19 : Corollary19.{u} := by sorry
/-- `𝔾(ε, p)`: the left-twigs `u` such that the first cycle of each ancestor of `u` … -/
def good (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation) : Set Ulam :=
  {u | ∀ v, v <:+ u → ε * p < (A.cycle T v 0).length}
/-- **Lemma 21.** `lim_{k → ∞} lim_{p → ∞} ℙ^{(p)}(𝔾(ε, p) ⊆ 𝕌_k) = 1`; the inner … -/
def Lemma21 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers → ∀ ε : ℝ, 0 < ε → ∃ l : ℕ → ℝ≥0∞,
    (∀ k, 1 ≤ k → Tendsto (fun p => boltzmann p {T | good A ε p T ⊆ ulamBlock k}) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 1)
/-- Lemma 21: good-labelled cells. -/ theorem lemma21 : Lemma21 := by sorry
/-- **Lemma 22.** `lim_{k → ∞} lim_{p → ∞} ℙ^{(p)}(sup_r ∑_{u ∉ 𝕌_k} p^{-3} L_u(r)³` … -/
def Lemma22 : Prop := ∀ A : PeelingAlgorithm, A.IsLayers → ∀ δ : ℝ, 0 < δ → ∃ l : ℕ → ℝ≥0∞,
    (∀ k, 1 ≤ k → Tendsto (fun p => boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)}) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 0)
/-- Lemma 22: the cell-size tail. -/ theorem lemma22 : Lemma22 := by sorry
/-- **Theorem 1.** Let `𝐋^{(p)}(r)` be the ranked sequence of the perimeters of the … -/
def Theorem1 : Prop := ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ 3) ∧
      TendstoInLaw atTop boltzmann
        (fun p T r => ranked fun c : T.ballCycles ⌊√(p : ℝ) * r⌋₊ => (c.1.ncard : ℝ) / p) μ
        fun ω r => growthFragmentation (1 / 2) 1 (ξ ω) (2 * tTri / aTri * r)
/-- Theorem 1: the growth-fragmentation limit. -/ theorem theorem1 : Theorem1.{u} := by sorry
/-- **Corollary 27.** The largest height of a vertex of `T^{(p)}`, divided by `√p` … -/
def Corollary27 : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ᵐ ω ∂μ, extinctionTime (1 / 2) 1 (ξ ω) < ⊤) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun p : ℕ => ∫ T, f (((⨆ x, T.height x : ℕ) : ℝ) / √(p : ℝ)) ∂boltzmann p) atTop
          (𝓝 (∫ ω, f (aTri / (2 * tTri) * (extinctionTime (1 / 2) 1 (ξ ω)).toReal) ∂μ))
/-- Corollary 27: the height limit. -/ theorem corollary27 : Corollary27.{u} := by sorry
end Scaling
section StageB
open Filter MeasureTheory Set Topology
open scoped ENNReal Classical
namespace PeelingD2
variable {T : RootedMap}
/-- A list of darts followed from `x` to `y`. -/
inductive Walk : T.Vertex → List T.Dart → T.Vertex → Prop
  | nil (x : T.Vertex) : Walk x [] x
  | cons (d : T.Dart) {l : List T.Dart} {y : T.Vertex} :
      Walk (T.target d) l y → Walk (T.origin d) (d :: l) y
/-- A nonempty closed walk whose darts start at distinct vertices. -/
structure SimpleCycle (c : List T.Dart) : Prop where
  nonempty : c ≠ []
  closed : ∃ x, Walk x c x
  distinct_origins : (c.map T.origin).Nodup
/-- The cycle `c` is simple and separates the faces inside it, which are all inner faces, from the
others. A cycle with both sides of an edge has no face inside it. -/
structure Encloses (T : RootedMap) (c : List T.Dart) : Prop where
  simple : SimpleCycle c
  external : T.externalFace ∉ T.inside c
  bound : ∀ d, (T.leftFace d ∈ T.inside c ∧ T.leftFace (T.edge d) ∉ T.inside c) ↔
    (d ∈ c ∧ T.edge d ∉ c)
  trivial : ∀ d ∈ c, T.edge d ∈ c → T.inside c = ∅
end PeelingD2
/-- Some vertex of the finite triangulation has at most `v` vertices within graph distance
`⌊r⌋₊`. -/
def smallBallEvent (r v : ℝ) : Set Triangulation :=
  {T | Finite T.Dart ∧ ∃ x : T.Vertex,
    (({y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}).ncard : ℝ) ≤ v}
/-- The Boltzmann law of the monogon conditioned on at least `n` inner vertices. -/
noncomputable def boltzmannMonogonAtLeast (n : ℕ) : Measure Triangulation :=
  ProbabilityTheory.cond (boltzmann 1)
    {T | Finite T.Dart ∧ T.perimeter = 1 ∧ n ≤ T.innerVertices}
theorem Proposition23._proof_1 : (3 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3
attribute [local instance] Proposition23._proof_1
/-- **Proposition 23.** Small balls in uniform sphere triangulations with `n` vertices, read in
the monogon representation. -/
def Proposition23 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ (n : ℕ) (_ : 3 ≤ n),
      uniformLaw (n - 1) 1 (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)))
      (𝓝[>] 0) (𝓝 0)
/-- Proposition 23: no small balls. -/ theorem proposition23 : Proposition23 := by sorry
/-- **Lemma 24.** The same under the monogon Boltzmann law with at least `n` inner vertices. -/
def Lemma24 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ n : ℕ,
      boltzmannMonogonAtLeast n (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)))
      (𝓝[>] 0) (𝓝 0)
/-- Lemma 24: no small balls, conditioned monogons. -/ theorem lemma24 : Lemma24 := by sorry
/-- **Lemma 25.** Coupling of the conditioned monogon with a Boltzmann `p`-gon filling an
enclosing cycle of perimeter `p`, on events of probability bounded below. -/
def Lemma25 : Prop :=
  ∃ E : ℕ → Set Triangulation,
    0 < liminf (fun p : ℕ => boltzmannMonogonAtLeast (p ^ 2) (E p)) atTop ∧
    ∀ᶠ p : ℕ in atTop,
      let μ := boltzmannMonogonAtLeast (p ^ 2)
      MeasurableSet (E p) ∧ 0 < μ (E p) ∧
        ∃ γ : Measure (Triangulation × Triangulation),
          IsProbabilityMeasure γ ∧
          γ.fst = ProbabilityTheory.cond μ (E p) ∧ γ.snd = boltzmann p ∧
          ∀ᵐ pair ∂γ, ∃ c : List pair.1.Dart,
            c.length = p ∧ PeelingD2.Encloses pair.1.toRootedMap c ∧ pair.1.IsFilling c pair.2
/-- Lemma 25: the coupling. -/ theorem lemma25 : Lemma25 := by sorry
/-- **Corollary 26.** No ball of radius `ε √p` with at most `δ p²` vertices in `T^{(p)}`. -/
def Corollary26 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p),
      boltzmann p (smallBallEvent (ε * √(p : ℝ)) (δ * (p : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 0)
/-- Corollary 26: no small balls in `T^{(p)}`. -/ theorem corollary26 : Corollary26 := by sorry
end StageB
end PlanarMapsGrowthFragmentations
