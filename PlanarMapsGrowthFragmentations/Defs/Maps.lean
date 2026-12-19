/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Triangulations with a simple boundary, Boltzmann laws, local limits

A rooted map, finite or infinite, is given by its darts (oriented edges), the involution which
reverses a dart, the permutation which turns around each vertex, and a root dart. The vertices, the
edges and the faces are the orbits of three permutations of the darts.

Orientation: `vertex d` is the dart that follows `d` clockwise around the origin of `d`. The face on
the left of `d` is then the orbit of `d` under `face = vertex ∘ edge`.

Random triangulations are random elements of the type `Triangulation`, whose σ-algebra does not
separate isomorphic triangulations.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations

/-! ## Rooted maps -/

/-- A rooted map, finite or infinite: connected, with finite vertex degrees. Loops and multiple
edges are allowed. -/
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

/-- The graph of `T`, without its loops and multiplicities, which do not change the distances. The
graph distance of `T` is `T.graph.dist`. -/
def graph : SimpleGraph T.Vertex :=
  SimpleGraph.fromRel fun x y => ∃ d : T.Dart, origin d = x ∧ target d = y

/-- `T` and `T'` agree up to distance `r` from the root: there is a bijection `f` between the darts
whose origin is at distance at most `r` from the origin of the root, which preserves the root, the
order around the vertices, and the pairs of darts that form an edge. -/
def AgreeUpTo (r : ℕ) (T T' : RootedMap) : Prop :=
  let near (T : RootedMap) : Set T.Dart := {d | T.graph.dist (origin T.root) (origin d) ≤ r}
  ∃ f : T.Dart → T'.Dart, BijOn f (near T) (near T') ∧ f T.root = T'.root ∧
    (∀ d ∈ near T, f (T.vertex d) = T'.vertex (f d)) ∧
    ∀ d ∈ near T, ∀ e ∈ near T, T.edge d = e ↔ T'.edge (f d) = f e

/-- A finite map is planar if `V + F = E + 2`. -/
def IsFinitePlanar : Prop :=
  Finite T.Dart ∧ Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2

/-- A map, finite or infinite, is planar if for every `r` it agrees up to distance `r` with a finite
planar map. For a finite map this is equivalent to `V + F = E + 2`. -/
def IsPlanar : Prop := ∀ r, ∃ T' : RootedMap, T'.IsFinitePlanar ∧ AgreeUpTo r T T'

/-- The external face: the face on the right of the root edge. -/
def externalFace : T.Face := leftFace (T.edge T.root)

/-- The length of the external face; `0` if it is infinite. -/
noncomputable def perimeter : ℕ := {d : T.Dart | leftFace d = T.externalFace}.ncard

/-- The boundary: the darts of the external face followed from the root, with the external face on
their right. -/
noncomputable def boundary : List T.Dart :=
  List.iterate (fun d => T.vertex.symm (T.edge d)) T.root T.perimeter

/-- The vertices of the boundary. -/
def boundaryVertices : Set T.Vertex := {x | ∃ d, origin d = x ∧ leftFace d = T.externalFace}

/-- The number of inner vertices, those that are not on the boundary; `0` if it is infinite. -/
noncomputable def innerVertices : ℕ := T.boundaryVerticesᶜ.ncard

/-- The height of a vertex: its distance to the boundary. -/
noncomputable def height (x : T.Vertex) : ℕ := ⨅ y : T.boundaryVertices, T.graph.dist x y

end RootedMap

/-! ## Triangulations with a simple boundary -/

/-- A triangulation, finite or infinite, with a simple boundary: a planar map whose external face is
finite with a simple boundary and whose other faces are triangles. It is a triangulation of the
`p`-gon if `perimeter = p`. The map with a single edge is a triangulation of the `2`-gon, the
trivial one. -/
structure Triangulation extends RootedMap where
  perimeter_pos : 0 < toRootedMap.perimeter
  simple : InjOn toRootedMap.origin {d | toRootedMap.leftFace d = toRootedMap.externalFace}
  triangle : ∀ d, toRootedMap.leftFace d ≠ toRootedMap.externalFace →
    {e | toRootedMap.leftFace e = toRootedMap.leftFace d}.ncard = 3
  planar : toRootedMap.IsPlanar

namespace Triangulation

/-- Two triangulations are isomorphic if there is a bijection between their darts which preserves
the root, the edges and the order around the vertices. -/
def Iso (T T' : Triangulation) : Prop :=
  ∃ f : T.Dart ≃ T'.Dart, f T.root = T'.root ∧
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

/-- The Borel σ-algebra of the local topology: it is generated by the events "the triangulation
agrees with `T₀` up to distance `r` from the root". -/
instance : MeasurableSpace Triangulation :=
  MeasurableSpace.generateFrom
    {S | ∃ (r : ℕ) (T₀ : Triangulation),
      S = {T | RootedMap.AgreeUpTo r T₀.toRootedMap T.toRootedMap}}

end Triangulation

open Triangulation

/-! ## Enumeration and random triangulations -/

/-- `𝒯_{n,p}`: the finite triangulations of the `p`-gon with `n` inner vertices, up to
isomorphism. -/
def triangulations (n p : ℕ) : Set (Quotient isoSetoid) :=
  Quotient.mk _ '' {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}

/-- The critical weight `1 / (12 √3)` of an inner vertex. -/
noncomputable def criticalWeight : ℝ := 1 / (12 * √3)

/-- The partition function `Z(p) = ∑_n (12 √3)^{-n} #𝒯_{n,p}`. -/
noncomputable def Z (p : ℕ) : ℝ := ∑' n, criticalWeight ^ n * (triangulations n p).ncard

/-- The constant `C(p) = 3^{p-2} p (2p)! / (4 √(2π) (p!)²)` in
`#𝒯_{n,p} ∼ C(p) (12 √3)^n n^{-5/2}`. -/
noncomputable def C (p : ℕ) : ℝ :=
  3 ^ ((p : ℤ) - 2) * p * (2 * p).factorial / (4 * √(2 * Real.pi) * (p.factorial : ℝ) ^ 2)

/-- The measure which gives mass `1` to each isomorphism class of `𝒯_{n,p}`. -/
noncomputable def countingLaw (n p : ℕ) : Measure Triangulation :=
  Measure.sum fun t : triangulations n p => Measure.dirac (Quotient.out (t : Quotient isoSetoid))

/-- The law of `T_n^{(p)}`, uniform on `𝒯_{n,p}`. -/
noncomputable def uniformLaw (n p : ℕ) : Measure Triangulation :=
  ((triangulations n p).ncard : ℝ≥0∞)⁻¹ • countingLaw n p

/-- The Boltzmann law `ℙ^{(p)}`: each finite triangulation of the `p`-gon with `n` inner vertices
has mass `(12 √3)^{-n} / Z(p)`. -/
noncomputable def boltzmann (p : ℕ) : Measure Triangulation :=
  Measure.sum fun n => ENNReal.ofReal (criticalWeight ^ n / Z p) • countingLaw n p

/-- `μ` is the law `ℙ_∞^{(p)}` of the UIPT of the `p`-gon: the limit in distribution of
`T_n^{(p)}` for the local topology. The balls take countably many values, so this is the convergence
of the probability of each value of each ball. -/
def IsUIPT (p : ℕ) (μ : Measure Triangulation) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (r : ℕ) (T₀ : Triangulation),
    let S := {T : Triangulation | RootedMap.AgreeUpTo r T₀.toRootedMap T.toRootedMap}
    Tendsto (fun n => uniformLaw n p S) atTop (𝓝 (μ S))

end PlanarMapsGrowthFragmentations
