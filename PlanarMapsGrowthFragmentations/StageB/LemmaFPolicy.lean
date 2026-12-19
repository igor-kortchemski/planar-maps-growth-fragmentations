/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Finset.Max
public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# The continuing-hole policy for the active exploration

Labels are stored in the order of the distinguished contour. Selections and relabeling
use only this list and the observed ordered split parameter.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- An inactive vertex or a vertex with distance certificate `depth` or `depth + 1`. -/
inductive Label
  | inactive
  | low
  | high
  deriving DecidableEq

/-- Both low and high vertices are active. -/
def Label.active (l : Label) : Bool := l != .inactive

/-- The selected hole, current layer and boundary labels. -/
structure IntervalState where
  hole : ℕ
  depth : ℕ
  labels : List Label

/-- The offsets at which the peeled edge has a low endpoint. -/
def lowEdges (labels : List Label) : Finset ℕ :=
  (Finset.range labels.length).filter fun j =>
    labels[j]? = some .low ∨ labels[(j + 1) % labels.length]? = some .low

/-- The smaller of the two runs of active vertices starting at the endpoints and
heading away from the peeled edge. The runs are counted on the finite cycle. -/
def edgeCentrality (labels : List Label) (j : ℕ) : ℕ :=
  let forward := labels.rotate (j + 1)
  min (forward.takeWhile Label.active).length
    (forward.reverse.takeWhile Label.active).length

/-- The offset of a most central eligible edge. -/
noncomputable def chooseLowEdge (labels : List Label) : Option ℕ :=
  if h : (lowEdges labels).Nonempty then
    some (Finset.exists_max_image (lowEdges labels) (edgeCentrality labels) h).choose
  else none

/-- The chosen offset is eligible and has maximal centrality among eligible edges. -/
theorem chooseLowEdge_spec {labels : List Label} {j : ℕ}
    (h : chooseLowEdge labels = some j) :
    j ∈ lowEdges labels ∧ ∀ k ∈ lowEdges labels,
      edgeCentrality labels k ≤ edgeCentrality labels j := by
  unfold chooseLowEdge at h
  split at h
  · rename_i hn
    obtain rfl := Option.some.inj h
    exact (Finset.exists_max_image _ _ hn).choose_spec
  · contradiction

/-- If an edge has a low endpoint, the policy can choose an edge. -/
theorem chooseLowEdge_isSome {labels : List Label} (h : (lowEdges labels).Nonempty) :
    (chooseLowEdge labels).isSome := by
  simp [chooseLowEdge, h]

/-- At the end of a layer the retained high labels become the next layer's low labels. -/
def finishLayer (s : IntervalState) : IntervalState :=
  if .low ∈ s.labels then s else
    { s with
      depth := s.depth + 1
      labels := s.labels.map fun x => if x = .high then .low else x }

/-- If every retained label is inactive, activate the third vertex of the peeled face. -/
def retainOrActivate (labels : List Label) (third : ℕ) : List Label :=
  if labels.any Label.active then labels else labels.set third .high

/-- Update from the oriented event. Creation inserts a high label. At a split we keep
the larger child, with the first child chosen at equality. -/
def IntervalState.advance (s : IntervalState) (position : Position)
    (event : Event) : IntervalState :=
  match s.labels.rotate position.2 with
  | [] => s
  | head :: tail =>
    match event with
    | .close => {s with labels := []}
    | .grow => finishLayer {s with labels := head :: .high :: tail}
    | .split j =>
      let remaining := tail.drop j
      if remaining.length ≤ j then
        finishLayer { s with
          labels := retainOrActivate (remaining.headD head :: tail.take j) 0 }
      else
        finishLayer { s with
          hole := s.hole + 1
          labels := retainOrActivate (head :: remaining) 1 }

/-- The continuing-hole part of the trial, starting at an indexed boundary vertex. -/
noncomputable def intervalPolicy (i : ℕ) : Policy IntervalState where
  initial p :=
    ⟨0, 0, (List.replicate p Label.inactive).set i .low⟩
  choose s _ := (chooseLowEdge s.labels).map fun j => (s.hole, j)
  update s _ position event := s.advance position event

/-- A nonempty low set gives an eligible edge without inspecting the filling. -/
theorem lowEdges_nonempty {labels : List Label} (h : Label.low ∈ labels) :
    (lowEdges labels).Nonempty := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, Or.inl ?_⟩⟩
  rwa [List.getElem?_eq_getElem hj, Option.some_inj]

/-- Relabeling for a new layer changes neither the contour length nor the active count. -/
theorem finishLayer_counts (s : IntervalState) :
    (finishLayer s).labels.length = s.labels.length ∧
      (finishLayer s).labels.countP Label.active = s.labels.countP Label.active := by
  by_cases h : Label.low ∈ s.labels
  · simp [finishLayer, h]
  · have he (x : Label) : Label.active (if x = .high then .low else x) = Label.active x := by
      cases x <;> rfl
    simp [finishLayer, h, List.countP_map, Function.comp_def, he]

/-- The fallback replaces at most one label. It introduces no low label and at most
one high label during the layer. -/
theorem retainOrActivate_counts (labels : List Label) {j : ℕ} (hj : j < labels.length) :
    (retainOrActivate labels j).count .low ≤ labels.count .low ∧
      (retainOrActivate labels j).count .high ≤ labels.count .high + 1 := by
  unfold retainOrActivate
  split
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · rw [List.count_set hj, List.count_set hj]
    simp

end LemmaF
end PlanarMapsGrowthFragmentations
