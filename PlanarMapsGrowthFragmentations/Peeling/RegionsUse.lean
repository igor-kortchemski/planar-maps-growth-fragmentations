/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RegionsExist
public import PlanarMapsGrowthFragmentations.Peeling.Termination

/-!
# Consequences of the regions of the holes

Regions determine trivial holes, the uniqueness of incident holes, and termination of every
peeling algorithm on a finite triangulation.
-/

@[expose] public section

open Set
open scoped Classical
namespace PlanarMapsGrowthFragmentations.PeelingD2
variable {T : RootedMap}
/-- A revealed dart of a hole belongs to a trivial two-dart hole. -/
theorem IsRegions.after_eq_of_mem_side {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c : List T.Dart} (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) (hs : d ∈ h.sides) :
    WithHoles.after d c = [T.edge d] := by
  have he : T.edge d ∈ c := by
    by_contra hn
    have hr := (hR.bound c hc d).mpr ⟨hd, hn⟩
    have hs' : T.leftFace d ∉ R c := by
      intro hm
      exact ((hR.cover _).mpr ⟨c, hc, hm⟩) hs
    exact hs' hr.1
  have hp := K6Regions.rotate_eq_pair (hR.simple c hc) hd he
  have hc' := cons_after hd
  rw [hp] at hc'
  exact (List.cons.inj hc').2
/-- A hole dart not followed by its opposite has its left face in its hole's region. -/
theorem IsRegions.leftFace_mem_region {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart}
    (hd : d ∈ c) (he : T.edge d ∉ c) : T.leftFace d ∈ R c :=
  ((hR.bound c hc d).mpr ⟨hd, he⟩).1

private theorem pairwise_disjoint_eq {α : Type} {l : List (List α)}
    (hp : l.Pairwise List.Disjoint) {a b : List α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : ¬a.Disjoint b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hp
    by_cases hax : a = x
    · subst a
      by_cases hbx : b = x
      · subst b
        rfl
      · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left hbx
        exact False.elim (hab (hp.1 b hb'))
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left hax
      by_cases hbx : b = x
      · subst b
        exact False.elim (hab (hp.1 a ha').symm)
      · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left hbx
        exact ih hp.2 ha' hb'
/-- Two holes sharing a dart are equal. -/
theorem IsRegions.eq_of_mem_of_mem {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c c' : List T.Dart} (hc : c ∈ h.holes)
    (hc' : c' ∈ h.holes) {d : T.Dart} (hd : d ∈ c) (hd' : d ∈ c') : c = c' :=
  pairwise_disjoint_eq hR.darts_disjoint hc hc' (fun hn => List.disjoint_left.mp hn hd hd')

/-- A hole dart either closes a trivial hole, or has its left face in the region. -/
theorem IsRegions.side_trivial_or_region {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart}
    (hd : d ∈ c) : d ∈ h.sides → WithHoles.after d c = [T.edge d] :=
  hR.after_eq_of_mem_side hc hd

/-- If exactly one orientation of an edge is revealed, the other lies in a unique hole. -/
theorem IsRegions.exists_unique_hole {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) (hv : Valid h) {d : T.Dart} (he : T.edge d ∈ h.sides)
    (hd : d ∉ h.sides) : ∃! c, c ∈ h.holes ∧ d ∈ c := by
  obtain ⟨c, hc, hd⟩ := hv.frontier d he hd
  exact ⟨c, ⟨hc, hd⟩, fun q hq => hR.eq_of_mem_of_mem hq.1 hc hq.2 hd⟩

/-- If an unrevealed dart lies in a reachable hole, its left face belongs to that hole's region. -/
theorem IsRegions.leftFace_mem_region_of_not_side {T₀ : Triangulation}
    {h : WithHoles T₀.toRootedMap} {R : List T₀.Dart → Set T₀.Face}
    (hR : IsRegions h R) (hv : Valid h) {c : List T₀.Dart} (hc : c ∈ h.holes)
    {d : T₀.Dart} (hd : d ∈ c) (hs : d ∉ h.sides) : T₀.leftFace d ∈ R c := by
  apply hR.leftFace_mem_region hc hd
  intro he
  apply hs
  have hs' := hv.right_side c hc (T₀.edge d) he
  simpa only [T₀.edge_edge] using hs'

/-- The hole characterization needed for simplicity and termination. -/
theorem IsRegions.side_trivial_or_leftFace_mem_region {T₀ : Triangulation}
    {h : WithHoles T₀.toRootedMap} {R : List T₀.Dart → Set T₀.Face}
    (hh : h.Reachable) (hR : IsRegions h R) {c : List T₀.Dart}
    (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c) :
    (d ∈ h.sides → WithHoles.after d c = [T₀.edge d]) ∧
      (d ∉ h.sides → T₀.leftFace d ∈ R c) :=
  ⟨hR.after_eq_of_mem_side hc hd,
    hR.leftFace_mem_region_of_not_side (valid_of_reachable hh) hc hd⟩

/-- Region existence supplies the triviality hypothesis in the finite termination theorem. -/
theorem stopTime_lt_top_of_exists_regions {T₀ : Triangulation} [Finite T₀.Dart]
    (A : PeelingAlgorithm)
    (hregions : ∀ {h : WithHoles T₀.toRootedMap}, h.Reachable → ∃ R, IsRegions h R) :
    A.stopTime T₀ < ⊤ := by
  apply stopTime_lt_top_of_trivial A
  intro h hh c hc d hd hs
  obtain ⟨R, hR⟩ := hregions hh
  exact hR.after_eq_of_mem_side hc hd hs

end PlanarMapsGrowthFragmentations.PeelingD2
