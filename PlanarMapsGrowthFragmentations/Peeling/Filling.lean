/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingGlue
public import PlanarMapsGrowthFragmentations.Peeling.FillingPlanar
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume

/-!
# The triangulations that fill the holes

The deterministic part of Proposition 3, for the reachable states. The existence of the regions of
the holes, `ReachableRegions`, is a hypothesis.

* `exists_filling_unique`: each hole has a filling, unique up to isomorphism;
* `event_peel_filling`, `forall₂_fillings_peel`: one step of peeling, seen in the filling;
* `iso_of_same_of_fillings`: the state and its fillings determine the triangulation.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T t : Triangulation} {h : WithHoles T.toRootedMap}

/-- **The filling of a hole** exists and is unique up to isomorphism. Its perimeter is the length of
the hole, its number of inner vertices is the volume inside the hole, and it is finite if the
triangulation is finite. -/
theorem exists_filling_unique (hR : ReachableRegions) (hh : h.Reachable) {c : List T.Dart}
    (hc : c ∈ h.holes) :
    ∃ t : Triangulation, T.IsFilling c t ∧ t.perimeter = c.length ∧
      T.volumeInside c = t.innerVertices ∧ (Finite T.Dart → Finite t.Dart) ∧
      ∀ t', T.IsFilling c t' ↔ t.Iso t' := by
  obtain ⟨R, hr⟩ := hR T h hh
  have hE := hr.encloses (valid_of_reachable hh).external hc
  obtain ⟨t, ht, hp, hf⟩ := hE.exists_filling
  exact ⟨t, ht, hp, volumeInside_eq hE ht, hf, fun _ => isFilling_iff_iso ht⟩

/-- The events at the darts of index `k` of a hole and of the boundary of its filling are the
same. -/
theorem event_peel_filling (hR : ReachableRegions) (hh : h.Reachable) {c : List T.Dart}
    (hc : c ∈ h.holes) (ht : T.IsFilling c t) {k : ℕ} (hk : k < c.length)
    (hk' : k < t.boundary.length) :
    event c[k] (after c[k] c) = event t.boundary[k] (after t.boundary[k] t.boundary) := by
  obtain ⟨R, hr⟩ := hR T h hh
  obtain ⟨G, hG⟩ := isFilling_iff.mp ht
  have hd : G t.boundary[k] = c[k] := by rw [getElem_boundary, hG.contour_apply hk]
  rw [← hd]
  exact (hG.peelHole_eq (hr.encloses (valid_of_reachable hh).external hc)
    (List.getElem_mem hk')).1

/-- **The fillings after one step of peeling.** Let `ts ++ t :: us` be the fillings of the holes of
`h`, with `t` filling `c`, and let `e` be the boundary dart of `t` which has the index `k` of the
peeled dart `c[k]`. The fillings of the holes of the new state are obtained by replacing `t` by the
fillings of the new holes of `t` peeled at `e`, and all of them are of this form. -/
theorem forall₂_fillings_peel (hR : ReachableRegions) (hh : h.Reachable)
    {p q : List (List T.Dart)} {c : List T.Dart} (hc : h.holes = p ++ c :: q)
    {ts us : List Triangulation} (hp : List.Forall₂ T.IsFilling p ts) (ht : T.IsFilling c t)
    (hq : List.Forall₂ T.IsFilling q us) {k : ℕ} (hk : k < c.length)
    (hk' : k < t.boundary.length) (ss : List Triangulation) :
    List.Forall₂ t.IsFilling ((start t.toRootedMap).peel t.boundary[k]).holes ss ↔
      List.Forall₂ T.IsFilling (h.peel c[k]).holes (ts ++ ss ++ us) := by
  obtain ⟨G, hG, -, hpeel⟩ := exists_peel_filling hR hh hc ht
  have hd : G t.boundary[k] = c[k] := by rw [getElem_boundary, hG.contour_apply hk]
  obtain ⟨-, hholes, hfill⟩ := hpeel _ (List.getElem_mem hk')
  rw [hd] at hholes
  rw [hholes]
  generalize ((start t.toRootedMap).peel t.boundary[k]).holes = l at hfill ⊢
  have key : List.Forall₂ t.IsFilling l ss ↔
      List.Forall₂ T.IsFilling (l.map (List.map G)) ss := by
    rw [List.forall₂_map_left_iff]
    constructor
    · intro hs
      induction hs with
      | nil => exact .nil
      | cons hb _ ih =>
        exact .cons ((hfill _ List.mem_cons_self _).mpr hb)
          (ih fun b hb => hfill b (List.mem_cons_of_mem _ hb))
    · intro hs
      induction hs with
      | nil => exact .nil
      | cons hb _ ih =>
        exact .cons ((hfill _ List.mem_cons_self _).mp hb)
          (ih fun b hb => hfill b (List.mem_cons_of_mem _ hb))
  rw [key]
  constructor
  · exact fun hs => List.rel_append (List.rel_append hp hs) hq
  · intro hs
    have h₁ := List.forall₂_iff_get.mp hs
    have hl : (l.map (List.map G)).length = ss.length := by
      have := h₁.1
      simp only [List.length_append, hp.length_eq, hq.length_eq] at this
      omega
    have h₂ := List.forall₂_take p.length hs
    have h₃ := List.forall₂_drop p.length hs
    rw [List.append_assoc, List.append_assoc, List.drop_left, hp.length_eq, List.drop_left] at h₃
    have h₄ := List.forall₂_take (l.map (List.map G)).length h₃
    rwa [List.take_left, hl, List.take_left] at h₄

/-- **A triangulation is determined by a state and the fillings of its holes.** -/
theorem iso_of_same_of_fillings (hR : ReachableRegions) (hh : h.Reachable) {T' : Triangulation}
    {h' : WithHoles T'.toRootedMap} (hh' : h'.Reachable) (hs : h.Same h')
    (hfill : ∀ (i : ℕ) (c : List T.Dart) (c' : List T'.Dart), h.holes[i]? = some c →
      h'.holes[i]? = some c' → ∃ t t', T.IsFilling c t ∧ T'.IsFilling c' t' ∧ t.Iso t') :
    T.Iso T' := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨R, hr⟩ := hR T h hh
  obtain ⟨R', hr'⟩ := hR T' h' hh'
  exact iso_of_isIso_of_fillings hf (valid_of_reachable hh) (valid_of_reachable hh') hr hr' hfill

end PeelingD2
end PlanarMapsGrowthFragmentations
