/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RegionsExistC

/-!
# Event G for the regions

This module isolates the combinatorial fact that the peeled dart and its opposite occur in no
new hole. The potential argument for a split hole remains to be completed.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open K6Regions

variable {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap}
variable {R : List T₀.Dart → Set T₀.Face}

private theorem hole_side_after (hR : IsRegions h R) {c : List T₀.Dart}
    (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c) (hs : d ∈ h.sides) :
    WithHoles.after d c = [T₀.edge d] := by
  have he : T₀.edge d ∈ c := by
    by_contra hn
    have hr := (hR.bound c hc d).mpr ⟨hd, hn⟩
    exact ((hR.cover _).mpr ⟨c, hc, hr.1⟩) hs
  exact K6Regions.after_eq_pair (hR.simple c hc) hd he

private theorem nonclose_data (hR : IsRegions h R) (_hv : Valid h)
    {c : List T₀.Dart} (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c)
    (hne : WithHoles.after d c ≠ [T₀.edge d]) :
    d ∉ h.sides ∧ T₀.face d ∉ h.sides ∧ T₀.face (T₀.face d) ∉ h.sides ∧
      T₀.leftFace d ∈ R c ∧ T₀.edge d ∉ c := by
  have hda : d ∉ h.sides := fun hs => hne (hole_side_after hR hc hd hs)
  have has : T₀.face d ∉ h.sides := fun hs => hda (face_mem_sides.mp hs)
  have hbs : T₀.face (T₀.face d) ∉ h.sides := fun hs => has (face_mem_sides.mp hs)
  have hedge : T₀.edge d ∉ c := by
    intro he
    exact hne (K6Regions.after_eq_pair (hR.simple c hc) hd he)
  exact ⟨hda, has, hbs, ((hR.bound c hc d).mpr ⟨hd, hedge⟩).1, hedge⟩

theorem K6Regions.peeled_dart_absent (hR : IsRegions h R) (hv : Valid h)
    {c : List T₀.Dart} (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c)
    (hne : WithHoles.after d c ≠ [T₀.edge d]) {q : List T₀.Dart}
    (hq : q ∈ (h.peel d).holes) : d ∉ q ∧ T₀.edge d ∉ q := by
  obtain ⟨hda, has, hbs, _hf, hedge⟩ := nonclose_data hR hv hc hd hne
  have hext : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hda
    change T₀.leftFace d ∈ h.faces
    rw [he]
    exact hv.external
  have hdn := triangle_nodup T₀ d hext
  let a := T₀.face d
  let b := T₀.face a
  have hdn' : [d, a, b].Nodup := by simpa [a, b] using hdn
  have hda' : d ≠ a := fun h => (List.nodup_cons.mp hdn').1 (by simp [h])
  have hdb' : d ≠ b := fun h => (List.nodup_cons.mp hdn').1 (by simp [h])
  have hs : SimpleCycle (d :: WithHoles.after d c) := (hR.simple c hc).rotate_at hd
  obtain ⟨q₀, hq₀, hq'⟩ := List.mem_flatMap.mp hq
  by_cases hdq : d ∈ q₀
  · rw [ite_eq_left hdq] at hq'
    have hqe : q₀ = c := K6Regions.hole_eq_of_shared hR hq₀ hc hdq hd
    subst q₀
    constructor
    · intro hdm
      have hm := List.mem_flatten.mpr ⟨q, hq', hdm⟩
      rcases (K6Regions.mem_peelHole_iff hne).mp hm with hm | hm | hm
      · have ha' : T₀.face d = T₀.edge d := by
          apply T₀.edge.injective
          rw [T₀.edge_edge]
          exact hm.symm
        exact has (ha'.symm ▸ hv.right_side c hc d hd)
      · have hb' : T₀.face (T₀.face d) = T₀.edge d := by
          apply T₀.edge.injective
          rw [T₀.edge_edge]
          exact hm.symm
        exact hbs (hb'.symm ▸ hv.right_side c hc d hd)
      · exact (List.nodup_cons.mp hs.nodup).1 hm
    · intro hdm
      have hm := List.mem_flatten.mpr ⟨q, hq', hdm⟩
      rcases (K6Regions.mem_peelHole_iff hne).mp hm with hm | hm | hm
      · have ha' : d = T₀.face d := T₀.edge.injective hm
        exact (hda' ha').elim
      · have hb' : d = T₀.face (T₀.face d) := T₀.edge.injective hm
        exact (hdb' hb').elim
      · exact hedge ((K6Regions.mem_cons_after hd).mp (List.mem_cons_of_mem _ hm))
  · rw [ite_eq_right hdq, List.mem_singleton] at hq'
    subst q
    constructor
    · exact hdq
    · intro he
      have hs' := hv.right_side q₀ hq₀ _ he
      exact hda (by simpa only [T₀.edge_edge] using hs')

end PeelingD2
end PlanarMapsGrowthFragmentations
