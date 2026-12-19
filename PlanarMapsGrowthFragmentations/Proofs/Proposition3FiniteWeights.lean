/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteLists

/-!
# Updating the weight in Proposition 3 at each peeling event
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles

theorem Z_pos {q : ℕ} (hq : 0 < q) : 0 < Z q :=
  BoltzmannProbability.Z_pos partitionFunction hq

private theorem close_perimeter {T : RootedMap} {c : List T.Dart} {d : T.Dart}
    (hd : d ∈ c) (h : after d c = [T.edge d]) : c.length = 2 := by
  rw [← List.length_rotate (n := c.idxOf d), ← cons_after hd, h]
  rfl

/-- The selected perimeter supports the event actually observed in that hole. -/
theorem event_admissible {T : RootedMap} {c : List T.Dart} {d : T.Dart} (hd : d ∈ c) :
    match event d (after d c) with
    | .close => c.length = 2
    | .grow => True
    | .split j => j < c.length := by
  have hl : (d :: after d c).length = c.length := by rw [cons_after hd, List.length_rotate]
  cases he : event d (after d c) with
  | grow => trivial
  | close =>
    apply close_perimeter hd
    by_contra hn
    simp [event, hn] at he
    split at he <;> contradiction
  | split j => exact hl ▸ event_split_lt he

theorem eventWeight_nonneg {q : ℕ} (hq : 0 < q) {E : Event}
    (hE : match E with | .close => q = 2 | .grow => True | .split j => j < q) :
    0 ≤ eventWeight q E := by
  have hZ := Z_pos hq
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  cases E with
  | close => have := Z_pos (q := 2) (by decide); unfold eventWeight bClose; positivity
  | grow => have := Z_pos (q := q + 1) (by omega); unfold eventWeight bNew; positivity
  | split j =>
    have := Z_pos (q := j + 1) (by omega)
    have := Z_pos (q := q - j) (Nat.sub_pos_of_lt hE)
    unfold eventWeight bSplit
    positivity

private theorem growth_vertex_new (hR : ReachableRegions) {T : Triangulation}
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) {c : List T.Dart} {d : T.Dart}
    (hc : c ∈ H.holes) (hd : d ∈ c) (he : event d (after d c) = .grow) :
    T.origin (T.face (T.face d)) ∉ H.vertices := by
  obtain ⟨R, hr⟩ := hR T H hH
  have hv := valid_of_reachable hH
  have hn : after d c ≠ [T.edge d] := by
    intro h
    simp [event, h] at he
  have hnot : ¬∃ e ∈ c, T.origin e = T.origin (T.face (T.face d)) := by
    intro ⟨e, hm, heq⟩
    have hh := (mem_cons_after_iff hd).mpr hm
    have hy : ∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d)) :=
      ⟨e, hh, heq⟩
    rw [event, ite_eq_right hn, ite_eq_left hy] at he
    contradiction
  have hds : d ∉ H.sides := fun hs => hn ((hr.close_iff_side hv hc hd).mpr hs)
  have hec : T.edge d ∉ c := fun hm =>
    hds (by simpa only [T.edge_edge] using hv.right_side c hc (T.edge d) hm)
  have hi := hr.encloses hv.external hc
  have hb : T.leftFace (T.face (T.face d)) ∈ T.inside c := by
    simpa only [leftFace_face] using leftFace_mem_inside hd hec
  rintro ⟨a, ha, heq⟩
  have ha' := hi.leftFace_mem_of_insideVertices (e := a)
    (show T.origin a ∈ insideVertices T.toRootedMap c from
      ⟨⟨_, hb, heq.symm⟩, fun ⟨e, hm, h⟩ => hnot ⟨e, hm, h.trans heq⟩⟩)
  rw [hr.inside_eq hv.external hc] at ha'
  exact ((hr.cover _).mpr ⟨c, hc, ha'⟩) ha

/-- The Boltzmann weight of a state is multiplied by the probability of its peeling event. -/
theorem boltzmannWeight_peel (hR : ReachableRegions) (p : ℕ)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart} (hh : H.holes = L ++ c :: R)
    {d : T.Dart} (hd : d ∈ c) :
    boltzmannWeight p (H.peel d) =
      eventWeight c.length (event d (after d c)) * boltzmannWeight p H := by
  obtain ⟨F, hF⟩ := hR T H hH
  have hc : c ∈ H.holes := hh ▸ List.mem_append_right _ List.mem_cons_self
  have hp := peel_holes_append hF hh hd
  have hl := replacement_perimeters _ hd _ rfl
  have hZ := (Z_pos (q := c.length) (List.length_pos_of_mem hd)).ne'
  simp only [boltzmannWeight, hp, hh, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons]
  have hmap : (peelHole d (after d c)).map (fun c => Z c.length) =
      (replacementPerimeters c.length (event d (after d c))).map Z := by
    rw [← hl, List.map_map]
    rfl
  rw [hmap]
  cases hE : event d (after d c) with
  | close =>
    have hclose : after d c = [T.edge d] := by
      by_contra hn
      simp [event, hn] at hE
      split at hE <;> contradiction
    rw [innerVertices_close (valid_of_reachable hH) hc hd hclose]
    have hq := close_perimeter hd hclose
    have hZ₂ := (Z_pos (q := 2) (by decide)).ne'
    simp only [replacementPerimeters, eventWeight, bClose, List.map_nil, List.prod_nil, hq]
    field_simp
  | grow =>
    rw [innerVertices_new hH hc hd (growth_vertex_new hR hH hc hd hE)]
    simp only [replacementPerimeters, eventWeight, bNew, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_succ]
    field_simp
  | split j =>
    have hs : ∃ e ∈ c, T.origin e = T.origin (T.face (T.face d)) := by
      have hh' : ∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d)) := by
        by_contra hn
        unfold event at hE
        split at hE
        · contradiction
        · contradiction
      obtain ⟨e, hm, he⟩ := hh'
      exact ⟨e, (mem_cons_after_iff hd).mp hm, he⟩
    rw [innerVertices_split (valid_of_reachable hH) hc hd hs]
    simp only [replacementPerimeters, eventWeight, bSplit, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    field_simp

end Proposition3Finite
end PlanarMapsGrowthFragmentations
