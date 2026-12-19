/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# Isomorphisms of peeling states

The isomorphism of two states is a bijection of revealed sides. The frozen representation
extends the bijection to a function on all ambient darts.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T U W : RootedMap} {h : WithHoles T} {j : WithHoles U} {k : WithHoles W}
open WithHoles

/-- The ordered list of hole perimeters is preserved by an isomorphism. -/
theorem same_perimeters (hf : h.Same j) :
    h.holes.map List.length = j.holes.map List.length := by
  obtain ⟨f, hf⟩ := hf
  rw [hf.holes, List.map_map]
  simp [Function.comp_def]

/-- The number of holes is preserved by an isomorphism. -/
theorem same_hole_count (hf : h.Same j) : h.holes.length = j.holes.length := by
  simpa only [List.length_map] using congrArg List.length (same_perimeters hf)

private theorem across_edge (f : T.Dart → U.Dart) (d : T.Dart) :
    across f (T.edge d) = U.edge (f d) := by
  simp [across, T.edge_edge]

private theorem across_comp (f : T.Dart → U.Dart) (g : U.Dart → W.Dart) :
    across (g ∘ f) = across g ∘ across f := by
  funext d
  simp [across, U.edge_edge]

private theorem across_mem_holes {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    (∃ c ∈ j.holes, across f d ∈ c) ↔ ∃ c ∈ h.holes, d ∈ c := by
  rw [hf.holes]
  constructor
  · intro ⟨_, hc, hd'⟩
    obtain ⟨c, hcm, heq⟩ := List.mem_map.mp hc
    rw [← heq] at hd'
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hd'
    have hde : e = d := T.edge.injective
      (hf.bijOn.injOn (hv.right_side _ hcm _ he) hd (U.edge.injective heq))
    exact ⟨c, hcm, hde ▸ he⟩
  · intro ⟨c, hc, hd'⟩
    exact ⟨_, List.mem_map_of_mem hc, List.mem_map_of_mem hd'⟩

/-- The identity on revealed sides is an isomorphism. -/
theorem same_refl (h : WithHoles T) : h.Same h := by
  refine ⟨id, Set.bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  have he : across (id : T.Dart → T.Dart) = id := funext (fun d => T.edge_edge d)
  simp [he]

/-- Composing isomorphisms preserves the glued edges and the marked holes. -/
theorem same_trans (hv : Valid h) (hf : h.Same j) (hg : j.Same k) :
    h.Same k := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  refine ⟨g ∘ f, hg.bijOn.comp hf.bijOn, ?_, ?_, ?_, ?_⟩
  · exact (congrArg g hf.root).trans hg.root
  · intro d hd
    exact (congrArg g (hf.face d hd)).trans (hg.face _ (hf.bijOn.mapsTo hd))
  · intro d hd hn
    have hh : ∀ c ∈ j.holes, U.edge (f d) ∉ c := by
      intro c hc hdc
      obtain ⟨q, hq, hdq⟩ := (across_mem_holes hf hv (by rwa [T.edge_edge])).mp
        ⟨c, hc, across_edge f d ▸ hdc⟩
      exact hn q hq hdq
    exact (congrArg g (hf.edge d hd hn)).trans (hg.edge _ (hf.bijOn.mapsTo hd) hh)
  · rw [hg.holes, hf.holes, across_comp, List.map_map]
    simp [Function.comp_def, List.map_map]

/-- Inverting the bijection of revealed sides gives the reverse isomorphism. -/
theorem same_symm (hv : Valid h) (hj : Valid j) (hs : h.Same j) : j.Same h := by
  obtain ⟨f, hf⟩ := hs
  let _ : Nonempty T.Dart := ⟨T.root⟩
  let g := Function.invFunOn f h.sides
  have hg := hf.bijOn.invOn_invFunOn
  have hgb : BijOn g j.sides h.sides := hf.bijOn.symm hg.symm
  refine ⟨g, hgb, ?_, ?_, ?_, ?_⟩
  · rw [← hf.root]
    exact hg.1 hv.root_side
  · intro d hd
    apply hf.bijOn.injOn (hgb.mapsTo (face_mem_sides.mpr hd))
      (face_mem_sides.mpr (hgb.mapsTo hd))
    rw [hg.2 (face_mem_sides.mpr hd), hf.face _ (hgb.mapsTo hd), hg.2 hd]
  · intro d hd hn
    have hng : ∀ c ∈ h.holes, T.edge (g d) ∉ c := by
      intro c hc hdc
      have hh := (across_mem_holes hf hv (by rw [T.edge_edge]; exact hgb.mapsTo hd)).mpr
        ⟨c, hc, hdc⟩
      rw [across_edge, hg.2 hd] at hh
      obtain ⟨q, hq, hdq⟩ := hh
      exact hn q hq hdq
    apply hf.bijOn.injOn (hgb.mapsTo (hj.edge_mem_of_no_hole hd hn))
      (hv.edge_mem_of_no_hole (hgb.mapsTo hd) hng)
    rw [hg.2 (hj.edge_mem_of_no_hole hd hn), hf.edge _ (hgb.mapsTo hd) hng, hg.2 hd]
  · rw [hf.holes, List.map_map]
    conv_lhs => rw [← List.map_id h.holes]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp_apply, List.map_map, id_eq]
    conv_lhs => rw [← List.map_id c]
    apply List.map_congr_left
    intro d hd
    change d = T.edge (g (U.edge (U.edge (f (T.edge d)))))
    rw [U.edge_edge]
    have hh := hg.1 (hv.right_side _ hc _ hd)
    change g (f (T.edge d)) = T.edge d at hh
    rw [hh, T.edge_edge]

/-- Two ambient functions agreeing on the revealed sides witness the same isomorphism. -/
theorem isIso_of_eqOn (hv : Valid h) {f g : T.Dart → U.Dart} (hf : IsIso f h j)
    (he : EqOn f g h.sides) : IsIso g h j := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(he.mapsTo_iff).mp hf.bijOn.mapsTo, hf.bijOn.injOn.congr he,
      (he.surjOn_iff).mp hf.bijOn.surjOn⟩
  · rw [← he hv.root_side, hf.root]
  · intro d hd
    rw [← he hd, ← he (face_mem_sides.mpr hd)]
    exact hf.face _ hd
  · intro d hd hn
    rw [← he hd, ← he (hv.edge_mem_of_no_hole hd hn)]
    exact hf.edge _ hd hn
  · rw [hf.holes]
    apply List.map_congr_left
    intro c hc
    apply List.map_congr_left
    intro d hd
    exact congrArg U.edge (he (hv.right_side _ hc _ hd))

/-- An unrevealed dart allows distinct total functions extending the identity on the sides. -/
theorem not_unique_total_isIso (hv : Valid h) {e : T.Dart} (he : e ∉ h.sides) :
    ∃ f g : T.Dart → T.Dart, IsIso f h h ∧ IsIso g h h ∧ f ≠ g := by
  have hid : IsIso id h h := by
    refine ⟨Set.bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have hh : across (id : T.Dart → T.Dart) = id := funext (fun d => T.edge_edge d)
    simp [hh]
  let g (d : T.Dart) := if d ∈ h.sides then d else T.edge d
  refine ⟨id, g, hid, isIso_of_eqOn hv hid (fun _ hd => by simp [g, hd]), ?_⟩
  intro hh
  exact T.edge_ne e (by simpa [g, he] using (congrFun hh e).symm)

/-- One step along a revealed face or across a glued edge. -/
def SideStep (h : WithHoles T) (d e : T.Dart) : Prop :=
  e = T.face d ∨ (e = T.edge d ∧ ∀ c ∈ h.holes, T.edge d ∉ c)

/-- Root connectivity through faces and glued edges determines the isomorphism on revealed sides. -/
theorem isIso_eqOn_of_connected (hv : Valid h)
    (hc : ∀ d ∈ h.sides, Relation.ReflTransGen (SideStep h) (T.edge T.root) d)
    {f g : T.Dart → U.Dart} (hf : IsIso f h j) (hg : IsIso g h j) : EqOn f g h.sides := by
  intro d hd
  suffices hh : d ∈ h.sides ∧ f d = g d from hh.2
  have hr := hc d hd
  clear hc hd
  induction hr with
  | refl => exact ⟨hv.root_side, hf.root.trans hg.root.symm⟩
  | @tail a b _ hab ih =>
    rcases ih with ⟨ham, he⟩
    rcases hab with rfl | ⟨rfl, hn⟩
    · exact ⟨face_mem_sides.mpr ham, by rw [hf.face _ ham, hg.face _ ham, he]⟩
    · exact ⟨hv.edge_mem_of_no_hole ham hn, by rw [hf.edge _ ham hn, hg.edge _ ham hn, he]⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
