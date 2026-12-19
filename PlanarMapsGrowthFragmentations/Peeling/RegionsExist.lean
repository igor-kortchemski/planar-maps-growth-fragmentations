/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Rat.Defs
public import PlanarMapsGrowthFragmentations.Peeling.Regions

/-!
# Existence of the regions of the holes

This module constructs the regions enclosed by the boundaries of a reachable peeling state.
-/

@[expose] public section

open Set
open scoped Classical
namespace PlanarMapsGrowthFragmentations.PeelingD2
variable {T : RootedMap}
private theorem leftFace_eq_iff {d e : T.Dart} :
    T.leftFace d = T.leftFace e ↔ T.face.SameCycle d e := Quotient.eq
private theorem face_cycle (d : T.Dart) :
    T.face.IsCycleOn {e | T.leftFace e = T.leftFace d} := by
  apply And.intro
  · exact T.face.bijOn (fun e => by simp only [mem_ofPred_eq, leftFace_face])
  · intro a ha b hb
    exact leftFace_eq_iff.mp (ha.trans hb.symm)
private theorem face_pow_path (h : WithHoles T) (d : T.Dart) (n : ℕ) :
    Relation.ReflTransGen (SideStep h) d ((T.face ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ']
    exact ih.tail (Or.inl rfl)
private theorem face_path {T₀ : Triangulation} (d e : T₀.Dart)
    (hde : T₀.leftFace d = T₀.leftFace e) :
    Relation.ReflTransGen (SideStep (WithHoles.start T₀.toRootedMap)) d e := by
  by_cases he : T₀.leftFace d = T₀.externalFace
  · have hfin : {x : T₀.Dart | T₀.leftFace x = T₀.leftFace d}.Finite := by
      rw [he]
      exact Set.finite_of_ncard_ne_zero T₀.perimeter_pos.ne'
    obtain ⟨n, hn⟩ := (face_cycle d).exists_pow_eq' hfin rfl hde.symm
    exact hn ▸ face_pow_path _ d n
  · have hfin : {x : T₀.Dart | T₀.leftFace x = T₀.leftFace d}.Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [T₀.triangle d he]
      simp
    obtain ⟨n, hn⟩ := (face_cycle d).exists_pow_eq' hfin rfl hde.symm
    exact hn ▸ face_pow_path _ d n

end PlanarMapsGrowthFragmentations.PeelingD2

namespace PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
variable {T : RootedMap}
private theorem walk_cons_iff {d : T.Dart} {l : List T.Dart} {x y : T.Vertex} :
    Walk x (d :: l) y ↔ x = T.origin d ∧ Walk (T.target d) l y := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact .cons _ h

theorem K6Regions.rotate_eq_pair {T : RootedMap} {c : List T.Dart} (hc : SimpleCycle c)
    {d : T.Dart} (hd : d ∈ c) (he : T.edge d ∈ c) :
    c.rotate (c.idxOf d) = [d, T.edge d] := by
  rw [← cons_after hd]
  have hr := hc.rotate_at hd
  rw [cons_after hd] at hr
  obtain ⟨x, hx⟩ := hr.closed
  rw [← cons_after hd, walk_cons_iff] at hx
  obtain ⟨rfl, hw⟩ := hx
  cases hl : WithHoles.after d c with
  | nil =>
    have hm : T.edge d ∈ d :: WithHoles.after d c := by
      rw [cons_after hd, List.mem_rotate]
      exact he
    simp [hl, T.edge_ne] at hm
  | cons f l =>
    rw [hl, walk_cons_iff] at hw
    have hm : T.edge d ∈ f :: l := by
      have hm' : T.edge d ∈ d :: WithHoles.after d c := by
        rw [cons_after hd, List.mem_rotate]
        exact he
      rw [hl] at hm'
      exact (List.mem_cons.mp hm').resolve_left (T.edge_ne d)
    have hf : f = T.edge d := by
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exfalso
        have hn := hr.distinct_origins
        rw [← cons_after hd, hl] at hn
        simp only [List.map_cons, List.nodup_cons] at hn
        apply hn.2.1
        exact List.mem_map.mpr ⟨T.edge d, hm, hw.1⟩
    subst f
    have hnil : l = [] := by
      cases l with
      | nil => rfl
      | cons g l =>
        have ho : T.origin g = T.origin d := by
          exact (walk_cons_iff.mp hw.2 |>.1).symm.trans
            (congrArg T.origin (T.edge_edge d))
        have hn := hr.distinct_origins
        rw [← cons_after hd, hl] at hn
        simp only [List.map_cons, List.nodup_cons] at hn
        exact False.elim (hn.1 (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨g, List.mem_cons_self, ho⟩)))
    simp [hnil]

open Set
open scoped Classical
variable {T : RootedMap}
private theorem eq_univ_of_stable (T : RootedMap) (E : Set T.Dart) (hroot : T.root ∈ E)
    (hE : E.Finite) (he : MapsTo T.edge E E) (hv : MapsTo T.vertex E E) : E = Set.univ := by
  have hstable (f : Equiv.Perm T.Dart) (hf : MapsTo f E E) : MapsTo f.symm E E := by
    have hb : BijOn f E E :=
      (hE.injOn_iff_bijOn_of_mapsTo hf).mp f.injective.injOn
    intro e he
    obtain ⟨x, hx, hfx⟩ := hb.surjOn he
    rw [← hfx]
    simpa using hx
  have hmaps : ∀ g ∈ Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart)),
      MapsTo g E E := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact he
      · exact hv
    | one => exact Set.mapsTo_id E
    | mul x y hx hy ihx ihy =>
      intro e he
      exact ihx (ihy he)
    | inv x hx ih => exact hstable x ih
  apply Set.eq_univ_of_forall
  intro d
  obtain ⟨g, hcl, rfl⟩ := T.connected d
  exact hmaps g hcl hroot
private theorem leftFace_vertex (d : T.Dart) :
    T.leftFace (T.vertex d) = T.leftFace (T.edge d) := by
  have h : T.vertex d = T.face (T.edge d) := by simp [RootedMap.face, T.edge_edge]
  rw [h, leftFace_face]
open WithHoles
/-- The initial boundary encloses all the nonexternal faces. -/
theorem isRegions_start (T₀ : Triangulation) :
    ∃ R, IsRegions (WithHoles.start T₀.toRootedMap) R := by
  let R : List T₀.Dart → Set T₀.Face := fun c =>
    if c = T₀.boundary then {x | x ≠ T₀.externalFace} else ∅
  refine ⟨R, ?_⟩
  have hpair {d : T₀.Dart} (hd : d ∈ T₀.boundary) (hed : T₀.edge d ∈ T₀.boundary) :
      {x : T₀.Face | x ≠ T₀.externalFace} = ∅ := by
    have hr := K6Regions.rotate_eq_pair (simpleCycle_boundary T₀) hd hed
    have hf (e : T₀.Dart) (he : T₀.leftFace e = T₀.externalFace) :
        e ∈ ({d, T₀.edge d} : Set T₀.Dart) := by
      have hm : T₀.edge e ∈ T₀.boundary := (boundary_mem T₀.perimeter_pos (T₀.edge e)).mpr
        (by simpa only [T₀.edge_edge] using he)
      have hm' : T₀.edge e ∈ T₀.boundary.rotate (T₀.boundary.idxOf d) :=
        List.mem_rotate.mpr hm
      rw [hr] at hm'
      rcases List.mem_pair.mp hm' with h | h
      · exact Set.mem_insert_iff.mpr (Or.inr (T₀.edge.injective
        (h.trans (T₀.edge_edge d).symm)))
      · exact Set.mem_insert_iff.mpr (Or.inl (T₀.edge.injective h))
    have hv : MapsTo T₀.vertex {d, T₀.edge d} {d, T₀.edge d} := by
      intro e he
      apply hf
      rw [leftFace_vertex]
      rcases Set.mem_insert_iff.mp he with he | he
      · subst e
        exact (boundary_mem T₀.perimeter_pos d).mp hd
      · rw [Set.mem_singleton_iff] at he
        subst e
        simpa only [T₀.edge_edge] using
          (boundary_mem T₀.perimeter_pos (T₀.edge d)).mp hed
    have he : MapsTo T₀.edge {d, T₀.edge d} {d, T₀.edge d} := by
      intro e he
      rcases Set.mem_insert_iff.mp he with he | he
      · subst e
        exact Set.mem_insert_iff.mpr (Or.inr rfl)
      · rw [Set.mem_singleton_iff] at he
        subst e
        rw [T₀.edge_edge]
        exact Set.mem_insert d _
    have hrmem : T₀.root ∈ ({d, T₀.edge d} : Set T₀.Dart) := by
      have hm : T₀.root ∈ T₀.boundary := (boundary_mem T₀.perimeter_pos _).mpr rfl
      have hm' : T₀.root ∈ T₀.boundary.rotate (T₀.boundary.idxOf d) :=
        List.mem_rotate.mpr hm
      rw [hr] at hm'
      simpa only [List.mem_pair, Set.mem_insert_iff, Set.mem_singleton_iff] using hm'
    have hu := eq_univ_of_stable T₀.toRootedMap {d, T₀.edge d} hrmem
      ((Set.finite_singleton _).insert d) he hv
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨e⟩ hem
    apply hem
    change T₀.leftFace e = T₀.externalFace
    have he : e ∈ ({d, T₀.edge d} : Set T₀.Dart) := hu.symm ▸ Set.mem_univ e
    rcases Set.mem_insert_iff.mp he with he | he
    · subst e
      simpa only [T₀.edge_edge] using
        (boundary_mem T₀.perimeter_pos (T₀.edge d)).mp hed
    · rw [Set.mem_singleton_iff] at he
      subst e
      exact (boundary_mem T₀.perimeter_pos d).mp hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact simpleCycle_boundary T₀
  · simp [WithHoles.start]
  · intro c hc c' hc' hne
    rw [List.mem_singleton.mp hc, List.mem_singleton.mp hc'] at hne
    exact (hne rfl).elim
  · intro x
    simp only [WithHoles.start, Set.mem_singleton_iff, R]
    by_cases hx : x = T₀.externalFace <;> simp [hx]
  · intro c hc e
    rw [List.mem_singleton.mp hc]
    simp only [R, ite_eq_left, Set.mem_ofPred_eq, not_not]
    constructor
    · rintro ⟨hle, hre⟩
      refine ⟨(boundary_mem T₀.perimeter_pos e).mpr hre, ?_⟩
      intro he
      apply hle
      simpa only [T₀.edge_edge] using
      (boundary_mem T₀.perimeter_pos (T₀.edge e)).mp he
    · rintro ⟨he, hnee⟩
      refine ⟨?_, (boundary_mem T₀.perimeter_pos e).mp he⟩
      intro hle
      apply hnee
      apply (boundary_mem T₀.perimeter_pos (T₀.edge e)).mpr
      rwa [T₀.edge_edge]
  · intro c hc d hd he
    rw [List.mem_singleton.mp hc] at hd he ⊢
    simp only [R, ite_eq_left]
    exact hpair hd he
  · intro d hd
    exact face_path _ d hd.symm
end PlanarMapsGrowthFragmentations.PeelingD2
