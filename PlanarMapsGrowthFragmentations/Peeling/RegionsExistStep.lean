/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RegionsExist

/-!
# Peeling steps for the regions

This module contains the shared combinatorics of revealing a triangular face.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

namespace K6Regions

variable {T : RootedMap}

/-- Membership in the rotated hole with the peeled dart moved to the front. -/
theorem mem_cons_after {c : List T.Dart} {d e : T.Dart} (hd : d ∈ c) :
    e ∈ d :: WithHoles.after d c ↔ e ∈ c := by
  rw [cons_after hd, List.mem_rotate]

/-- The opposite pair in a simple cycle forces the remaining arc to be the opposite dart. -/
theorem after_eq_pair {c : List T.Dart} (hc : SimpleCycle c) {d : T.Dart}
    (hd : d ∈ c) (he : T.edge d ∈ c) : WithHoles.after d c = [T.edge d] := by
  have hp := rotate_eq_pair hc hd he
  have hc' := cons_after hd
  rw [hp] at hc'
  exact (List.cons.inj hc').2

/-- Membership in the replacement holes when the peeled hole is not trivial. -/
theorem mem_peelHole_iff {d e : T.Dart} {l : List T.Dart} (hne : l ≠ [T.edge d]) :
    e ∈ (WithHoles.peelHole d l).flatten ↔
      e = T.edge (T.face d) ∨ e = T.edge (T.face (T.face d)) ∨ e ∈ l := by
  let P : T.Dart → Bool := fun x => decide (T.origin x ≠ T.origin (T.face (T.face d)))
  have hp := congrArg (e ∈ ·) (List.takeWhile_append_dropWhile (p := P) (l := l))
  simp only [List.mem_append] at hp
  unfold WithHoles.peelHole
  rw [ite_eq_right hne]
  split <;> simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
    List.mem_cons]
  · change (e = T.edge (T.face d) ∨ e ∈ l.takeWhile P) ∨
      (e = T.edge (T.face (T.face d)) ∨ e ∈ l.dropWhile P) ↔ _
    rw [← hp]
    tauto
  · tauto

/-- Turning around a vertex preserves the origin. -/
theorem origin_vertex (d : T.Dart) : T.origin (T.vertex d) = T.origin d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- The origin of the next dart of a face is the target of the current dart. -/
theorem origin_face (d : T.Dart) : T.origin (T.face d) = T.target d :=
  origin_vertex (T.edge d)

/-- Crossing a vertex permutation has the same left face as crossing its incident edge. -/
theorem leftFace_vertex (d : T.Dart) :
    T.leftFace (T.vertex d) = T.leftFace (T.edge d) := by
  have h : T.vertex d = T.face (T.edge d) := by simp [RootedMap.face, T.edge_edge]
  rw [h, leftFace_face]

/-- A set with no change of membership across any dart is constant on the dual of the map. -/
theorem dual_constant (T : RootedMap) (S : Set T.Face)
    (hadj : ∀ e, T.leftFace e ∈ S ↔ T.leftFace (T.edge e) ∈ S) (x : T.Dart) :
    ∀ e, T.leftFace e ∈ S ↔ T.leftFace x ∈ S := by
  let P : Equiv.Perm T.Dart → Prop := fun g =>
    ∀ e, T.leftFace (g e) ∈ S ↔ T.leftFace e ∈ S
  have hP : ∀ g ∈ Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart)), P g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · change ∀ e, T.leftFace (T.edge e) ∈ S ↔ T.leftFace e ∈ S
        exact fun e => (hadj e).symm
      · change ∀ e, T.leftFace (T.vertex e) ∈ S ↔ T.leftFace e ∈ S
        intro e
        rw [leftFace_vertex]
        exact (hadj e).symm
    | one => exact fun e => Iff.rfl
    | mul f g _ _ hf hg =>
      intro e
      exact (hf (g e)).trans (hg e)
    | inv f _ hf =>
      change ∀ e, T.leftFace (f.symm e) ∈ S ↔ T.leftFace e ∈ S
      intro e
      simpa using (hf (f.symm e)).symm
  have hr (e : T.Dart) : T.leftFace e ∈ S ↔ T.leftFace T.root ∈ S := by
    obtain ⟨g, hg, hge⟩ := T.connected e
    rw [← hge]
    exact hP g hg T.root
  intro e
  exact (hr e).trans (hr x).symm


end K6Regions

variable {T : RootedMap} {h : WithHoles T} {R : List T.Dart → Set T.Face}

open K6Regions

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

theorem K6Regions.hole_eq_of_shared {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c c' : List T.Dart} (hc : c ∈ h.holes)
    (hc' : c' ∈ h.holes) {d : T.Dart} (hd : d ∈ c) (hd' : d ∈ c') : c = c' :=
  pairwise_disjoint_eq hR.darts_disjoint hc hc' (fun hn => List.disjoint_left.mp hn hd hd')

private theorem glue_preserved (hR : IsRegions h R)
    {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c)
    {a b : T.Dart} (ha : a = T.face d) (hb : b = T.face a)
    (hne : WithHoles.after d c ≠ [T.edge d])
    (has : a ∉ h.sides) (hbs : b ∉ h.sides) {e : T.Dart} (he : e ∈ h.sides)
    (hn : ∀ q ∈ h.holes, T.edge e ∉ q) :
    ∀ q ∈ (h.peel d).holes, T.edge e ∉ q := by
  intro q hq
  obtain ⟨q₀, hq₀, hq⟩ := List.mem_flatMap.mp hq
  by_cases hdq : d ∈ q₀
  · rw [ite_eq_left hdq] at hq
    have hqeq : q₀ = c := hole_eq_of_shared hR hq₀ hc hdq hd
    subst q₀
    intro heq
    have hm := List.mem_flatten.mpr ⟨q, hq, heq⟩
    rcases (K6Regions.mem_peelHole_iff hne).mp hm with hh | hh | hh
    · exact has (by
        have hae : e = a := T.edge.injective (by simpa [ha] using hh)
        exact hae ▸ he)
    · exact hbs (by
        have hbe : e = b := T.edge.injective (by simpa [ha, hb] using hh)
        exact hbe ▸ he)
    · exact hn c hc ((K6Regions.mem_cons_after hd).mp (List.mem_cons_of_mem _ hh))
  · rw [ite_eq_right hdq, List.mem_singleton] at hq
    subst q
    exact hn q₀ hq₀

theorem K6Regions.connected_peel_of_not_side {T₀ : Triangulation}
    {h : WithHoles T₀.toRootedMap} {R : List T₀.Dart → Set T₀.Face}
    (hR : IsRegions h R) (hv : Valid h) {c : List T₀.Dart} (hc : c ∈ h.holes)
    {d : T₀.Dart} (hd : d ∈ c) (hne : WithHoles.after d c ≠ [T₀.edge d])
    (hda : d ∉ h.sides) : ∀ e ∈ (h.peel d).sides,
      Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) e := by
  let a := T₀.face d
  let b := T₀.face a
  have has : a ∉ h.sides := fun hm => hda (face_mem_sides.mp hm)
  have hbs : b ∉ h.sides := fun hm => has (face_mem_sides.mp hm)
  have hpres {e : T₀.Dart} (he : e ∈ h.sides)
      (hn : ∀ q ∈ h.holes, T₀.edge e ∉ q) : ∀ q ∈ (h.peel d).holes, T₀.edge e ∉ q :=
    glue_preserved hR hc hd rfl rfl hne has hbs he hn
  have hpaths {e : T₀.Dart} (he : e ∈ h.sides) :
      Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) e := by
    suffices hh : e ∈ h.sides ∧
        Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) e from hh.2
    have hr := hR.connected e he
    clear he
    induction hr with
    | refl => exact ⟨hv.root_side, .refl⟩
    | @tail x y _ hxy ih =>
      rcases ih with ⟨hx, ih⟩
      rcases hxy with rfl | ⟨rfl, hn⟩
      · exact ⟨face_mem_sides.mpr hx, ih.tail (Or.inl rfl)⟩
      · exact ⟨hv.edge_mem_of_no_hole hx hn, ih.tail (Or.inr ⟨rfl, hpres hx hn⟩)⟩
  have hdno : ∀ q ∈ (h.peel d).holes, d ∉ q := by
    intro q hq
    obtain ⟨q₀, hq₀, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdq : d ∈ q₀
    · rw [ite_eq_left hdq] at hq
      have hqeq : q₀ = c := hole_eq_of_shared hR hq₀ hc hdq hd
      subst q₀
      intro hdm
      have hm := List.mem_flatten.mpr ⟨q, hq, hdm⟩
      have hs := (hR.simple c hc).rotate_at hd
      have hdn : d ∉ WithHoles.after d c := (List.nodup_cons.mp hs.nodup).1
      rcases (K6Regions.mem_peelHole_iff hne).mp hm with hh | hh | hh
      · have haed : a = T₀.edge d := by
          apply T₀.edge.injective
          rw [T₀.edge_edge]
          exact hh.symm
        exact has (haed.symm ▸ hv.right_side c hc d hd)
      · have hbed : b = T₀.edge d := by
          apply T₀.edge.injective
          rw [T₀.edge_edge]
          exact hh.symm
        exact hbs (hbed.symm ▸ hv.right_side c hc d hd)
      · exact hdn hh
    · rw [ite_eq_right hdq, List.mem_singleton] at hq
      subst q
      intro hd0
      exact hdq hd0
  have hpd : Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) d := by
    have hp := hpaths (hv.right_side c hc d hd)
    apply hp.tail
    exact Or.inr ⟨by simp only [T₀.edge_edge], by simpa only [T₀.edge_edge] using hdno⟩
  have hpa : Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) a :=
    hpd.tail (Or.inl rfl)
  have hpb : Relation.ReflTransGen (SideStep (h.peel d)) (T₀.edge T₀.root) b :=
    hpa.tail (Or.inl rfl)
  intro e he
  rcases Set.mem_insert_iff.mp he with he | he
  · have hext : T₀.leftFace d ≠ T₀.externalFace := by
      intro hh
      exact hda (by
        change T₀.leftFace d ∈ h.faces
        rw [hh]
        exact hv.external)
    rcases face_triangle T₀ d e hext he with rfl | rfl | rfl
    · exact hpd
    · exact hpa
    · exact hpb
  · exact hpaths he


theorem K6Regions.simple_peel {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap}
    {R : List T₀.Dart → Set T₀.Face} (hR : IsRegions h R) (hv : Valid h)
    {c : List T₀.Dart} (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c) :
    ∀ q ∈ (h.peel d).holes, SimpleCycle q := by
  intro q hq
  obtain ⟨q₀, hq₀, hq⟩ := List.mem_flatMap.mp hq
  by_cases hdq : d ∈ q₀
  · rw [ite_eq_left hdq] at hq
    have hqe : q₀ = c := hole_eq_of_shared hR hq₀ hc hdq hd
    subst q₀
    refine simpleCycle_peelHole ((hR.simple c hc).rotate_at hd) hq (fun hne => ?_)
    apply triangle_return
    intro he
    apply hne
    have hs : d ∈ h.sides := by
      change T₀.leftFace d ∈ h.faces
      rw [he]
      exact hv.external
    have hec : T₀.edge d ∈ c := by
      by_contra hn
      have hr := (hR.bound c hc d).mpr ⟨hd, hn⟩
      exact ((hR.cover _).mpr ⟨c, hc, hr.1⟩) hs
    exact K6Regions.after_eq_pair (hR.simple c hc) hd hec
  · rw [ite_eq_right hdq, List.mem_singleton] at hq
    rw [hq]
    exact hR.simple q₀ hq₀


theorem K6Regions.mem_peel_of_single {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) {c q q' : List T.Dart} (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) (hp : WithHoles.peelHole d (WithHoles.after d c) = [q]) :
    q' ∈ (h.peel d).holes ↔ q' = q ∨ q' ∈ h.holes ∧ d ∉ q' := by
  constructor
  · intro hq'
    obtain ⟨q₀, hq₀, hq'⟩ := List.mem_flatMap.mp hq'
    by_cases hdq : d ∈ q₀
    · rw [ite_eq_left hdq] at hq'
      have hqe : q₀ = c := hole_eq_of_shared hR hq₀ hc hdq hd
      subst q₀
      rw [hp, List.mem_singleton] at hq'
      exact Or.inl hq'
    · rw [ite_eq_right hdq, List.mem_singleton] at hq'
      exact Or.inr ⟨hq' ▸ hq₀, hq' ▸ hdq⟩
  · rintro (rfl | ⟨hq', hdq'⟩)
    · exact List.mem_flatMap.mpr ⟨c, hc, by simp [hd, hp]⟩
    · exact List.mem_flatMap.mpr ⟨q', hq', by simp [hdq']⟩

theorem K6Regions.new_ne_old_of_not_side {h : WithHoles T} (hv : Valid h)
    {a : T.Dart} {l c q : List T.Dart} (hq : q = T.edge a :: l)
    (hc : c ∈ h.holes) (ha : a ∉ h.sides) : q ≠ c := by
  intro he
  have hm : T.edge a ∈ c := he ▸ hq.symm ▸ List.mem_cons_self
  have hs := hv.right_side c hc _ hm
  exact ha (by simpa only [T.edge_edge] using hs)

theorem K6Regions.new_disjoint_old {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) (hv : Valid h) {c q q₀ : List T.Dart}
    {a b d : T.Dart} {l : List T.Dart} (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q = T.edge b :: T.edge a :: l) (hl : l = WithHoles.after d c)
    (hq₀ : q₀ ∈ h.holes) (hdq₀ : d ∉ q₀) (ha : a ∉ h.sides) (hb : b ∉ h.sides) :
    q.Disjoint q₀ := by
  rw [List.disjoint_left]
  intro e he he₀
  rw [hq] at he
  rcases List.mem_cons.mp he with rfl | he
  · have hs := hv.right_side q₀ hq₀ _ he₀
    exact hb (by simpa only [T.edge_edge] using hs)
  rcases List.mem_cons.mp he with rfl | he
  · have hs := hv.right_side q₀ hq₀ _ he₀
    exact ha (by simpa only [T.edge_edge] using hs)
  have hec : e ∈ c := (K6Regions.mem_cons_after hd).mp (hl ▸ List.mem_cons_of_mem _ he)
  have hqe : q₀ = c := hole_eq_of_shared hR hq₀ hc he₀ hec
  exact hdq₀ (hqe ▸ hd)


theorem K6Regions.empty_new_region_of_opposite {T₀ : Triangulation}
    {h : WithHoles T₀.toRootedMap} {R : List T₀.Dart → Set T₀.Face}
    (hR : IsRegions h R) {c q : List T₀.Dart} {a b d : T₀.Dart} {l : List T₀.Dart}
    (hc : c ∈ h.holes) (hd : d ∈ c) (hne : WithHoles.after d c ≠ [T₀.edge d])
    (hq : SimpleCycle q) (hqdef : q = T₀.edge b :: T₀.edge a :: l)
    (hl : l = WithHoles.after d c) (ha : a = T₀.face d) (hb : b = T₀.face a)
    (hext : T₀.leftFace d ≠ T₀.externalFace) {e : T₀.Dart} (he : e ∈ q)
    (hee : T₀.edge e ∈ q) : R c \ {T₀.leftFace d} = ∅ := by
  have hpq := K6Regions.rotate_eq_pair hq he hee
  have hlen : q.length = 2 := by
    have h := congrArg List.length hpq
    simpa using h
  have hl0 : l = [] := by
    simp only [hqdef, List.length_cons] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  have hab : a = T₀.edge b := by
    rw [hqdef, hl0] at he hee
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hee
    rcases he with rfl | rfl
    · rcases hee with hee | hee
      · exact (T₀.edge_ne (T₀.edge b) hee).elim
      · exact T₀.edge.injective hee.symm
    · rcases hee with hee | hee
      · apply T₀.edge.injective
        simpa only [T₀.edge_edge] using congrArg T₀.edge hee
      · exact (T₀.edge_ne (T₀.edge a) hee).elim
  have heb : T₀.edge b = a := hab.symm
  have hea : T₀.edge a = b := by
    apply T₀.edge.injective
    rw [T₀.edge_edge]
    exact hab
  have hla : T₀.leftFace a = T₀.leftFace d := by rw [ha, leftFace_face]
  have hlb : T₀.leftFace b = T₀.leftFace d := by rw [hb, leftFace_face, hla]
  have hold {x : T₀.Dart} : x ∈ c ↔ x = d := by
    rw [← K6Regions.mem_cons_after hd, ← hl, hl0]
    simp
  let S : Set T₀.Face := R c \ {T₀.leftFace d}
  have hadj (x : T₀.Dart) : T₀.leftFace x ∈ S ↔ T₀.leftFace (T₀.edge x) ∈ S := by
    change (T₀.leftFace x ∈ R c ∧ T₀.leftFace x ≠ T₀.leftFace d) ↔
      (T₀.leftFace (T₀.edge x) ∈ R c ∧ T₀.leftFace (T₀.edge x) ≠ T₀.leftFace d)
    by_cases hx : T₀.leftFace x = T₀.leftFace d
    · rcases face_triangle T₀ d x hext hx with hx | hx | hx
      · rw [hx]
        have hr := ((hR.bound c hc d).mpr ⟨hd, by
          intro he
          exact hne (K6Regions.after_eq_pair (hR.simple c hc) hd he)⟩).2
        simp [hr]
      · rw [hx]
        have hleft : T₀.leftFace (T₀.face d) = T₀.leftFace d := leftFace_face d
        have hr : T₀.leftFace (T₀.edge (T₀.face d)) = T₀.leftFace d := by
          rw [← ha, hea, hlb]
        simp [hleft, hr]
      · rw [hx]
        have hxb : T₀.face (T₀.face d) = b := by rw [hb, ha]
        have hleft : T₀.leftFace (T₀.face (T₀.face d)) = T₀.leftFace d := by
          rw [hxb, hlb]
        have hr : T₀.leftFace (T₀.edge (T₀.face (T₀.face d))) = T₀.leftFace d := by
          rw [hxb, heb, hla]
        simp [hleft, hr]
    · by_cases hex : T₀.leftFace (T₀.edge x) = T₀.leftFace d
      · rcases face_triangle T₀ d (T₀.edge x) hext hex with hxe | hxe | hxe
        · have hxeq : x = T₀.edge d := T₀.edge.injective (by
            simpa only [T₀.edge_edge] using hxe)
          have hr := ((hR.bound c hc d).mpr ⟨hd, by
            intro he
            exact hne (K6Regions.after_eq_pair (hR.simple c hc) hd he)⟩).2
          rw [hxeq]
          simp [hr, T₀.edge_edge]
        · have hxeq : x = T₀.edge a := T₀.edge.injective (by
            rw [T₀.edge_edge]
            exact hxe.trans ha.symm)
          apply (hx ?_).elim
          rw [hxeq, hea, hlb]
        · have hxeq : x = T₀.edge b := T₀.edge.injective (by
            rw [T₀.edge_edge]
            exact hxe.trans (by rw [hb, ha]))
          apply (hx ?_).elim
          rw [hxeq, heb, hla]
      · constructor
        · rintro ⟨hl', -⟩
          refine ⟨?_, hex⟩
          by_contra hr
          have hb := (hR.bound c hc x).mp ⟨hl', hr⟩
          exact hx (congrArg T₀.leftFace (hold.mp hb.1))
        · rintro ⟨hr, -⟩
          refine ⟨?_, hx⟩
          by_contra hl'
          have hb := (hR.bound c hc (T₀.edge x)).mp ⟨hr, by
            simpa only [T₀.edge_edge] using hl'⟩
          exact hex (congrArg T₀.leftFace (hold.mp hb.1))
  change S = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x⟩ hx
  have hcst := K6Regions.dual_constant T₀.toRootedMap S hadj d x
  change T₀.leftFace x ∈ S at hx
  have hdS : T₀.leftFace d ∉ S := by simp [S]
  exact hdS (hcst.mp hx)

/-- Closing a trivial hole removes that hole and leaves every other region unchanged. -/
theorem IsRegions.peel_close {h : WithHoles T} {R : List T.Dart → Set T.Face}
    (hR : IsRegions h R) (hv : Valid h) {c : List T.Dart} (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) (hclose : WithHoles.after d c = [T.edge d]) :
    IsRegions (h.peel d) R := by
  have hs : d ∈ h.sides := by
    have hs' := hv.right_side c hc (T.edge d) (by
      have hm : T.edge d ∈ d :: WithHoles.after d c := by
        rw [hclose]
        simp
      exact (K6Regions.mem_cons_after hd).mp hm)
    simpa only [T.edge_edge] using hs'
  have hholes : (h.peel d).holes = h.holes.filter (fun q => decide (d ∉ q)) := by
    change h.holes.flatMap _ = _
    have hr (q : List T.Dart) (hq : q ∈ h.holes) :
        (if d ∈ q then WithHoles.peelHole d (WithHoles.after d q) else [q]) =
          if d ∈ q then [] else [q] := by
      by_cases hdq : d ∈ q
      · have hqe : q = c := hole_eq_of_shared hR hq hc hdq hd
        subst q
        simp [hdq, WithHoles.peelHole, hclose]
      · simp [hdq]
    rw [List.flatMap_congr hr]
    induction h.holes with
    | nil => rfl
    | cons q qs ih =>
      by_cases hdq : d ∈ q <;> simp [hdq, ih]
  have hmem (q : List T.Dart) : q ∈ (h.peel d).holes ↔ q ∈ h.holes ∧ d ∉ q := by
    rw [hholes, List.mem_filter]
    simp
  have hfaces : (h.peel d).faces = h.faces := Set.insert_eq_of_mem hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact hR.simple q (hmem q |>.mp hq).1
  · rw [hholes]
    exact hR.darts_disjoint.filter _
  · intro q hq q' hq' hne
    exact hR.disjoint q (hmem q |>.mp hq).1 q' (hmem q' |>.mp hq').1 hne
  · intro x
    rw [hfaces, hR.cover x]
    constructor
    · rintro ⟨q, hq, hx⟩
      exact ⟨q, (hmem q).mpr ⟨hq, by
        intro hdq
        have hqe : q = c := hole_eq_of_shared hR hq hc hdq hd
        subst q
        have he : T.edge d ∈ c := (K6Regions.mem_cons_after hd).mp (by simp [hclose])
        rw [hR.trivial c hc d hd he] at hx
        exact hx⟩, hx⟩
    · rintro ⟨q, hq, hx⟩
      exact ⟨q, (hmem q).mp hq |>.1, hx⟩
  · intro q hq e
    exact hR.bound q (hmem q |>.mp hq).1 e
  · intro q hq e he hee
    exact hR.trivial q (hmem q |>.mp hq).1 e he hee
  · intro e he
    change T.leftFace e ∈ (h.peel d).faces at he
    rw [hfaces] at he
    suffices hh : e ∈ h.sides ∧
        Relation.ReflTransGen (SideStep (h.peel d)) (T.edge T.root) e from hh.2
    have hr := hR.connected e he
    clear he
    induction hr with
    | refl => exact ⟨hv.root_side, .refl⟩
    | @tail x y _ hxy ih =>
      rcases ih with ⟨hx, ih⟩
      rcases hxy with rfl | ⟨rfl, hn⟩
      · exact ⟨face_mem_sides.mpr hx, ih.tail (Or.inl rfl)⟩
      · refine ⟨hv.edge_mem_of_no_hole hx hn, ih.tail (Or.inr ⟨rfl, ?_⟩)⟩
        intro q hq
        exact hn q (hmem q |>.mp hq).1

end PeelingD2
end PlanarMapsGrowthFragmentations
