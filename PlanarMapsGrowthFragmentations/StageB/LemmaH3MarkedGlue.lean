/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingGlue
public import PlanarMapsGrowthFragmentations.Counting.MapIso

/-!
# Gluing with a marked filling

The gluing relation of the spatial Markov proof gives a dart isomorphism
which agrees with the prescribed filling maps. This also transports any dart
marked inside a filling.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open PeelingD2 WithHoles

private theorem mapIso_of_rel {T U : Triangulation} (Q : T.Dart → U.Dart → Prop)
    (hr : Q T.root U.root) (he : ∀ d d', Q d d' → Q (T.edge d) (U.edge d'))
    (hf : ∀ d d', Q d d' → Q (T.face d) (U.face d'))
    (hl : ∀ d d₁ d₂, Q d d₁ → Q d d₂ → d₁ = d₂)
    (hl' : ∀ d₁ d₂ d', Q d₁ d' → Q d₂ d' → d₁ = d₂) :
    ∃ e : Counting.MapIso T.toRootedMap U.toRootedMap, ∀ d, Q d (e.darts d) := by
  have h₁ : ∀ d, ∃ d', Q d d' := dart_induction (T := T.toRootedMap) ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, he _ _ h⟩) (fun _ ⟨_, h⟩ => ⟨_, hf _ _ h⟩)
  have h₂ : ∀ d', ∃ d, Q d d' := dart_induction (T := U.toRootedMap) ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, he _ _ h⟩) (fun _ ⟨_, h⟩ => ⟨_, hf _ _ h⟩)
  choose F hF using h₁
  choose G hG using h₂
  refine ⟨⟨⟨F, G, fun d => hl' _ _ _ (hG _) (hF d), fun d => hl _ _ _ (hF _) (hG d)⟩,
    hl _ _ _ (hF _) hr, fun d => hl _ _ _ (hF _) (he _ _ (hF d)), ?_⟩, hF⟩
  intro d
  have h := hf _ _ (he _ _ (hF d))
  rw [← vertex_eq_face_edge, ← vertex_eq_face_edge] at h
  exact hl _ _ _ (hF _) h

/-- Two sets of filling embeddings of the same disks, over an isomorphism of
the revealed states, give an isomorphism carrying every corresponding
interior dart to its prescribed image. -/
theorem mapIso_of_common_fillings {T T' : Triangulation}
    {h : WithHoles T.toRootedMap} {h' : WithHoles T'.toRootedMap}
    {f : T.Dart → T'.Dart} {R R'}
    (hf : IsIso f h h') (hv : Valid h) (hv' : Valid h')
    (hr : IsRegions h R) (hr' : IsRegions h' R')
    (t : ∀ c, c ∈ h.holes → Triangulation)
    (G : ∀ c hc, (t c hc).Dart → T.Dart)
    (G' : ∀ c hc, (t c hc).Dart → T'.Dart)
    (hG : ∀ c hc, FillingMap c (t c hc) (G c hc))
    (hG' : ∀ c hc, FillingMap (c.map (across f)) (t c hc) (G' c hc)) :
    ∃ e : Counting.MapIso T.toRootedMap T'.toRootedMap,
      (∀ d ∈ h.sides, e.darts d = f d) ∧
        ∀ c hc (x : (t c hc).Dart), (t c hc).leftFace x ≠ (t c hc).externalFace →
          e.darts (G c hc x) = G' c hc x := by
  have hm' {c} (hc : c ∈ h.holes) : c.map (across f) ∈ h'.holes := mapped_hole_mem hf hc
  have hE {c} (hc : c ∈ h.holes) := hr.encloses hv.external hc
  have hE' {c} (hc : c ∈ h.holes) := hr'.encloses hv'.external (hm' hc)
  have hcon {c} (hc : c ∈ h.holes) (k : ℕ) :
      G' c hc (contour (t c hc).toRootedMap k) =
        across f (G c hc (contour (t c hc).toRootedMap k)) := by
    refine contour_map_eq (g := G' c hc) (g' := fun x => across f (G c hc x))
      (t c hc).perimeter_pos (t c hc).perimeter_pos ?_ k
    rw [(hG' c hc).boundary]
    conv_lhs => rw [← (hG c hc).boundary]
    rw [List.map_map]
    rfl
  have hin {c} (hc : c ∈ h.holes) {x : (t c hc).Dart}
      (hx : (t c hc).leftFace x ≠ (t c hc).externalFace) : T.leftFace (G c hc x) ∈ R c := by
    rw [← hr.inside_eq hv.external hc]
    exact (hG c hc).bijOn.mapsTo hx
  have hin' {c} (hc : c ∈ h.holes) {x : (t c hc).Dart}
      (hx : (t c hc).leftFace x ≠ (t c hc).externalFace) :
      T'.leftFace (G' c hc x) ∈ R' (c.map (across f)) := by
    rw [← hr'.inside_eq hv'.external (hm' hc)]
    exact (hG' c hc).bijOn.mapsTo hx
  let Q (d : T.Dart) (d' : T'.Dart) : Prop := (d ∈ h.sides ∧ f d = d') ∨
    ∃ (c : List T.Dart) (hc : c ∈ h.holes) (x : (t c hc).Dart),
      (t c hc).leftFace x ≠ (t c hc).externalFace ∧ G c hc x = d ∧ G' c hc x = d'
  have he : ∀ d d', Q d d' → Q (T.edge d) (T'.edge d') := by
    rintro d d' (⟨hd, rfl⟩ | ⟨c, hc, x, hx, rfl, rfl⟩)
    · by_cases hh : ∃ c ∈ h.holes, T.edge d ∈ c
      · obtain ⟨c, hc, hdc⟩ := hh
        obtain ⟨k, hk⟩ := (hG c hc).mem_iff.mp hdc
        have hk' : G' c hc (contour (t c hc).toRootedMap k) = T'.edge (f d) := by
          rw [hcon hc, hk, across, T.edge_edge]
        by_cases hx : (t c hc).leftFace (contour (t c hc).toRootedMap k) = (t c hc).externalFace
        · -- The hole consists of both sides of the edge of `d`.
          have hall := all_external hx (external_edge_contour (t c hc).perimeter_pos k)
          have hs := contour_succ_of_all_external hall k
          have h₁ := hcon hc (k + 1)
          rw [hs, (hG c hc).edge, (hG' c hc).edge, hk, hk', T.edge_edge, T'.edge_edge] at h₁
          have hdc' : d ∈ c := by
            have := ((hG c hc).external_iff_mem (hE hc)).mp hx
            rwa [hk, T.edge_edge] at this
          refine Or.inl ⟨hv.right_side c hc d hdc', ?_⟩
          rw [h₁, across, T'.edge_edge]
        · exact Or.inr ⟨c, hc, _, hx, hk, hk'⟩
      · have hn : ∀ c ∈ h.holes, T.edge d ∉ c := fun c hc hm => hh ⟨c, hc, hm⟩
        exact Or.inl ⟨hv.edge_mem_of_no_hole hd hn, hf.edge d hd hn⟩
    · by_cases hx' : (t c hc).leftFace ((t c hc).edge x) = (t c hc).externalFace
      · obtain ⟨k, hk⟩ := (external_iff_contour (t c hc).perimeter_pos).mp hx'
        obtain rfl := (t c hc).edge.injective hk
        refine Or.inl ⟨hv.right_side c hc _ ((hG c hc).contour_mem k), ?_⟩
        rw [hcon hc, across, T'.edge_edge]
      · exact Or.inr ⟨c, hc, _, hx', (hG c hc).edge x, (hG' c hc).edge x⟩
  have hns {c} (hc : c ∈ h.holes) {d : T.Dart} (hd : T.leftFace d ∈ R c) : d ∉ h.sides :=
    (hr.cover _).mpr ⟨c, hc, hd⟩
  have hns' {c} (hc : c ∈ h.holes) {d : T'.Dart} (hd : T'.leftFace d ∈ R' (c.map (across f))) :
      d ∉ h'.sides := (hr'.cover _).mpr ⟨_, hm' hc, hd⟩
  have hex : ∃ e : Counting.MapIso T.toRootedMap T'.toRootedMap,
      ∀ d, Q d (e.darts d) := by
    apply mapIso_of_rel Q
    · have h₀ := he _ _ (Or.inl ⟨hv.root_side, hf.root⟩)
      rwa [T.edge_edge, T'.edge_edge] at h₀
    · exact he
    · rintro d d' (⟨hd, rfl⟩ | ⟨c, hc, x, hx, rfl, rfl⟩)
      · exact Or.inl ⟨face_mem_sides.mpr hd, hf.face d hd⟩
      · exact Or.inr ⟨c, hc, _, by rwa [leftFace_face], (hG c hc).face x hx, (hG' c hc).face x hx⟩
    · rintro d d₁ d₂ (⟨hd, rfl⟩ | ⟨c, hc, x, hx, rfl, rfl⟩) (⟨hd', rfl⟩ | ⟨q, hq, y, hy, hd', rfl⟩)
      · rfl
      · exact (hns hq (hin hq hy) (hd' ▸ hd)).elim
      · exact (hns hc (hin hc hx) hd').elim
      · obtain rfl : c = q := by
          by_contra hne
          exact Set.disjoint_left.mp (hr.disjoint c hc q hq hne) (hin hc hx) (hd' ▸ hin hq hy)
        rw [(hG c hc).bijOn.injOn hy hx hd']
    · rintro d₁ d₂ d' (⟨hd, rfl⟩ | ⟨c, hc, x, hx, rfl, rfl⟩) (⟨hd', he'⟩ | ⟨q, hq, y, hy, rfl, hd'⟩)
      · exact hf.bijOn.injOn hd hd' he'.symm
      · exact (hns' hq (hin' hq hy) (hd' ▸ hf.bijOn.mapsTo hd)).elim
      · exact (hns' hc (hin' hc hx) (he' ▸ hf.bijOn.mapsTo hd')).elim
      · obtain rfl : c = q := by
          have hcq : c.map (across f) = q.map (across f) := by
            by_contra hne
            exact Set.disjoint_left.mp (hr'.disjoint _ (hm' hc) _ (hm' hq) hne) (hin' hc hx)
              (hd' ▸ hin' hq hy)
          obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil c (hv.nonempty c hc)
          obtain ⟨b', hb', hbb⟩ := List.mem_map.mp (hcq ▸ List.mem_map_of_mem hb)
          have := hf.bijOn.injOn (hv.right_side q hq b' hb') (hv.right_side c hc b hb)
            (T'.edge.injective hbb)
          exact hr.hole_unique hc hq hb (T.edge.injective this ▸ hb')
        rw [(hG' c hc).bijOn.injOn hy hx hd']

  obtain ⟨e, he⟩ := hex
  refine ⟨e, ?_, ?_⟩
  · intro d hd
    rcases he d with ⟨_, hh⟩ | ⟨c, hc, x, hx, hxd, _⟩
    · exact hh.symm
    · exact False.elim (hns hc (hin hc hx) (hxd ▸ hd))
  · intro c hc x hx
    rcases he (G c hc x) with ⟨hd, _⟩ | ⟨q, hq, y, hy, hd, heq⟩
    · exact False.elim (hns hc (hin hc hx) hd)
    · have hqc : q = c := by
        by_contra hn
        exact Set.disjoint_left.mp (hr.disjoint q hq c hc hn) (hd ▸ hin hq hy) (hin hc hx)
      subst q
      obtain rfl := (hG c hc).bijOn.injOn hy hx hd
      exact heq.symm

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
