/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel
public import PlanarMapsGrowthFragmentations.Statements.Discrete

/-!
# Isomorphic states with isomorphic fillings, and the events on the fillings

Two triangulations with isomorphic states and isomorphic fillings are isomorphic
(`iso_of_isIso_of_fillings`). Measurable sets of triangulations are invariant under isomorphism
(`mem_iff_of_iso`), so that an event on the fillings does not depend on the choice of the filling
triangulations (`mem_fillingEvent_iff`, `fillingEvent_congr`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

/-! ## Gluing the fillings to a state -/

/-- An isomorphism of states extends to the triangulations if each hole and its image are filled by
the same triangulation. -/
theorem iso_of_isIso_of_common_filling {T T' : Triangulation} {h : WithHoles T.toRootedMap}
    {h' : WithHoles T'.toRootedMap} {f : T.Dart → T'.Dart} {R R'} (hf : IsIso f h h')
    (hv : Valid h) (hv' : Valid h') (hr : IsRegions h R) (hr' : IsRegions h' R')
    (hfill : ∀ c ∈ h.holes, ∃ t, T.IsFilling c t ∧ T'.IsFilling (c.map (across f)) t) :
    T.Iso T' := by
  have hfill' : ∀ c, c ∈ h.holes → ∃ (t : Triangulation) (G : t.Dart → T.Dart)
      (G' : t.Dart → T'.Dart), FillingMap c t G ∧ FillingMap (c.map (across f)) t G' := by
    intro c hc
    obtain ⟨t, ht, ht'⟩ := hfill c hc
    obtain ⟨G, hG⟩ := isFilling_iff.mp ht
    obtain ⟨G', hG'⟩ := isFilling_iff.mp ht'
    exact ⟨t, G, G', hG, hG'⟩
  choose t G G' hG hG' using hfill'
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
  apply iso_of_rel Q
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

/-- **Isomorphic states with isomorphic fillings.** If `f` is an isomorphism from `h` to `h'` and
the triangulations which fill the corresponding holes are isomorphic, then the two triangulations
are isomorphic. -/
theorem iso_of_isIso_of_fillings {T T' : Triangulation} {h : WithHoles T.toRootedMap}
    {h' : WithHoles T'.toRootedMap} {f : T.Dart → T'.Dart} {R R'} (hf : IsIso f h h')
    (hv : Valid h) (hv' : Valid h') (hr : IsRegions h R) (hr' : IsRegions h' R')
    (hfill : ∀ (i : ℕ) (c : List T.Dart) (c' : List T'.Dart), h.holes[i]? = some c →
      h'.holes[i]? = some c' → ∃ t t', T.IsFilling c t ∧ T'.IsFilling c' t' ∧ t.Iso t') :
    T.Iso T' := by
  apply iso_of_isIso_of_common_filling hf hv hv' hr hr'
  intro c hc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨t, t', ht, ht', hiso⟩ := hfill i c (c.map (across f)) hi (by
    rw [hf.holes, List.getElem?_map, hi]
    rfl)
  exact ⟨t, ht, isFilling_of_iso ht' (Triangulation.isoSetoid.iseqv.symm hiso)⟩

/-! ## Events on the fillings -/

/-- **Measurable sets of triangulations are invariant under isomorphism.** -/
theorem mem_iff_of_iso {B : Set Triangulation} (hB : MeasurableSet B) {t t' : Triangulation}
    (h : t.Iso t') : t ∈ B ↔ t' ∈ B := by
  have hB' : MeasurableSpace.GenerateMeasurable
      {S | ∃ (r : ℕ) (T₀ : Triangulation),
        S = {T | RootedMap.AgreeUpTo r T₀.toRootedMap T.toRootedMap}} B := hB
  clear hB
  induction hB' with
  | basic S hS =>
    obtain ⟨r, T₀, rfl⟩ := hS
    obtain ⟨e⟩ := Counting.iso_mapIso h
    exact e.agreeUpTo_right T₀.toRootedMap r
  | empty => exact Iff.rfl
  | compl S _ ih => exact not_congr ih
  | iUnion S _ ih =>
    simp only [Set.mem_iUnion]
    exact exists_congr ih

/-- The event on the fillings only depends on the isomorphism classes of the elements of the
sets `B i`. -/
theorem fillingEvent_congr (A : PeelingAlgorithm) (n : ℕ) {T₀ : RootedMap} (h : WithHoles T₀)
    {B B' : ℕ → Set Triangulation} (hB : ∀ i, ∀ t ∈ B i, ∃ t' ∈ B' i, t.Iso t')
    (hB' : ∀ i, ∀ t ∈ B' i, ∃ t' ∈ B i, t.Iso t') :
    fillingEvent A n h B = fillingEvent A n h B' := by
  have key {B B' : ℕ → Set Triangulation} (hB : ∀ i, ∀ t ∈ B i, ∃ t' ∈ B' i, t.Iso t') :
      fillingEvent A n h B ⊆ fillingEvent A n h B' := by
    rintro T ⟨hs, hT⟩
    refine ⟨hs, fun i c hc => ?_⟩
    obtain ⟨t, ht, htc⟩ := hT i c hc
    obtain ⟨t', ht', hi⟩ := hB i t ht
    exact ⟨t', ht', isFilling_of_iso htc hi⟩
  exact (key hB).antisymm (key hB')

/-- For sets invariant under isomorphism, the event on the fillings can be read on any choice `F` of
the triangulations which fill the holes. -/
theorem mem_fillingEvent_iff (A : PeelingAlgorithm) (n : ℕ) {T₀ : RootedMap} (h : WithHoles T₀)
    {B : ℕ → Set Triangulation} (hB : ∀ i t t', Triangulation.Iso t t' → (t ∈ B i ↔ t' ∈ B i))
    {T : Triangulation} {F : ℕ → Triangulation}
    (hF : ∀ i c, (A.explore T n).holes[i]? = some c → T.IsFilling c (F i)) :
    T ∈ fillingEvent A n h B ↔
      h.Same (A.explore T n) ∧ ∀ i < (A.explore T n).holes.length, F i ∈ B i := by
  refine and_congr_right fun _ => ⟨fun hT i hi => ?_, fun hT i c hc => ?_⟩
  · obtain ⟨t, ht, htc⟩ := hT i _ (List.getElem?_eq_getElem hi)
    exact (hB i _ _ (isFilling_unique htc (hF i _ (List.getElem?_eq_getElem hi)))).mp ht
  · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hc
    exact ⟨F i, hT i hi, hF i c hc⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
