/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RegionsExistStep

/-!
# Event C for the regions

Revealing a triangle whose third vertex is new removes that face from the old hole.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open K6Regions

theorem K6Regions.triangle_nodup (T₀ : Triangulation) (d : T₀.Dart)
    (hext : T₀.leftFace d ≠ T₀.externalFace) :
    [d, T₀.face d, T₀.face (T₀.face d)].Nodup := by
  let a := T₀.face d
  let b := T₀.face a
  have hset : {e : T₀.Dart | T₀.leftFace e = T₀.leftFace d} = {d, a, b} := by
    ext e
    constructor
    · exact face_triangle T₀ d e hext
    · intro he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact leftFace_face d
        · exact (leftFace_face a).trans (leftFace_face d)
  have hcard : ({d, a, b} : Set T₀.Dart).ncard = 3 := by
    rw [← hset]
    exact T₀.triangle d hext
  have htwo (x y : T₀.Dart) : ({x, y} : Set T₀.Dart).ncard ≤ 2 := by
    calc
      _ ≤ ({y} : Set T₀.Dart).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by simp
  have hda : d ≠ a := by
    intro he
    have hs : ({d, a, b} : Set T₀.Dart) = {a, b} := by ext; simp [he]
    rw [hs] at hcard
    have := htwo a b
    omega
  have hdb : d ≠ b := by
    intro he
    have hs : ({d, a, b} : Set T₀.Dart) = {d, a} := by ext; simp [he, or_comm]
    rw [hs] at hcard
    have := htwo d a
    omega
  have hab : a ≠ b := by
    intro he
    have hs : ({d, a, b} : Set T₀.Dart) = {d, a} := by ext; simp [he]
    rw [hs] at hcard
    have := htwo d a
    omega
  change [d, a, b].Nodup
  simp [hda, hdb, hab]

/-- Event C replaces a hole's region by the old region minus the newly revealed face. -/
theorem IsRegions.peel_new {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap}
    {R : List T₀.Dart → Set T₀.Face} (hR : IsRegions h R) (hv : Valid h)
    {c : List T₀.Dart} (hc : c ∈ h.holes) {d : T₀.Dart} (hd : d ∈ c)
    (hne : WithHoles.after d c ≠ [T₀.edge d])
    (hC : ¬∃ e ∈ d :: WithHoles.after d c,
      T₀.origin e = T₀.origin (T₀.face (T₀.face d))) :
    let q := T₀.edge (T₀.face (T₀.face d)) :: T₀.edge (T₀.face d) :: WithHoles.after d c
    IsRegions (h.peel d) (fun p => if p = q then R c \ {T₀.leftFace d} else R p) := by
  let a := T₀.face d
  let b := T₀.face a
  let l := WithHoles.after d c
  let q := T₀.edge b :: T₀.edge a :: l
  let R' : List T₀.Dart → Set T₀.Face := fun p => if p = q then R c \ {T₀.leftFace d} else R p
  have ha : a = T₀.face d := rfl
  have hb : b = T₀.face a := rfl
  have hl : l = WithHoles.after d c := rfl
  have hqdef : q = T₀.edge b :: T₀.edge a :: l := rfl
  change IsRegions (h.peel d) R'
  have hsimple : SimpleCycle (d :: l) := (hR.simple c hc).rotate_at hd
  have hedge : T₀.edge d ∉ c := by
    intro he
    exact hne (K6Regions.after_eq_pair (hR.simple c hc) hd he)
  have hboundd := (hR.bound c hc d).mpr ⟨hd, hedge⟩
  have hs_of_side (hs : d ∈ h.sides) : WithHoles.after d c = [T₀.edge d] := by
    have he : T₀.edge d ∈ c := by
      by_contra hn
      have hr := (hR.bound c hc d).mpr ⟨hd, hn⟩
      exact ((hR.cover _).mpr ⟨c, hc, hr.1⟩) hs
    exact K6Regions.after_eq_pair (hR.simple c hc) hd he
  have hda : d ∉ h.sides := fun hs => hne (hs_of_side hs)
  have has : a ∉ h.sides := fun hs => hda (face_mem_sides.mp hs)
  have hbs : b ∉ h.sides := fun hs => has (face_mem_sides.mp hs)
  have hext : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hda
    change T₀.leftFace d ∈ h.faces
    rw [he]
    exact hv.external
  have hla : T₀.leftFace a = T₀.leftFace d := by rw [ha, leftFace_face]
  have hlb : T₀.leftFace b = T₀.leftFace d := by rw [hb, leftFace_face, hla]
  have hp : WithHoles.peelHole d (WithHoles.after d c) = [q] := by
    simp [WithHoles.peelHole, hne, q, l, a, b]
    constructor
    · intro hd'
      apply hC
      exact ⟨d, List.mem_cons_self, hd'⟩
    · intro x hx hx'
      apply hC
      exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
  have hmem (p : List T₀.Dart) : p ∈ (h.peel d).holes ↔
      p = q ∨ p ∈ h.holes ∧ d ∉ p := K6Regions.mem_peel_of_single hR hc hd hp
  have hqm : q ∈ (h.peel d).holes := (hmem q).mpr (Or.inl rfl)
  have hqs : SimpleCycle q := K6Regions.simple_peel hR hv hc hd q hqm
  have hdn := triangle_nodup T₀ d hext
  have hdn' : [d, a, b].Nodup := by simpa [ha, hb] using hdn
  have hda' : d ≠ a := fun h => (List.nodup_cons.mp hdn').1 (by simp [h])
  have hdb' : d ≠ b := fun h => (List.nodup_cons.mp hdn').1 (by simp [h])
  have hablist : [a, b].Nodup := (List.nodup_cons.mp hdn').2
  have hab' : a ≠ b := fun h => (List.nodup_cons.mp hablist).1 (by simp [h])
  have hD : d ∉ q := by
    intro hm
    rw [hqdef] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · have hb' : b = T₀.edge d := by
        apply T₀.edge.injective
        rw [T₀.edge_edge]
        exact hm.symm
      exact hbs (hb'.symm ▸ hv.right_side c hc d hd)
    rcases List.mem_cons.mp hm with hm | hm
    · have ha' : a = T₀.edge d := by
        apply T₀.edge.injective
        rw [T₀.edge_edge]
        exact hm.symm
      exact has (ha'.symm ▸ hv.right_side c hc d hd)
    exact (List.nodup_cons.mp hsimple.nodup).1 hm
  have hDq : T₀.edge d ∉ q := by
    intro hm
    rw [hqdef] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · have hb' : d = b := T₀.edge.injective hm
      exact (hdb' hb').elim
    rcases List.mem_cons.mp hm with hm | hm
    · have ha' : d = a := T₀.edge.injective hm
      exact (hda' ha').elim
    exact hedge ((K6Regions.mem_cons_after hd).mp (List.mem_cons_of_mem _ hm))
  have hnew_old (p : List T₀.Dart) (hp : p ∈ h.holes) (hdnot : d ∉ p) : q ≠ p := by
    exact K6Regions.new_ne_old_of_not_side hv (a := b) (l := T₀.edge a :: l) (by rfl) hp hbs
  have hdiff_new_old (p : List T₀.Dart) (hp : p ∈ h.holes) (hdnot : d ∉ p) :
    q.Disjoint p → Disjoint (R c \ {T₀.leftFace d}) (R p) := by
    intro _
    by_cases hpc : p = c
    · exact (hdnot (hpc ▸ hd)).elim
    · exact (hR.disjoint c hc p hp (Ne.symm hpc)).mono Set.sdiff_subset (fun _ hx => hx)
  have hsplit := List.append_of_mem hc
  obtain ⟨u, v, hsplit⟩ := hsplit
  have hpold : h.holes.Pairwise List.Disjoint := hR.darts_disjoint
  have hpc : (c :: (u ++ v)).Pairwise List.Disjoint := by
    apply (List.pairwise_middle (fun h => h.symm)).mp
    rwa [← hsplit]
  have hno {p : List T₀.Dart} (hp : p ∈ u ++ v) : d ∉ p := by
    intro hdp
    exact List.disjoint_left.mp ((List.pairwise_cons.mp hpc).1 p hp) hd hdp
  have hmap (w : List (List T₀.Dart)) (hw : ∀ p ∈ w, d ∉ p) :
      w.flatMap
        (fun p => if d ∈ p then WithHoles.peelHole d (WithHoles.after d p) else [p]) = w := by
    induction w with
    | nil => rfl
    | cons p w ih =>
      simp only [List.flatMap_cons]
      rw [ite_eq_right (hw p List.mem_cons_self), ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]
      simp
  have hholes : (h.peel d).holes = u ++ q :: v := by
    change h.holes.flatMap _ = u ++ q :: v
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [ite_eq_left hd, hp, hmap u (fun p hp => hno (List.mem_append.mpr (Or.inl hp))),
      hmap v (fun p hp => hno (List.mem_append.mpr (Or.inr hp)))]
    simp
  have hpair : (h.peel d).holes.Pairwise List.Disjoint := by
    rw [hholes]
    apply (List.pairwise_middle (fun h => h.symm)).mpr
    rw [List.pairwise_cons]
    refine ⟨?_, (List.pairwise_cons.mp hpc).2⟩
    intro p hp
    have hp' : p ∈ h.holes := by
      rw [hsplit]
      rcases List.mem_append.mp hp with hu | hv
      · exact List.mem_append.mpr (Or.inl hu)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem c hv))
    exact K6Regions.new_disjoint_old hR hv hc hd (a := a) (b := b) (q := q) (l := l)
      rfl rfl hp' (hno hp) has hbs
  have hboundq (x : T₀.Dart) :
      (T₀.leftFace x ∈ R c \ {T₀.leftFace d} ∧
        T₀.leftFace (T₀.edge x) ∉ R c \ {T₀.leftFace d}) ↔
        (x ∈ q ∧ T₀.edge x ∉ q) := by
    by_cases hop : ∃ e ∈ q, T₀.edge e ∈ q
    · obtain ⟨e, he, hee⟩ := hop
      have hpq := K6Regions.rotate_eq_pair hqs he hee
      have heempty := K6Regions.empty_new_region_of_opposite hR hc hd hne hqs (a := a) (b := b)
        (l := l) rfl rfl rfl rfl hext he hee
      have hall (y : T₀.Dart) (hy : y ∈ q) : T₀.edge y ∈ q := by
        have hm : y ∈ q.rotate (q.idxOf e) := List.mem_rotate.mpr hy
        rw [hpq] at hm
        rcases List.mem_pair.mp hm with rfl | rfl
        · exact hee
        · simpa only [T₀.edge_edge] using he
      rw [heempty]
      constructor
      · simp
      · rintro ⟨hx, hn⟩
        exact (hn (hall x hx)).elim
    · have hnoq (y : T₀.Dart) (hy : y ∈ q) : T₀.edge y ∉ q := by
        intro hey
        exact hop ⟨y, hy, hey⟩
      by_cases hx : T₀.leftFace x = T₀.leftFace d
      · rcases face_triangle T₀ d x hext hx with hx | hx | hx
        · rw [hx]
          constructor
          · rintro ⟨hm, -⟩
            exact (hm.2 rfl).elim
          · intro hm
            exact (hD hm.1).elim
        · rw [← ha] at hx
          subst x
          constructor
          · rintro ⟨hm, -⟩
            exact (hm.2 hla).elim
          · intro hm
            exact (hm.2 (by simp [q])).elim
        · have hx' : x = b := hx.trans (by rw [hb, ha])
          rw [hx'] at hx ⊢
          constructor
          · rintro ⟨hm, -⟩
            exact (hm.2 hlb).elim
          · intro hm
            exact (hm.2 (by simp [q])).elim
      · by_cases hex : T₀.leftFace (T₀.edge x) = T₀.leftFace d
        · rcases face_triangle T₀ d (T₀.edge x) hext hex with hxe | hxe | hxe
          · have hx' : x = T₀.edge d := T₀.edge.injective (by
              simpa only [T₀.edge_edge] using hxe)
            subst x
            constructor
            · rintro ⟨hm, -⟩
              exact (hboundd.2 hm.1).elim
            · intro hm
              exact (hDq hm.1).elim
          · have hx' : x = T₀.edge a := T₀.edge.injective (by
              rw [T₀.edge_edge]
              exact hxe.trans ha.symm)
            subst x
            have hother : T₀.leftFace (T₀.edge a) ∈ R c := by
              by_contra hn
              have hbnd := (hR.bound c hc a).mp ⟨hla.symm ▸ hboundd.1, hn⟩
              have hac : a ∈ q := by
                rw [hqdef]
                by_cases had : a = d
                · exact (hda' had.symm).elim
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    ((List.mem_cons.mp
                      ((K6Regions.mem_cons_after hd).mpr hbnd.1)).resolve_left had))
              exact hnoq a hac (by simp [q])
            constructor
            · intro _
              exact ⟨by simp [q], hnoq _ (by simp [q])⟩
            · intro _
              refine ⟨⟨hother, hx⟩, ?_⟩
              rw [T₀.edge_edge]
              intro hh
              exact hh.2 (Set.mem_singleton_iff.mpr hla)
          · have hx' : x = T₀.edge b := T₀.edge.injective (by
              rw [T₀.edge_edge]
              exact hxe.trans (by rw [hb, ha]))
            subst x
            have hother : T₀.leftFace (T₀.edge b) ∈ R c := by
              by_contra hn
              have hbnd := (hR.bound c hc b).mp ⟨hlb.symm ▸ hboundd.1, hn⟩
              have hbc : b ∈ q := by
                rw [hqdef]
                by_cases hbd : b = d
                · exact (hdb' hbd.symm).elim
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    ((List.mem_cons.mp
                      ((K6Regions.mem_cons_after hd).mpr hbnd.1)).resolve_left hbd))
              exact hnoq b hbc (by simp [q])
            constructor
            · intro _
              exact ⟨by simp [q], hnoq _ (by simp [q])⟩
            · intro _
              refine ⟨⟨hother, hx⟩, ?_⟩
              rw [T₀.edge_edge]
              intro hh
              exact hh.2 (Set.mem_singleton_iff.mpr hlb)
        · have hcq (y : T₀.Dart) (hy : T₀.leftFace y ≠ T₀.leftFace d)
              (hey : T₀.leftFace (T₀.edge y) ≠ T₀.leftFace d) : y ∈ q ↔ y ∈ c := by
            rw [hqdef]
            constructor
            · intro hm
              rcases List.mem_cons.mp hm with hm | hm
              · subst y
                exact (hey (by simpa only [T₀.edge_edge] using hlb)).elim
              rcases List.mem_cons.mp hm with hm | hm
              · subst y
                exact (hey (by simpa only [T₀.edge_edge] using hla)).elim
              exact (K6Regions.mem_cons_after hd).mp (List.mem_cons_of_mem _ hm)
            · intro hm
              have hm' := (K6Regions.mem_cons_after hd).mpr hm
              rcases List.mem_cons.mp hm' with hmy | hm'
              · exact (hy (congrArg T₀.leftFace hmy)).elim
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')
          have hxq := hcq x hx hex
          have heq := hcq (T₀.edge x) hex (by simpa only [T₀.edge_edge] using hx)
          constructor
          · rintro ⟨hl, hr⟩
            have hbnd := (hR.bound c hc x).mp ⟨hl.1, by
              intro hn
              exact hr ⟨hn, hex⟩⟩
            exact ⟨hxq.mpr hbnd.1, fun hn => hbnd.2 (heq.mp hn)⟩
          · rintro ⟨hm, hn⟩
            have hbnd : x ∈ c ∧ T₀.edge x ∉ c := ⟨hxq.mp hm, fun he => hn (heq.mpr he)⟩
            have hr := (hR.bound c hc x).mpr hbnd
            exact ⟨⟨hr.1, hx⟩, fun hr' => hr.2 hr'.1⟩
  refine ⟨?_, hpair, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact K6Regions.simple_peel hR hv hc hd p hp
  · intro p hp p' hp' hne'
    rcases (hmem p).mp hp with rfl | ⟨hpold, hpd⟩
    · rcases (hmem p').mp hp' with rfl | ⟨hp'old, hp'd⟩
      · exact (hne' rfl).elim
      · have hqp : q ≠ p' := hnew_old p' hp'old hp'd
        simpa only [R', ite_eq_left, ite_eq_right hqp.symm] using
          hdiff_new_old p' hp'old hp'd (K6Regions.new_disjoint_old hR hv hc hd
            (a := a) (b := b) (q := q) (l := l) rfl rfl hp'old hp'd has hbs)
    · rcases (hmem p').mp hp' with rfl | ⟨hp'old, hp'd⟩
      · have hpq : p ≠ q := (hnew_old p hpold hpd).symm
        have hqp : q ≠ p := hnew_old p hpold hpd
        simpa only [R', ite_eq_left, ite_eq_right hpq] using
          (hdiff_new_old p hpold hpd (K6Regions.new_disjoint_old hR hv hc hd
            (a := a) (b := b) (q := q) (l := l) rfl rfl hpold hpd has hbs)).symm
      · have hpq : p ≠ q := (hnew_old p hpold hpd).symm
        have hpq' : p' ≠ q := (hnew_old p' hp'old hp'd).symm
        have hpc : p ≠ p' := fun he => hne' he
        simpa only [R', ite_eq_right hpq, ite_eq_right hpq'] using
          hR.disjoint p hpold p' hp'old hpc
  · intro x
    change x ∉ insert (T₀.leftFace d) h.faces ↔ ∃ p ∈ (h.peel d).holes, x ∈ R' p
    constructor
    · intro hx
      have hxf : x ≠ T₀.leftFace d := by
        intro he
        exact hx (Set.mem_insert_iff.mpr (Or.inl he))
      have hxold : x ∉ h.faces := fun hm => hx (Set.mem_insert_iff.mpr (Or.inr hm))
      obtain ⟨p, hp, hxp⟩ := (hR.cover x).mp hxold
      by_cases hpc : p = c
      · subst p
        refine ⟨q, hqm, ?_⟩
        simp [R', hxp, hxf]
      · have hdp : d ∉ p := by
          intro hdp
          have hpc' : p = c := K6Regions.hole_eq_of_shared hR hp hc hdp hd
          exact hpc hpc'
        refine ⟨p, (hmem p).mpr (Or.inr ⟨hp, hdp⟩), ?_⟩
        have hqp : q ≠ p := hnew_old p hp hdp
        simp [R', ite_eq_right hqp.symm, hxp]
    · rintro ⟨p, hp, hxp⟩
      rcases (hmem p).mp hp with rfl | ⟨hpold, hpd⟩
      · simp only [R', ite_eq_left, Set.mem_sdiff, Set.mem_singleton_iff] at hxp
        simp only [Set.mem_insert_iff, not_or]
        exact ⟨hxp.2, (hR.cover x).mpr ⟨c, hc, hxp.1⟩⟩
      · have hqp : q ≠ p := hnew_old p hpold hpd
        have hxp' : x ∈ R p := by simpa only [R', ite_eq_right hqp.symm] using hxp
        have hpc : p ≠ c := by
          intro he
          subst p
          exact hpd hd
        have hxf : x ≠ T₀.leftFace d := by
          intro he
          have hxfc : x ∈ R c := he ▸ hboundd.1
          exact Set.disjoint_left.mp (hR.disjoint p hpold c hc hpc) hxp' hxfc
        simp only [Set.mem_insert_iff, not_or]
        exact ⟨hxf, (hR.cover x).mpr ⟨p, hpold, hxp'⟩⟩
  · intro p hp x
    rcases (hmem p).mp hp with rfl | ⟨hpold, hpd⟩
    · simpa only [R', ite_eq_left] using hboundq x
    · have hqp : p ≠ q := fun he => hnew_old p hpold hpd he.symm
      simpa only [R', ite_eq_right hqp] using hR.bound p hpold x
  · intro p hp x hx hxe
    rcases (hmem p).mp hp with rfl | ⟨hpold, hpd⟩
    · simp only [R', ite_eq_left]
      exact K6Regions.empty_new_region_of_opposite hR hc hd hne hqs (a := a) (b := b) (l := l)
        rfl rfl rfl rfl hext hx hxe
    · have hqp : p ≠ q := fun he => hnew_old p hpold hpd he.symm
      simpa only [R', ite_eq_right hqp] using hR.trivial p hpold x hx hxe
  · exact K6Regions.connected_peel_of_not_side hR hv hc hd hne hda

end PeelingD2
end PlanarMapsGrowthFragmentations
