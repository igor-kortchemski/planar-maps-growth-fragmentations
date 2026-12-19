/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RegionsExistG
public import PlanarMapsGrowthFragmentations.Peeling.RegionsSplitFlow
public import PlanarMapsGrowthFragmentations.Peeling.RigidityStep

/-!
# Event G for the regions

When the third vertex of the revealed triangle is on the peeled hole, the hole is split in two. The
region of each new hole comes from its flow, and the two flows add up to the flow of the old hole
minus the flow around the new triangle: the two new regions are disjoint, and their union is the old
region without the new face (`IsRegions.peel_split`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

private theorem count_aux {A B D P Q : Prop} (h₁ : ¬(P ∧ Q)) (h₂ : A → ¬(D ∨ P ∨ Q))
    (h₃ : B → ¬(D ∨ P ∨ Q)) (h₄ : D → ¬P ∧ ¬Q) (h₅ : ¬(A ∧ B)) :
    indQ (A ∨ P) + indQ (B ∨ Q) = indQ (D ∨ P ∨ Q) + indQ A + indQ B - indQ D := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> by_cases hP : P <;>
    by_cases hQ : Q <;> simp_all [indQ]

private theorem count_three {A B D : Prop} (h₁ : ¬(D ∧ A)) (h₂ : ¬(D ∧ B)) (h₃ : ¬(A ∧ B)) :
    indQ (D ∨ A ∨ B) = indQ D + indQ A + indQ B := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> simp_all [indQ]

private theorem split_of_count {A B C D : Prop} (hD : D → C)
    (h : indQ A + indQ B = indQ C - indQ D) : ¬(A ∧ B) ∧ (A ∨ B ↔ C ∧ ¬D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD' : D <;>
    first
    | exact (hC (hD hD')).elim
    | (norm_num [indQ, hA, hB, hC, hD'] at h; done)
    | simp [hA, hB, hC, hD']

variable {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap} {R : List T₀.Dart → Set T₀.Face}
  {c : List T₀.Dart} {d : T₀.Dart}

/-- The two cycles of the event G. -/
theorem peelHole_split {l : List T₀.Dart} (hne : l ≠ [T₀.edge d])
    (hG : ∃ e ∈ d :: l, T₀.origin e = T₀.origin (T₀.face (T₀.face d))) :
    peelHole d l =
      [T₀.edge (T₀.face d) ::
          l.takeWhile (T₀.origin · ≠ T₀.origin (T₀.face (T₀.face d))),
        T₀.edge (T₀.face (T₀.face d)) ::
          l.dropWhile (T₀.origin · ≠ T₀.origin (T₀.face (T₀.face d)))] := by
  simp only [peelHole, ite_eq_right hne, ite_eq_left hG]

/-- A dart whose place is on the replacement cycles lies in a hole after the step. -/
private theorem exists_new_hole (hc : c ∈ h.holes) (hd : d ∈ c) (hne : after d c ≠ [T₀.edge d])
    {e : T₀.Dart} (he : e = T₀.edge (T₀.face d) ∨ e = T₀.edge (T₀.face (T₀.face d)) ∨
      e ∈ after d c) : ∃ p ∈ (h.peel d).holes, e ∈ p := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatten.mp ((mem_flatten_peelHole hne).mpr he)
  exact ⟨p, List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using hp⟩, hm⟩

/-- A dart of a replacement cycle with a revealed left face is the opposite of a dart of a hole. -/
private theorem opposite_in_hole (hR : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hne : after d c ≠ [T₀.edge d]) {q : List T₀.Dart}
    (hq : q ∈ peelHole d (after d c)) {x : T₀.Dart} (hx : x ∈ q)
    (hs : x ∈ (h.peel d).sides) : ∃ p ∈ (h.peel d).holes, T₀.edge x ∈ p := by
  have hds : d ∉ h.sides := fun hs => hne ((hR.close_iff_side hv hc hd).mpr hs)
  have hext : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hds
    change T₀.leftFace d ∈ h.faces
    rw [he]
    exact hv.external
  obtain ⟨had, hbd, -⟩ := triangle_darts_ne T₀ hext
  have hqm : q ∈ (h.peel d).holes :=
    List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using hq⟩
  -- An unrevealed dart of the triangle, other than `d`, with its opposite revealed.
  have hfront (a : T₀.Dart) (ha : a ≠ d) (has : a ∉ h.sides) (hea : T₀.edge a ∈ h.sides) :
      ∃ p ∈ (h.peel d).holes, a ∈ p := by
    obtain ⟨p, hp, hap⟩ := hv.frontier a hea has
    by_cases hdp : d ∈ p
    · obtain rfl := hR.hole_unique hc hp hd hdp
      exact exists_new_hole hc hd hne (Or.inr (Or.inr
        ((List.mem_cons.mp ((mem_cons_after_iff hd).mpr hap)).resolve_left ha)))
    · exact ⟨p, List.mem_flatMap.mpr ⟨p, hp, by simp [hdp]⟩, hap⟩
  have has : T₀.face d ∉ h.sides := fun hm => hds (face_mem_sides.mp hm)
  have hbs : T₀.face (T₀.face d) ∉ h.sides := fun hm => has (face_mem_sides.mp hm)
  rcases mem_sides_peel.mp hs with hf | hold
  · rcases face_triangle T₀ d x hext hf with rfl | rfl | rfl
    · exact ((K6Regions.peeled_dart_absent hR hv hc hd hne hqm).1 hx).elim
    · exact exists_new_hole hc hd hne (Or.inl rfl)
    · exact exists_new_hole hc hd hne (Or.inr (Or.inl rfl))
  · rcases (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hq, hx⟩) with rfl | rfl | hl
    · rw [T₀.edge_edge]
      exact hfront _ had has hold
    · rw [T₀.edge_edge]
      exact hfront _ hbd hbs hold
    · have hxc := (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ hl)
      have hec := (hR.side_iff_opposite_mem hv hc hxc).mp hold
      refine exists_new_hole hc hd hne (Or.inr (Or.inr
        ((List.mem_cons.mp ((mem_cons_after_iff hd).mpr hec)).resolve_left fun he => ?_)))
      have hxd : x = T₀.edge d := by rw [← he, T₀.edge_edge]
      exact hds ((hR.side_iff_opposite_mem hv hc hd).mpr (hxd ▸ hxc))

/-- The flows along the two new cycles add up to the flow along the old one, minus the flow around
the new triangle. -/
private theorem flow_split (hR : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hne : after d c ≠ [T₀.edge d]) {c₁ c₂ : List T₀.Dart}
    (hl : after d c = c₁ ++ c₂) (x : T₀.Dart) :
    chainFlow (T₀.edge (T₀.face d) :: c₁) x + chainFlow (T₀.edge (T₀.face (T₀.face d)) :: c₂) x =
      chainFlow c x - (indQ (T₀.leftFace x = T₀.leftFace d) -
        indQ (T₀.leftFace (T₀.edge x) = T₀.leftFace d)) := by
  have hds : d ∉ h.sides := fun hs => hne ((hR.close_iff_side hv hc hd).mpr hs)
  have hext : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hds
    change T₀.leftFace d ∈ h.faces
    rw [he]
    exact hv.external
  obtain ⟨had, hbd, hba⟩ := triangle_darts_ne T₀ hext
  have has : T₀.face d ∉ h.sides := fun hm => hds (face_mem_sides.mp hm)
  have hbs : T₀.face (T₀.face d) ∉ h.sides := fun hm => has (face_mem_sides.mp hm)
  have hface (y : T₀.Dart) : T₀.leftFace y = T₀.leftFace d ↔
      y = d ∨ y = T₀.face d ∨ y = T₀.face (T₀.face d) := by
    refine ⟨face_triangle T₀ d y hext, ?_⟩
    rintro (rfl | rfl | rfl)
    · rfl
    · exact leftFace_face _
    · exact (leftFace_face _).trans (leftFace_face _)
  generalize T₀.face (T₀.face d) = b at *
  generalize T₀.face d = a at *
  have hmc (y : T₀.Dart) : y ∈ c ↔ y = d ∨ y ∈ c₁ ∨ y ∈ c₂ := by
    rw [← mem_cons_after_iff hd, hl, List.mem_cons, List.mem_append]
  have hnd : (d :: (c₁ ++ c₂)).Nodup := hl ▸ ((hR.simple c hc).rotate_at hd).nodup
  obtain ⟨hdn, hnd⟩ := List.nodup_cons.mp hnd
  rw [List.mem_append, not_or] at hdn
  have hdis := (List.nodup_append'.mp hnd).2.2
  have hnotc (z : T₀.Dart) (hz : z ∉ h.sides) : T₀.edge z ∉ c := fun hm =>
    hz (by simpa only [T₀.edge_edge] using hv.right_side c hc _ hm)
  have hcount (y : T₀.Dart) : indQ (y ∈ T₀.edge a :: c₁) + indQ (y ∈ T₀.edge b :: c₂) =
      indQ (y ∈ c) + indQ (y = T₀.edge a) + indQ (y = T₀.edge b) - indQ (y = d) := by
    rw [List.mem_cons, List.mem_cons, hmc]
    refine count_aux (fun hy => List.disjoint_left.mp hdis hy.1 hy.2) ?_ ?_ ?_ ?_
    · rintro rfl
      exact (hmc _).not.mp (hnotc a has)
    · rintro rfl
      exact (hmc _).not.mp (hnotc b hbs)
    · rintro rfl
      exact hdn
    · rintro ⟨rfl, hy⟩
      exact hba (T₀.edge.injective hy).symm
  have hthree (y : T₀.Dart) : indQ (T₀.leftFace y = T₀.leftFace d) =
      indQ (y = d) + indQ (y = a) + indQ (y = b) := by
    rw [hface]
    refine count_three ?_ ?_ ?_
    · rintro ⟨rfl, hy⟩
      exact had hy.symm
    · rintro ⟨rfl, hy⟩
      exact hbd hy.symm
    · rintro ⟨rfl, hy⟩
      exact hba hy.symm
  have hswap (z : T₀.Dart) : (T₀.edge x = z) = (x = T₀.edge z) :=
    propext ⟨fun hy => by rw [← hy, T₀.edge_edge], fun hy => by rw [hy, T₀.edge_edge]⟩
  have h₁ := hcount x
  have h₂ := hcount (T₀.edge x)
  have h₃ := hthree x
  have h₄ := hthree (T₀.edge x)
  rw [hswap (T₀.edge a), hswap (T₀.edge b), hswap d, T₀.edge_edge, T₀.edge_edge] at h₂
  rw [hswap a, hswap b, hswap d] at h₄
  rw [chainFlow_eq_indQ, chainFlow_eq_indQ, chainFlow_eq_indQ, h₃, h₄]
  linarith

private theorem peel_split_aux (hR : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hne : after d c ≠ [T₀.edge d]) {c₁ c₂ q₁ q₂ : List T₀.Dart}
    (hl : after d c = c₁ ++ c₂) (hq₁ : q₁ = T₀.edge (T₀.face d) :: c₁)
    (hq₂ : q₂ = T₀.edge (T₀.face (T₀.face d)) :: c₂)
    (hp : peelHole d (after d c) = [q₁, q₂]) :
    ∃ R' : List T₀.Dart → Set T₀.Face, IsRegions (h.peel d) R' ∧ (∀ p ∈ h.holes, R' p = R p) ∧
      Disjoint (R' q₁) (R' q₂) ∧ R' q₁ ∪ R' q₂ = R c \ {T₀.leftFace d} := by
  have hds : d ∉ h.sides := fun hs => hne ((hR.close_iff_side hv hc hd).mpr hs)
  have has : T₀.face d ∉ h.sides := fun hm => hds (face_mem_sides.mp hm)
  have hbs : T₀.face (T₀.face d) ∉ h.sides := fun hm => has (face_mem_sides.mp hm)
  have hedc : T₀.edge d ∉ c := fun he => hds ((hR.side_iff_opposite_mem hv hc hd).mpr he)
  have hfR : T₀.leftFace d ∈ R c := ((hR.bound c hc d).mpr ⟨hd, hedc⟩).1
  have hv' : Valid (h.peel d) := hv.peel ⟨c, hc, hd⟩
  have hconn := K6Regions.connected_peel_of_not_side hR hv hc hd hne hds
  have hsimple := K6Regions.simple_peel hR hv hc hd
  have hmem (p : List T₀.Dart) :
      p ∈ (h.peel d).holes ↔ p = q₁ ∨ p = q₂ ∨ p ∈ h.holes ∧ d ∉ p := by
    constructor
    · intro hm
      obtain ⟨p₀, hp₀, hm⟩ := List.mem_flatMap.mp hm
      by_cases hdp : d ∈ p₀
      · obtain rfl := hR.hole_unique hc hp₀ hd hdp
        rw [ite_eq_left hd, hp] at hm
        rcases List.mem_pair.mp hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
      · rw [ite_eq_right hdp, List.mem_singleton] at hm
        exact Or.inr (Or.inr (hm ▸ ⟨hp₀, hdp⟩))
    · rintro (rfl | rfl | ⟨hp₀, hdp⟩)
      · exact List.mem_flatMap.mpr ⟨c, hc, by simp [hd, hp]⟩
      · exact List.mem_flatMap.mpr ⟨c, hc, by simp [hd, hp]⟩
      · exact List.mem_flatMap.mpr ⟨p, hp₀, by simp [hdp]⟩
  have hm₁ : q₁ ∈ (h.peel d).holes := (hmem _).mpr (Or.inl rfl)
  have hm₂ : q₂ ∈ (h.peel d).holes := (hmem _).mpr (Or.inr (Or.inl rfl))
  -- The regions of the two new holes.
  obtain ⟨S₁, hS₁, hF₁⟩ := exists_region_of_hole hv' hconn hm₁ (hsimple _ hm₁)
    fun x hx hs => opposite_in_hole hR hv hc hd hne (by simp [hp]) hx hs
  obtain ⟨S₂, hS₂, hF₂⟩ := exists_region_of_hole hv' hconn hm₂ (hsimple _ hm₂)
    fun x hx hs => opposite_in_hole hR hv hc hd hne (by simp [hp]) hx hs
  have hextR : T₀.externalFace ∉ R c := fun hm => (hR.cover _).mpr ⟨c, hc, hm⟩ hv.external
  have hsum (F : T₀.Face) : indQ (F ∈ S₁) + indQ (F ∈ S₂) =
      indQ (F ∈ R c) - indQ (F = T₀.leftFace d) := by
    let ψ (F : T₀.Face) : ℚ :=
      indQ (F ∈ S₁) + indQ (F ∈ S₂) - indQ (F ∈ R c) + indQ (F = T₀.leftFace d)
    have hψ (x : T₀.Dart) : ψ (T₀.leftFace x) = ψ (T₀.leftFace (T₀.edge x)) := by
      have h₀ := flow_split hR hv hc hd hne hl x
      rw [← hq₁, ← hq₂, hF₁ x, hF₂ x, flowOf_of_bound (hR.bound c hc) x] at h₀
      simp only [ψ]
      linarith
    have h₀ := eq_of_forall_leftFace_edge hψ F T₀.externalFace
    have hef : T₀.externalFace ≠ T₀.leftFace d := fun he => hextR (he ▸ hfR)
    simp only [ψ] at h₀
    rw [indQ_of_not (hS₁ _ hv'.external), indQ_of_not (hS₂ _ hv'.external), indQ_of_not hextR,
      indQ_of_not hef] at h₀
    linarith
  have hsplit (F : T₀.Face) := split_of_count (fun he : F = T₀.leftFace d => he ▸ hfR) (hsum F)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun F h₁ h₂ => (hsplit F).1 ⟨h₁, h₂⟩
  have hunion : S₁ ∪ S₂ = R c \ {T₀.leftFace d} := Set.ext fun F => (hsplit F).2
  have hsub₁ : S₁ ⊆ R c := fun F hF => (hunion.subset (Or.inl hF)).1
  have hsub₂ : S₂ ⊆ R c := fun F hF => (hunion.subset (Or.inr hF)).1
  -- The new cycles share no dart with each other, nor with the old holes.
  have hea : T₀.edge (T₀.face d) ∈ q₁ := hq₁ ▸ List.mem_cons_self
  have heb : T₀.edge (T₀.face (T₀.face d)) ∈ q₂ := hq₂ ▸ List.mem_cons_self
  have hnot (z : T₀.Dart) (hz : z ∉ h.sides) {p : List T₀.Dart} (hp₀ : p ∈ h.holes) :
      T₀.edge z ∉ p := fun hm =>
    hz (by simpa only [T₀.edge_edge] using hv.right_side p hp₀ _ hm)
  have hflat {q : List T₀.Dart} (hq : q ∈ [q₁, q₂]) {x : T₀.Dart} (hx : x ∈ q) :=
    (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hp ▸ hq, hx⟩)
  have hnewold {q : List T₀.Dart} (hq : q ∈ [q₁, q₂]) {p : List T₀.Dart} (hp₀ : p ∈ h.holes)
      (hdp : d ∉ p) : q.Disjoint p := by
    rw [List.disjoint_left]
    intro x hx hxp
    rcases hflat hq hx with rfl | rfl | hx
    · exact hnot _ has hp₀ hxp
    · exact hnot _ hbs hp₀ hxp
    · have hxc := (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ hx)
      exact hdp (hR.hole_unique hc hp₀ hxc hxp ▸ hd)
  have hd₁₂ : q₁.Disjoint q₂ := by
    have hnd : (c₁ ++ c₂).Nodup :=
      hl ▸ (List.nodup_cons.mp ((hR.simple c hc).rotate_at hd).nodup).2
    have hdis := (List.nodup_append'.mp hnd).2.2
    have hc' {x : T₀.Dart} (hx : x ∈ c₁ ++ c₂) : x ∈ c :=
      (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ (hl ▸ hx))
    have hext : T₀.leftFace d ≠ T₀.externalFace := fun he => hextR (he ▸ hfR)
    rw [List.disjoint_left]
    intro x h₁ h₂
    rw [hq₁] at h₁
    rw [hq₂] at h₂
    rcases List.mem_cons.mp h₁ with rfl | h₁ <;> rcases List.mem_cons.mp h₂ with h₂ | h₂
    · exact (triangle_darts_ne T₀ hext).2.2 (T₀.edge.injective h₂).symm
    · exact hnot _ has hc (hc' (List.mem_append_right _ h₂))
    · exact hnot _ hbs hc (hc' (List.mem_append_left _ (h₂ ▸ h₁)))
    · exact List.disjoint_left.mp hdis h₁ h₂
  have hq₂₁ : q₂ ≠ q₁ := fun he => List.disjoint_left.mp hd₁₂ (he ▸ heb) heb
  let R' : List T₀.Dart → Set T₀.Face := fun p => if p = q₁ then S₁ else if p = q₂ then S₂ else R p
  have hR₁ : R' q₁ = S₁ := ite_eq_left rfl
  have hR₂ : R' q₂ = S₂ := (ite_eq_right hq₂₁).trans (ite_eq_left rfl)
  have hRo (p : List T₀.Dart) (hp₀ : p ∈ h.holes) : R' p = R p := by
    have h₁ : p ≠ q₁ := fun he => hnot _ has hp₀ (he ▸ hea)
    have h₂ : p ≠ q₂ := fun he => hnot _ hbs hp₀ (he ▸ heb)
    exact (ite_eq_right h₁).trans (ite_eq_right h₂)
  have hcne {p : List T₀.Dart} (hdp : d ∉ p) : c ≠ p := fun he => hdp (he ▸ hd)
  have hextS₁ := hS₁ _ hv'.external
  have hextS₂ := hS₂ _ hv'.external
  refine ⟨R', ⟨hsimple, ?_, ?_, ?_, ?_, ?_, hconn⟩, hRo, by rwa [hR₁, hR₂], by rwa [hR₁, hR₂]⟩
  · obtain ⟨u, v, huv⟩ := List.append_of_mem hc
    rw [peel_holes_append hR huv hd, hp]
    have hold := hR.darts_disjoint
    rw [huv, List.pairwise_append, List.pairwise_cons] at hold
    obtain ⟨hu, ⟨hcv, hv₀⟩, huc⟩ := hold
    have hu' (p : List T₀.Dart) (hm : p ∈ u) : p ∈ h.holes ∧ d ∉ p :=
      ⟨huv ▸ List.mem_append_left _ hm,
        fun hdp => List.disjoint_left.mp (huc p hm c List.mem_cons_self) hdp hd⟩
    have hv'' (p : List T₀.Dart) (hm : p ∈ v) : p ∈ h.holes ∧ d ∉ p :=
      ⟨huv ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm),
        fun hdp => List.disjoint_left.mp (hcv p hm) hd hdp⟩
    rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
    refine ⟨hu, ⟨by simpa using hd₁₂, hv₀, fun p hp₀ p' hp' =>
      hnewold hp₀ (hv'' p' hp').1 (hv'' p' hp').2⟩, fun p hp₀ p' hp' => ?_⟩
    rcases List.mem_append.mp hp' with hp' | hp'
    · exact (hnewold hp' (hu' p hp₀).1 (hu' p hp₀).2).symm
    · exact huc p hp₀ p' (List.mem_cons_of_mem _ hp')
  · have hSo {p : List T₀.Dart} (hp₀ : p ∈ h.holes) (hdp : d ∉ p) {S : Set T₀.Face}
        (hS : S ⊆ R c) : Disjoint S (R p) :=
      (hR.disjoint c hc p hp₀ (hcne hdp)).mono_left hS
    intro p hp₀ p' hp' hpp
    rcases (hmem p).mp hp₀ with rfl | rfl | ⟨hp₀, hdp⟩ <;>
      rcases (hmem p').mp hp' with rfl | rfl | ⟨hp', hdp'⟩
    · exact (hpp rfl).elim
    · rwa [hR₁, hR₂]
    · rw [hR₁, hRo _ hp']
      exact hSo hp' hdp' hsub₁
    · rw [hR₁, hR₂]
      exact hdisj.symm
    · exact (hpp rfl).elim
    · rw [hR₂, hRo _ hp']
      exact hSo hp' hdp' hsub₂
    · rw [hR₁, hRo _ hp₀]
      exact (hSo hp₀ hdp hsub₁).symm
    · rw [hR₂, hRo _ hp₀]
      exact (hSo hp₀ hdp hsub₂).symm
    · rw [hRo _ hp₀, hRo _ hp']
      exact hR.disjoint p hp₀ p' hp' hpp
  · intro F
    constructor
    · intro hF
      have hFd : F ≠ T₀.leftFace d := fun he => hF (Or.inl he)
      obtain ⟨p, hp₀, hFp⟩ := (hR.cover F).mp fun hm => hF (Or.inr hm)
      by_cases hdp : d ∈ p
      · obtain rfl := hR.hole_unique hc hp₀ hd hdp
        rcases hunion.symm.subset ⟨hFp, hFd⟩ with hm | hm
        · exact ⟨q₁, hm₁, hR₁ ▸ hm⟩
        · exact ⟨q₂, hm₂, hR₂ ▸ hm⟩
      · exact ⟨p, (hmem p).mpr (Or.inr (Or.inr ⟨hp₀, hdp⟩)), hRo p hp₀ ▸ hFp⟩
    · rintro ⟨p, hp₀, hFp⟩ hF
      rcases (hmem p).mp hp₀ with rfl | rfl | ⟨hp₀, hdp⟩
      · exact hS₁ F hF (hR₁ ▸ hFp)
      · exact hS₂ F hF (hR₂ ▸ hFp)
      · rw [hRo p hp₀] at hFp
        rcases hF with rfl | hF
        · exact Set.disjoint_left.mp (hR.disjoint c hc p hp₀ (hcne hdp)) hfR hFp
        · exact (hR.cover F).mpr ⟨p, hp₀, hFp⟩ hF
  · intro p hp₀ x
    rcases (hmem p).mp hp₀ with rfl | rfl | ⟨hp₀, -⟩
    · rw [hR₁]
      exact hF₁.bound x
    · rw [hR₂]
      exact hF₂.bound x
    · rw [hRo p hp₀]
      exact hR.bound p hp₀ x
  · intro p hp₀ x hx hex
    rcases (hmem p).mp hp₀ with rfl | rfl | ⟨hp₀, -⟩
    · rw [hR₁]
      exact hF₁.eq_empty hextS₁ (hsimple _ hm₁) hx hex
    · rw [hR₂]
      exact hF₂.eq_empty hextS₂ (hsimple _ hm₂) hx hex
    · rw [hRo p hp₀]
      exact hR.trivial p hp₀ x hx hex

/-- **Event G.** When the third vertex of the new triangle is on the peeled hole `c`, the two new
holes have disjoint regions, whose union is the region of `c` without the new face. The regions of
the old holes are unchanged. -/
theorem IsRegions.peel_split (hR : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hne : after d c ≠ [T₀.edge d])
    (hG : ∃ e ∈ d :: after d c, T₀.origin e = T₀.origin (T₀.face (T₀.face d))) :
    let v := T₀.origin (T₀.face (T₀.face d))
    let q₁ := T₀.edge (T₀.face d) :: (after d c).takeWhile (T₀.origin · ≠ v)
    let q₂ := T₀.edge (T₀.face (T₀.face d)) :: (after d c).dropWhile (T₀.origin · ≠ v)
    ∃ R' : List T₀.Dart → Set T₀.Face, IsRegions (h.peel d) R' ∧ (∀ p ∈ h.holes, R' p = R p) ∧
      Disjoint (R' q₁) (R' q₂) ∧ R' q₁ ∪ R' q₂ = R c \ {T₀.leftFace d} :=
  peel_split_aux hR hv hc hd hne List.takeWhile_append_dropWhile.symm rfl rfl
    (peelHole_split hne hG)

/-- The regions of the holes exist after every step of peeling. -/
theorem IsRegions.exists_peel (hR : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) : ∃ R', IsRegions (h.peel d) R' := by
  by_cases hclose : after d c = [T₀.edge d]
  · exact ⟨R, hR.peel_close hv hc hd hclose⟩
  by_cases hG : ∃ e ∈ d :: after d c, T₀.origin e = T₀.origin (T₀.face (T₀.face d))
  · obtain ⟨R', hR', -⟩ := hR.peel_split hv hc hd hclose hG
    exact ⟨R', hR'⟩
  · exact ⟨_, hR.peel_new hv hc hd hclose hG⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
