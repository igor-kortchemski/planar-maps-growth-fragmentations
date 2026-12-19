/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3MarkedPrefix
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ActualContact
public import PlanarMapsGrowthFragmentations.StageB.AnnulusOpeningIso

/-!
# Trajectories up to first contact

A marked filling can be followed across intervening peels up to the
next step on its contour.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone Counting PeelingD2 WithHoles Amplification

/-- The layer algorithm used for the contact census. -/
noncomputable def contactLayers := layersAlgorithm reachableRegions 0

/-- An original bad monogon annulus and its first contact before the cutoff. -/
structure ContactTrajectory (p R s : ℕ) where
  original : Annulus
  perimeter : original.perimeter = p
  monogon : original.innerPerimeter = 1
  small : (vertexBall original.graph (original.origin original.innerRoot) R).ncard ≤ s ^ 4
  stop : ℕ
  dart : original.coneDisk.Dart
  vertex : original.Vertex
  beforeCutoff : (stop : WithTop ℕ) < contactLayers.theta (R / 3) original.coneDisk
  next : contactLayers.next original.coneDisk
    (contactLayers.explore original.coneDisk stop) = some dart
  outer : vertex ∈ original.boundaryVertices
  touched : original.coneVertex vertex ∈
    (contactLayers.explore original.coneDisk (stop + 1)).vertices
  untouched : ∀ z ∈ original.boundaryVertices,
    original.coneVertex z ∉ (contactLayers.explore original.coneDisk stop).vertices

/-- The revealed state at time n on a contact trajectory. -/
noncomputable def ContactTrajectory.state {p R s : ℕ} (C : ContactTrajectory p R s) (n : ℕ) :=
  contactLayers.explore C.original.coneDisk n

theorem ContactTrajectory.reachable {p R s : ℕ} (C : ContactTrajectory p R s) (n : ℕ) :
    (C.state n).Reachable := explore_reachable _ _ _

theorem ContactTrajectory.untouched_of_le {p R s : ℕ} (C : ContactTrajectory p R s)
    {n : ℕ} (hn : n ≤ C.stop) :
    ∀ z ∈ C.original.boundaryVertices, C.original.coneVertex z ∉ (C.state n).vertices := by
  intro z hz hmem
  apply C.untouched z hz
  obtain ⟨d, hd, he⟩ := hmem
  exact ⟨d, explore_sides_mono _ _ hn hd, he⟩

/-- A marked contour with its rooted annular filling. -/
structure MarkedIn {p R s : ℕ} (C : ContactTrajectory p R s)
    (n : ℕ) (c : List C.original.coneDisk.Dart) (D : Annulus) : Prop where
  mem : c ∈ (C.state n).holes
  filling : ∃ G, FillingMap c D.coneDisk G ∧ G D.coneMark = C.original.coneMark

/-- At the final step the marked contour has to be the one selected. -/
theorem MarkedIn.selected_at_stop {p R s : ℕ} {C : ContactTrajectory p R s}
    {c : List C.original.coneDisk.Dart} {D : Annulus}
    (h : MarkedIn C C.stop c D) : C.dart ∈ c := by
  obtain ⟨q, hq, hdq, K, hcut⟩ :=
    C.original.first_touch_coneRegion contactLayers C.next C.outer C.touched C.untouched
  obtain ⟨G, hG, hm⟩ := h.filling
  obtain ⟨F, hF, hm'⟩ := K.uncapped_isFilling hcut
  obtain ⟨R, hR⟩ := reachableRegions C.original.coneDisk _ (C.reachable C.stop)
  have he := marked_hole_unique hR (valid_of_reachable (C.reachable C.stop)) h.mem hq
    hG hF (hm.trans hm'.symm)
  exact he.symm ▸ hdq

/-- An ordinary or marked filling keeps the same contour and embedding
through any sequence of peels that avoids its contour. -/
theorem fillingMap_explore_of_avoided {T S : Triangulation} (P : PeelingAlgorithm)
    {n j : ℕ} (hnj : n ≤ j) {c : List T.Dart} (hc : c ∈ (P.explore T n).holes)
    {G : S.Dart → T.Dart} (hG : FillingMap c S G)
    (havoid : ∀ t, n ≤ t → t < j → ∀ d ∈ c, P.next T (P.explore T t) ≠ some d) :
    c ∈ (P.explore T j).holes ∧ FillingMap c S G := by
  induction j, hnj using Nat.le_induction with
  | base => exact ⟨hc, hG⟩
  | succ j hj ih =>
    have hmem := ih (fun t hnt ht => havoid t hnt (by omega))
    cases hd : P.next T (P.explore T j) with
    | none =>
      rw [Proposition3Finite.explore_succ_of_stop P T j hd]
      exact hmem
    | some d =>
      rw [Proposition3Finite.explore_succ_of_next P T j hd]
      exact fillingMap_mem_peel_of_not_mem hmem.1 (fun hm => havoid j hj (by omega) d hm hd) hG

/-- Advance through peels in other holes until the next peel on the marked
contour. The embedded filling and its contour persist during the wait. -/
theorem MarkedIn.advance {p R s : ℕ} {C : ContactTrajectory p R s}
    {n : ℕ} (hn : n ≤ C.stop) {c : List C.original.coneDisk.Dart}
    {D : Annulus} (h : MarkedIn C n c D) :
    ∃ j, n ≤ j ∧ j ≤ C.stop ∧ MarkedIn C j c D ∧
      ∃ (i : ℕ) (hi : i < c.length),
        contactLayers.next C.original.coneDisk (C.state j) = some c[i] := by
  let selects (j : ℕ) := ∃ d ∈ c, contactLayers.next C.original.coneDisk (C.state j) = some d
  obtain ⟨G, hG, hm⟩ := h.filling
  have hwait (j : ℕ) (hj : n ≤ j) (hno : ∀ t, n ≤ t → t < j → ¬ selects t) :
      MarkedIn C j c D :=
    ⟨(fillingMap_explore_of_avoided contactLayers hj h.mem hG
      (fun t hnt ht d hd he => hno t hnt ht ⟨d, hd, he⟩)).1, G, hG, hm⟩
  have hex : ∃ j, n ≤ j ∧ j ≤ C.stop ∧ selects j := by
    by_contra hb
    have hlast := hwait C.stop hn (fun t hnt ht hs => hb ⟨t, hnt, ht.le, hs⟩)
    exact hb ⟨C.stop, hn, le_rfl, C.dart, hlast.selected_at_stop, C.next⟩
  let j := Nat.find hex
  have hj : n ≤ j ∧ j ≤ C.stop ∧ selects j := Nat.find_spec hex
  have hJ := hwait j hj.1 (fun t hnt ht hs => Nat.find_min hex ht ⟨hnt, by omega, hs⟩)
  obtain ⟨d, hd, he⟩ := hj.2.2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  exact ⟨j, hj.1, hj.2.1, hJ, i, hi, he⟩

/-- Two-rooted isomorphisms preserve the outer-boundary test for the
third vertex at the inner root. -/
theorem third_outer_iff_iso {D E : Annulus} (h : D.Iso E) :
    D.origin D.deleted.t2.val ∈ D.boundaryVertices ↔
      E.origin E.deleted.t2.val ∈ E.boundaryVertices := by
  obtain ⟨f, hf⟩ := h
  have ht : f.darts D.deleted.t2.val = E.deleted.t2.val := by
    rw [D.deleted_t2_val, f.face, f.face, hf, E.deleted_t2_val]
  have hvertex (d : D.Dart) :
      f.vertices (D.origin d) = E.origin (f.darts d) := f.vertices_origin d
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨f.darts d, ?_, (f.external_iff d).mp he⟩
    rw [← hvertex, hd, hvertex, ht]
  · rintro ⟨d, hd, he⟩
    obtain ⟨a, rfl⟩ := f.darts.surjective d
    refine ⟨a, f.vertices.injective ?_, (f.external_iff a).mpr he⟩
    rw [hvertex, hvertex, ht]
    exact hd

/-- The marked filling in an actual prefix can be rooted at the selected
dart and compared to the canonical annulus embedded in the original map. -/
theorem MarkedIn.selected_projection {p R s : ℕ} {C : ContactTrajectory p R s}
    {n : ℕ} (hn : n ≤ C.stop) {c : List C.original.coneDisk.Dart}
    {D : Annulus} (h : MarkedIn C n c D) {i : ℕ} (hi : i < c.length) :
    ∃ (U : Annulus) (e : U.graph →g C.original.graph),
      U.Iso (D.shiftInner i) ∧ Function.Injective e ∧
      C.original.coneVertex (e (U.origin U.deleted.t2.val)) =
        C.original.coneDisk.origin (C.original.coneDisk.face (C.original.coneDisk.face c[i])) ∧
      ∀ x, e x ∈ C.original.boundaryVertices ↔ x ∈ U.boundaryVertices := by
  obtain ⟨S, hS⟩ := reachableRegions C.original.coneDisk _ (C.reachable n)
  have hv := valid_of_reachable (C.reachable n)
  obtain ⟨b, hb, K, hcut⟩ :=
    C.original.exists_coneRegion_of_outer_absent (C.reachable n) hS (C.untouched_of_le hn)
  obtain ⟨G, hG, hm⟩ := h.filling
  obtain ⟨F, hF, hm'⟩ := K.uncapped_isFilling hcut
  have he := marked_hole_unique hS hv hb h.mem hF hG (hm'.trans hm.symm)
  subst b
  obtain ⟨e, he, hthird, houter⟩ := shifted_uncapped_projection K hcut hi
  exact ⟨_, e, shiftInner_iso (annulus_iso_of_marked_filling K.encloses hF hG
    (hm'.trans hm.symm)) i, he, hthird, houter⟩

/-- At any marked peel, the terminal tag occurs exactly at the first contact.
At that step the opened annulus satisfies the small-ball test. -/
theorem MarkedIn.terminal_code {p R s m k : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    {C : ContactTrajectory p R s} {n : ℕ} (hn : n ≤ C.stop)
    {c : List C.original.coneDisk.Dart} {a : BoundedAnnuli (m + 1) k p}
    (h : MarkedIn C n c (boundedRep a)) {i : ℕ} (hi : i < c.length)
    (hd : contactLayers.next C.original.coneDisk (C.state n) = some c[i]) :
    let b := shiftBoundedInnerEquiv i a
    ((peelCode b).isLeft ↔ n = C.stop) ∧
      (n = C.stop → BadTerminalBounded b (R / 2) (2 * s)) := by
  let b := shiftBoundedInnerEquiv i a
  obtain ⟨U, e, hiso, he, hthird, houter⟩ := h.selected_projection hn hi
  have hB : (boundedRep b).Iso ((boundedRep a).shiftInner i) :=
    Quotient.exact (Quotient.out_eq b.2.1.val)
  have hU : U.Iso (boundedRep b) := Annulus.isoSetoid.iseqv.trans hiso
    (Annulus.isoSetoid.iseqv.symm hB)
  have hout : e (U.origin U.deleted.t2.val) ∈ C.original.boundaryVertices ↔ n = C.stop := by
    constructor
    · intro hx
      by_contra hne
      apply C.untouched_of_le (show n + 1 ≤ C.stop by omega) _ hx
      rw [show C.state (n + 1) = (C.state n).peel c[i] from
        Proposition3Finite.explore_succ_of_next _ _ _ hd,
        vertices_peel (valid_of_reachable (C.reachable n)) h.mem (List.getElem_mem hi), hthird]
      exact Set.mem_insert _ _
    · rintro rfl
      have hdd : C.dart = c[i] := Option.some.inj (C.next.symm.trans hd)
      have hx := C.original.first_touch_eq_third contactLayers C.next C.touched
        (C.untouched _ C.outer)
      rw [hdd, ← hthird] at hx
      exact (C.original.coneVertex.injective hx) ▸ C.outer
  change ((peelCode b).isLeft ↔ n = C.stop) ∧ _
  refine ⟨(peelCode_isLeft_iff b).trans ((third_outer_iff_iso hU).symm.trans
    ((houter _).symm.trans hout)), ?_⟩
  rintro rfl
  let x := e (U.origin U.deleted.t2.val)
  have hx : x ∈ C.original.boundaryVertices := hout.mpr rfl
  have hcontact := Classical.choice (firstContact_of_outer U ((houter _).mp hx))
  have hdd : C.dart = c[i] := Option.some.inj (C.next.symm.trans hd)
  have htx := C.original.first_touch_eq_third contactLayers C.next C.touched
    (C.untouched _ C.outer)
  rw [hdd, ← hthird] at htx
  have hxx : C.vertex = x := C.original.coneVertex.injective htx
  have hdist :=
    (C.original.first_touch_dist contactLayers (layersAlgorithm_isLayers reachableRegions 0)
      C.monogon C.beforeCutoff C.outer C.touched C.untouched).1
  rw [hxx] at hdist
  have hper : 1 < (U.openContact hcontact).perimeter := by
    rw [U.openContact_perimeter]
    have hsize := hU.size
    have hp := (boundedRep_size b).2.2
    have hp' : 1 ≤ U.perimeter := by
      exact Nat.card_pos_iff.mpr ⟨⟨⟨U.edge U.root, rfl⟩⟩, inferInstance⟩
    omega
  exact badTerminalBounded_of_representative b hU hcontact
    (contact_smallBall_of_embedding hcontact e he (C.original.origin C.original.innerRoot)
      hs (by change C.original.graph.dist (C.original.origin C.original.innerRoot) x + R / 2 ≤ R
             omega) C.small hper)

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
