/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Corollary26PrefixMass
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactTrajectory
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3LayerWords

/-!
# Coverage by the actual marked layer trajectories

A state is the ordered height word at a marked peel. The ordinary siblings
can be peeled between marked steps without altering the marked filling.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles Lemma13Geometry

/-- An accepted completion occurs before a marked step on a bad
first-contact trajectory with the given height word. -/
def HasContactPrefix (p R s : ℕ) (D : Annulus) (w : List ℕ) : Prop :=
  ∃ (C : ContactTrajectory p R s) (n : ℕ) (c : List C.original.coneDisk.Dart),
    n ≤ C.stop ∧ heights c = w ∧ MarkedIn C n c D ∧
      ∃ (i : ℕ) (hi : i < c.length),
        contactLayers.next C.original.coneDisk (C.state n) = some c[i]

/-- The peel index of a census state, with a default for unrealized words. -/
noncomputable def prefixPosition (w : List ℕ) : ℕ := (layerPosition w).getD 0

private theorem prefixPosition_eq {p R s : ℕ} {C : ContactTrajectory p R s} {n : ℕ}
    {c : List C.original.coneDisk.Dart} {w : List ℕ} (hw : heights c = w)
    (hc : c ∈ (C.state n).holes) {i : ℕ} (hi : i < c.length)
    (hd : contactLayers.next C.original.coneDisk (C.state n) = some c[i]) :
    prefixPosition w = i := by
  rw [← hw, prefixPosition, layerPosition_of_next hc hi hd]
  rfl

/-- A terminal code of an accepted completion passes the terminal ball test. -/
theorem contact_prefix_terminal {p R s m k : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    {w : List ℕ} {a : BoundedAnnuli (m + 1) k p}
    (ha : HasContactPrefix p R s (boundedRep a) w)
    (ht : (peelCode (shiftBoundedInnerEquiv (prefixPosition w) a)).isLeft) :
    BadTerminalBounded (shiftBoundedInnerEquiv (prefixPosition w) a) (R / 2) (2 * s) := by
  obtain ⟨C, n, c, hn, hw, hC, i, hi, hd⟩ := ha
  have hp := prefixPosition_eq hw hC.mem hi hd
  rw [hp] at ht ⊢
  have h := hC.terminal_code hR hs hn hi hd
  exact h.2 (h.1.mp ht)

/-- Growth takes an accepted completion to the updated word of its marked child. -/
theorem contact_prefix_growth {p R s m k : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    {w : List ℕ} {a : BoundedAnnuli (m + 1) k p}
    (ha : HasContactPrefix p R s (boundedRep a) w)
    {b : BoundedAnnuli m (k + 1) p}
    (hb : peelCode (shiftBoundedInnerEquiv (prefixPosition w) a) = .inr (.inl b)) :
    HasContactPrefix p R s (boundedRep b) (growWord w (prefixPosition w)) := by
  obtain ⟨C, n, c, hn, hw, hC, i, hi, hd⟩ := ha
  have hp := prefixPosition_eq hw hC.mem hi hd
  rw [hp] at hb ⊢
  have hlt : n + 1 ≤ C.stop := by
    have h := (hC.terminal_code hR hs hn hi hd).1
    rw [hb] at h
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne hn (fun he => by simpa using h.mpr he))
  obtain ⟨L, R', hc⟩ := List.append_of_mem hC.mem
  obtain ⟨G, hG, hm⟩ := hC.filling
  obtain ⟨d, F, hholes, hF, hFmark⟩ := explore_growth_code a contactLayers n hc hG hi hd hb
  have hword := growth_word_of_explore (P := contactLayers)
    (layersAlgorithm_isLayers reachableRegions 0)
    hc hi hd (by simpa only [List.append_assoc, List.singleton_append] using hholes)
  have hc' : d ∈ (C.state (n + 1)).holes := by
    rw [show (C.state (n + 1)).holes = _ from hholes]
    simp
  have hm' : MarkedIn C (n + 1) d (boundedRep b) := ⟨hc', F, hF, hFmark.trans hm⟩
  obtain ⟨n', _, hn', hC', j, hj, hd'⟩ := hm'.advance hlt
  exact ⟨C, n', d, hn', hword.trans (congrArg (fun l => growWord l i) hw), hC', j, hj, hd'⟩

/-- A split takes an accepted completion to its surviving child's ordered height word. -/
theorem contact_prefix_split {p R s m k : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    {w : List ℕ} {a : BoundedAnnuli (m + 1) k p}
    (ha : HasContactPrefix p R s (boundedRep a) w)
    {b : SplitCode m k p}
    (hb : peelCode (shiftBoundedInnerEquiv (prefixPosition w) a) = .inr (.inr b)) :
    HasContactPrefix p R s (boundedRep b.2.2.1)
      (splitWord w (prefixPosition w) k b.1.val b.2.1) := by
  obtain ⟨C, n, c, hn, hw, hC, i, hi, hd⟩ := ha
  have hp := prefixPosition_eq hw hC.mem hi hd
  rw [hp] at hb ⊢
  have hlt : n + 1 ≤ C.stop := by
    have h := (hC.terminal_code hR hs hn hi hd).1
    rw [hb] at h
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne hn (fun he => by simpa using h.mpr he))
  obtain ⟨L, R', hc⟩ := List.append_of_mem hC.mem
  obtain ⟨G, hG, hm⟩ := hC.filling
  obtain ⟨d, e, F, hholes, hF, hFmark, hS⟩ := explore_split_code a contactLayers n hc hG hi hd hb
  have hdk : d.length = k - b.1.val :=
    hF.length.trans ((boundedRep b.2.2.1).coneDisk_perimeter.trans (boundedRep_size _).2.1)
  have hek : e.length = b.1.val + 1 := by
    obtain ⟨_, hfill⟩ := isFilling_iff.mp hS
    exact hfill.length.trans (Counting.out_spec b.2.2.2.2).2.1
  have hword := split_word_of_explore hc hi hd hdk hek b.2.1 hholes
  have hc' : d ∈ (C.state (n + 1)).holes := by
    rw [show (C.state (n + 1)).holes = _ from hholes]
    split <;> simp
  have hm' : MarkedIn C (n + 1) d (boundedRep b.2.2.1) := ⟨hc', F, hF, hFmark.trans hm⟩
  obtain ⟨n', _, hn', hC', j, hj, hd'⟩ := hm'.advance hlt
  exact ⟨C, n', d, hn', hword.trans (congrArg (fun l => splitWord l i k b.1.val b.2.1) hw),
    hC', j, hj, hd'⟩

/-- The prefix census whose accepted annuli are represented in actual layer
trajectories. -/
noncomputable def actualPrefixCensus {p R s : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s) :
    PrefixCensus p (R / 2) (2 * s) where
  State _ _ := List ℕ
  accepted w := Finset.univ.filter fun a => HasContactPrefix p R s (boundedRep a) w
  position := prefixPosition
  grow w := growWord w (prefixPosition w)
  split {_ k} w j o _ := splitWord w (prefixPosition w) k j.val o
  terminal_ok _ _ ha ht := contact_prefix_terminal hR hs (Finset.mem_filter.mp ha).2 ht
  grow_ok _ _ ha _ hb := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, contact_prefix_growth hR hs (Finset.mem_filter.mp ha).2 hb⟩
  split_ok _ _ ha _ hb := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, contact_prefix_split hR hs (Finset.mem_filter.mp ha).2 hb⟩

private theorem initial_contact_prefix {p R s m : ℕ} (a : BoundedAnnuli m 1 p)
    (ha : a.2.1 ∈ contactCensus a.1.val p R s) :
    HasContactPrefix p R s (boundedRep a) [0] := by
  let A := boundedRep a
  have h₁ : A.innerPerimeter = 1 := (boundedRep_size a).2.1
  have hP : contactLayers.IsLayers := layersAlgorithm_isLayers reachableRegions 0
  have hfar : ¬ ∀ z ∈ A.boundaryVertices,
      R / 3 < A.graph.dist (A.origin A.innerRoot) z := fun h => ha.2 ⟨ha.1, h⟩
  obtain ⟨n, d, x, hn, hd, hx, hnew, hold⟩ := A.exists_first_touch contactLayers hP h₁ hfar
  let C : ContactTrajectory p R s :=
    ⟨A, (boundedRep_size a).2.2, h₁, ha.1, n, d, x, hn, hd, hx, hnew, hold⟩
  let c := A.coneDisk.boundary
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have hfill : FillingMap c A.coneDisk id :=
    fillingMap_of_embedding Function.injective_id (List.map_id c) (fun _ => rfl) (fun _ _ => rfl)
  have hmark : MarkedIn C 0 c A := ⟨List.mem_singleton_self c, id, hfill, rfl⟩
  have hlength : c.length = 1 := (length_boundary A.coneDisk.toRootedMap).trans
    (A.coneDisk_perimeter.trans h₁)
  have hword : heights c = [0] := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlength
    have hmem : u ∈ c := hu.symm ▸ List.mem_singleton_self u
    rw [hu, heights, List.map_singleton, height_boundary A.coneDisk.perimeter_pos hmem]
  obtain ⟨j, _, hj, hJ, i, hi, hnext⟩ := hmark.advance (Nat.zero_le _)
  exact ⟨C, j, c, hj, hword, hJ, i, hi, hnext⟩

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26

open Annulus

/-- Every finite first-contact census is covered by the actual prefix
census starting from the monogon of height zero. -/
theorem contactPrefixCoverage : ContactPrefixCoverage := by
  intro p R s _ hR hs
  refine ⟨actualPrefixCensus hR hs, fun m => ⟨[0], ?_⟩⟩
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, initial_contact_prefix a ha⟩

/-- The first-contact census and the no-contact estimate give Corollary 26
using H2 for the UIPT root-volume lower tail. -/
theorem corollary26_of_h2 (h : H2) : PlanarMapsGrowthFragmentations.Corollary26 :=
  corollary26_of_h2_of_contact_mass h (contactMassBound_of_prefixCoverage contactPrefixCoverage)

end PlanarMapsGrowthFragmentations.StageB.Corollary26
