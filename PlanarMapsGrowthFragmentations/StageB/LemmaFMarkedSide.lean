/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTwoPhase
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCertificate
public import PlanarMapsGrowthFragmentations.StageB.LemmaFSideLaw

/-!
# Geometry of a marked side polygon
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles PeelingD2 StatefulPeeling Proposition3Finite

/-- A side index returned by the trial is on the peeled state's hole list.
The marked contour has target perimeter and its entire boundary is certified. -/
theorem activeSideIndex_certificate {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {x : T.Vertex} {s : IntervalState} (hs : s.ValidAt H x)
    {c : List T.Dart} {d : T.Dart} {j scale side : ℕ}
    (hc : H.holes[s.hole]? = some c) (hd : c[j]? = some d) (hj : s.labels[j]? = some .low)
    (hmark : activeSideIndex s (s.hole, j) scale (event d (after d c)) = some side) :
    ∃ a : List T.Dart, (H.peel d).holes[side]? = some a ∧
      scale ^ 2 ≤ a.length ∧ a.length ≤ 3 * scale ^ 2 ∧
      ∀ v ∈ a.map T.origin, ∃ n ≤ s.depth + 1, RevealedPath (H.peel d) x n v := by
  obtain ⟨a, f, ha, hl, _, _, hcert⟩ := hs
  have heq : a = c := Option.some.inj (ha.symm.trans hc)
  subst a
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hcm := List.mem_iff_getElem?.mpr ⟨_, hc⟩
  have hdm := List.mem_iff_getElem?.mpr ⟨_, hd⟩
  have hsimple := hR.simple c hcm
  have hrot := rotate_labels hsimple hd f
  rw [← hl] at hrot
  have htail : (s.labels.rotate j).drop 1 = ((after d c).map T.origin).map f := by
    rw [hrot]
    rfl
  have hindex : s.hole < H.holes.length := (List.getElem?_eq_some_iff.mp hc).1
  have hholes : H.holes = H.holes.take s.hole ++ c :: H.holes.drop (s.hole + 1) := by
    have hh := List.take_append_drop s.hole H.holes
    rw [List.drop_eq_getElem_cons hindex, (List.getElem?_eq_some_iff.mp hc).2] at hh
    exact hh.symm
  have hpref : (H.holes.take s.hole).length = s.hole := by
    simp [Nat.min_eq_left hindex.le]
  have hlen : s.labels.length = (after d c).length + 1 := by
    have hh := congrArg List.length hrot
    simpa [Nat.add_comm] using hh
  have hpath (v : T.Vertex) (hv : (f v).active = true) :
      ∃ n ≤ s.depth + 1, RevealedPath (H.peel d) x n v := by
    have hh := hcert v
    cases hv' : f v <;> rw [hv'] at hh hv
    · contradiction
    · obtain ⟨n, hn, hpath⟩ := hh
      exact ⟨n, hn.trans (Nat.le_succ _), hpath.peel d⟩
    · obtain ⟨n, hn, hpath⟩ := hh
      exact ⟨n, hn, hpath.peel d⟩
  cases he : event d (after d c) with
  | grow => simp [he, activeSideIndex] at hmark
  | close => simp [he, activeSideIndex] at hmark
  | split k =>
    rw [he, activeSideIndex] at hmark
    dsimp only at hmark
    let loss := s.labels.length - 1 - k
    by_cases hright : 2 * k + 1 < s.labels.length
    · rw [ite_eq_left hright] at hmark
      split at hmark
      swap
      · contradiction
      rename_i hwindow
      obtain rfl := Option.some.inj hmark
      obtain ⟨a, b, hab, hlen', hactive⟩ :=
        split_active_forward_child (active := fun v => (f v).active = true) hH hcm hdm he
          (by omega) (fun v hv => by
            have hh := List.all_eq_true.mp hwindow.2.2
            rw [htail, ← List.map_take] at hh
            exact hh _ (List.mem_map_of_mem hv))
      refine ⟨a, ?_, by omega, by omega, fun v hv => hpath v (hactive v hv)⟩
      rw [peel_holes_append hR hholes hdm, hab, List.append_assoc, List.getElem?_append_right
        (by omega : (H.holes.take s.hole).length ≤ s.hole), hpref]
      simp
    · rw [ite_eq_right hright] at hmark
      change (if 2 * loss + 1 < s.labels.length then _ else _) = some side at hmark
      split at hmark
      swap
      · contradiction
      rename_i hleft
      split at hmark
      swap
      · contradiction
      rename_i hwindow
      obtain rfl := Option.some.inj hmark
      have hloss : loss = (after d c).length - k := by dsimp [loss]; omega
      have hpe : event d (after d c) = .split ((after d c).length - loss) := by
        have hK := event_admissible hdm
        rw [he] at hK
        change k < c.length at hK
        have hC : c.length = s.labels.length := by simp [hl]
        rw [he, hloss]
        congr 1
        omega
      have hhead : (f (T.origin d)).active = true := by
        rw [hl, List.map_map, List.getElem?_map, hd] at hj
        have hf : f (T.origin d) = .low := Option.some.inj hj
        simp [hf, Label.active]
      obtain ⟨a, b, hab, hlen', hactive⟩ :=
        split_active_backward_child (active := fun v => (f v).active = true)
          hH hcm hdm (k := loss) (by omega) hpe hhead (fun v hv => by
            have hh := List.all_eq_true.mp hwindow.2.2
            rw [htail, ← List.map_reverse, ← List.map_take] at hh
            exact hh _ (List.mem_map_of_mem hv))
      refine ⟨b, ?_, by omega, by omega, fun v hv => hpath v (hactive v hv)⟩
      rw [peel_holes_append hR hholes hdm, hab, List.append_assoc, List.getElem?_append_right
        (by omega : (H.holes.take s.hole).length ≤ s.hole + 1), hpref]
      simp

/-- If all holes except the selected side remain unchanged, the side's interior
has been fully exposed. -/
theorem inside_subset_of_side_removed {T : Triangulation} {H J : WithHoles T.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hstart : H.holes = L ++ c :: R) (hstop : J.holes = L ++ R) :
    T.inside c ⊆ J.faces := by
  obtain ⟨A, hA⟩ := reachableRegions T H hH
  obtain ⟨B, hB⟩ := reachableRegions T J hJ
  have hc : c ∈ H.holes := by rw [hstart]; simp
  intro F hF
  by_contra hn
  obtain ⟨u, hu, hFu⟩ := (hB.cover F).mp hn
  have hu' : u ∈ L ++ R := hstop ▸ hu
  have huH : u ∈ H.holes := by
    rw [hstart]
    simp only [List.mem_append, List.mem_cons] at hu' ⊢
    tauto
  have hne : c ≠ u := by
    intro he
    have hc' : c ≠ [] := (valid_of_reachable hH).nonempty c hc
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c hc'
    have hdis := hA.darts_disjoint
    rw [hstart] at hdis
    have hdj : List.Disjoint c c := by
      subst u
      rw [List.mem_append] at hu'
      rcases hu' with hL | hR
      · exact (List.pairwise_append.mp hdis).2.2 c hL c (by simp)
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp hdis).2.1).1 c hR
    exact (List.disjoint_left.mp hdj hd) hd
  rw [hA.inside_eq (valid_of_reachable hH).external hc] at hF
  rw [← hB.inside_eq (valid_of_reachable hJ).external hu,
    hA.inside_eq (valid_of_reachable hH).external huH] at hFu
  exact Set.disjoint_left.mp (hA.disjoint c hc u huH hne) hF hFu

/-- After fully revealing the marked side, a large filling of bounded height
gives the required exposed-vertex count at the sum of the two radii. -/
theorem removed_side_certifies {T : Triangulation} [Finite T.Dart]
    {H J : WithHoles T.toRootedMap} (hH : H.Reachable) (hJ : J.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hstart : H.holes = L ++ c :: R) (hstop : J.holes = L ++ R) (hmono : H.faces ⊆ J.faces)
    {t : Triangulation} (hf : T.IsFilling c t) {s r b : ℕ} {x : T.Vertex}
    (hlarge : s ^ 4 < t.innerVertices) (hh : ∀ v, t.height v ≤ b)
    (hboundary : ∀ d ∈ c, ∃ n ≤ r, RevealedPath J x n (T.origin d)) :
    s ^ 4 < {v ∈ J.vertices | ∃ n ≤ r + b, RevealedPath J x n v}.ncard := by
  obtain ⟨A, hA⟩ := reachableRegions T H hH
  have hv := valid_of_reachable hH
  have hc : c ∈ H.holes := by rw [hstart]; simp
  have hvis (d : T.Dart) (hd : d ∈ c) : d ∈ J.sides ∨ T.edge d ∈ J.sides :=
    Or.inr (hmono (hv.right_side c hc d hd))
  exact hlarge.trans_le (full_filling_certificate (hA.encloses hv.external hc) hf
    (inside_subset_of_side_removed hH hJ hstart hstop) hvis hboundary hh)

/-- A mark made by an actual trial step selects a fully certified side contour of
the target perimeter. The boundary radius is read just before that step. -/
theorem twoPhasePolicy_marked_certificate (limits : TrialLimits) (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {i : ℕ} {root : T.Dart} (hi : T.boundary[i]? = some root)
    {n side : ℕ} (hstep : let P := twoPhasePolicy limits i
      (P.selected (P.run T n).1 (P.run T n).2).isSome)
    (hmark : ((twoPhasePolicy limits i).run T (n + 1)).2.stage = .marked side) :
    let P := twoPhasePolicy limits i
    ∃ c : List T.Dart, (P.run T (n + 1)).1.holes[side]? = some c ∧
      limits.scale ^ 2 ≤ c.length ∧ c.length ≤ 3 * limits.scale ^ 2 ∧
      ∀ v ∈ c.map T.origin, ∃ k ≤ (P.run T n).2.contour.depth + 1,
        RevealedPath (P.run T (n + 1)).1 (T.origin root) k v := by
  let P := twoPhasePolicy limits i
  change (P.selected (P.run T n).1 (P.run T n).2).isSome at hstep
  change (P.run T (n + 1)).2.stage = .marked side at hmark
  have hv := twoPhasePolicy_valid limits hbar hi n
  change (P.run T n).2.contour.ValidAt (P.run T n).1 (T.origin root) at hv
  obtain ⟨⟨c, d⟩, hsel⟩ := Option.isSome_iff_exists.mp hstep
  obtain ⟨p, hp, hpos⟩ := Option.bind_eq_some_iff.mp hsel
  change (P.run T n).2.choose limits = some p at hp
  have hfst := (TrialState.choose_low hp).1
  have hj := TrialState.choose_label hp
  obtain ⟨a, ha, hz⟩ := Option.bind_eq_some_iff.mp hpos
  obtain ⟨b, hb, hcd⟩ := Option.map_eq_some_iff.mp hz
  have h₁ : a = c := congrArg Prod.fst hcd
  have h₂ : b = d := congrArg Prod.snd hcd
  subst a b
  rw [hfst] at ha
  have harg : p = ((P.run T n).2.contour.hole, p.2) := Prod.ext hfst rfl
  let e := event d (after d c)
  have he : (P.run T (n + 1)).2 = (P.run T n).2.update limits p e := by
    rw [Policy.run]
    cases hr : P.run T n with
    | mk H s =>
      rw [hr] at hp hpos
      change s.choose limits = some p at hp
      change atPosition H p = some (c, d) at hpos
      simp only [P, twoPhasePolicy, hp, hpos]
      rfl
  rw [he] at hmark
  have hm : activeSideIndex (P.run T n).2.contour p limits.scale e = some side := by
    cases hstage : (P.run T n).2.stage with
    | grow k =>
      simp only [TrialState.update, hstage] at hmark
      split at hmark <;> contradiction
    | search k =>
      simp only [TrialState.update, hstage] at hmark
      split at hmark
      · rename_i j hz
        cases hmark
        exact hz
      · contradiction
    | marked j => simp [TrialState.choose, hstage] at hp
  rw [harg] at hm
  dsimp only
  rw [P.run_succ_of_selected hsel]
  exact activeSideIndex_certificate (P.run_reachable T n) hv ha hb hj hm

end LemmaF
end PlanarMapsGrowthFragmentations
