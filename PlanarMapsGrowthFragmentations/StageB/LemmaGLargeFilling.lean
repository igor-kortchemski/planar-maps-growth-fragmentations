/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGReservoir
public import PlanarMapsGrowthFragmentations.Proofs.Corollary4

/-!
# Inserting a fresh disk at the large-hole stopping line
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingAlgorithm PeelingD2 WithHoles MartingaleNode Proposition3Finite Counting

private def fillingGraphHom {T U : Triangulation} {c : List T.Dart} {f : U.Dart → T.Dart}
    (hf : FillingMap c U f) (hc : Encloses T.toRootedMap c) : U.graph →g T.graph where
  toFun := Quotient.lift (fun d => T.origin (f d)) fun _ _ h =>
    (hf.origin_eq_iff hc).mp (Quotient.sound h)
  map_rel' := by
    intro x y
    refine Quotient.inductionOn₂ x y fun d e h => ?_
    change T.graph.Adj (T.origin (f d)) (T.origin (f e))
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun hne => h.1 ((hf.origin_eq_iff hc).mpr hne), ?_⟩
    have hh (a b : U.Dart) (h : ∃ g : U.Dart, U.origin g = U.origin a ∧
        U.target g = U.origin b) :
        ∃ g : T.Dart, T.origin g = T.origin (f a) ∧ T.target g = T.origin (f b) := by
      obtain ⟨g, hg, hg'⟩ := h
      exact ⟨f g, (hf.origin_eq_iff hc).mp hg,
        by simpa only [RootedMap.target, hf.edge] using (hf.origin_eq_iff hc).mp hg'⟩
    exact h.2.imp (hh d e) (hh e d)

/-- A small ambient root ball forces failure of the reservoir policy inside any fresh filling
whose boundary lies within the first part of the radius budget. -/
theorem filling_failure_of_rootSmallBall {T U : Triangulation} [Finite T.Dart] [Finite U.Dart]
    {c : List T.Dart} (hc : Encloses T.toRootedMap c) (hu : T.IsFilling c U)
    {r R s p : ℕ} (hr : r ≤ R) {b : ℝ} (E : LemmaF.ReservoirExploration p 0 (R - r) s b)
    (hp : U.perimeter = p) (hbound : ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r)
    (hbad : T ∈ rootSmallBall R s) : U ∈ E.failure := by
  obtain ⟨f, hf⟩ := isFilling_iff.mp hu
  let g := fillingGraphHom hf hc
  have hgi : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun d e h => ?_)
    exact (hf.origin_eq_iff hc).mpr h
  have hroot : f U.root ∈ c := hf.boundary ▸ List.mem_map_of_mem (RootStep.root_mem_boundary U)
  have hdist (x y : U.Vertex) : T.graph.dist (g x) (g y) ≤ U.graph.dist x y := by
    obtain ⟨q, hq⟩ := (graph_reachable x y).exists_walk_length_eq_dist
    simpa [hq] using SimpleGraph.dist_le (q.map g)
  have hs : Set.MapsTo g {x : U.Vertex | U.graph.dist (U.origin U.root) x ≤ R - r}
      {x : T.Vertex | T.graph.dist (T.origin T.root) x ≤ R} := by
    intro x hx
    have h₀ : T.graph.dist (T.origin T.root) (g (U.origin U.root)) ≤ r := hbound _ hroot
    have h₁ := (hdist (U.origin U.root) x).trans hx
    have h₂ := (graph_reachable (T.origin T.root) (g (U.origin U.root))).dist_triangle_left (g x)
    change T.graph.dist (T.origin T.root) (g x) ≤ R
    omega
  have hsmall : {x : U.Vertex | U.graph.dist (U.origin U.root) x ≤ R - r}.ncard ≤ s ^ 4 := by
    let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
    exact (Set.ncard_le_ncard_of_injOn g hs hgi.injOn).trans hbad
  have hhead : U.boundary[0]? = some U.root := by rw [RootStep.boundary_eq_root_cons]; rfl
  have hcert := E.certifies U inferInstance hp U.root hhead
  let H := E.policy.run U (E.terminalTime U)
  change (E.reservoir H.2 (H.1.holes.map List.length)).isSome
  cases he : E.reservoir H.2 (H.1.holes.map List.length) with
  | some j => rfl
  | none =>
    change (match E.reservoir H.2 (H.1.holes.map List.length) with
      | none => s ^ 4 < {v ∈ H.1.vertices |
          ∃ j ≤ R - r, LemmaF.RevealedPath H.1 (U.origin U.root) j v}.ncard
      | some j => ∃ C : List U.Dart, H.1.holes[j]? = some C ∧ b * (s : ℝ) ^ 2 ≤ C.length) at hcert
    rw [he] at hcert
    have hsub : {v ∈ H.1.vertices |
        ∃ j ≤ R - r, LemmaF.RevealedPath H.1 (U.origin U.root) j v} ⊆
        {v : U.Vertex | U.graph.dist (U.origin U.root) v ≤ R - r} :=
      fun _ ⟨_, j, hj, hpath⟩ => hpath.dist_le.trans hj
    let : Finite U.Vertex := inferInstanceAs (Finite (Quotient _))
    exact (not_lt_of_ge ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans hsmall) hcert).elim

private def largeClass (A : PeelingAlgorithm) (r m : ℕ) (L : ℝ) (W : Triangulation) :
    Set Triangulation :=
  let τ := stoppingLine A r m L
  {T | Finite T.Dart ∧ T.perimeter = 1 ∧ τ T ≠ ⊤ ∧
    (A.exploreAt W (τ W)).Same (A.exploreAt T (τ T))}

private theorem largeClass_change {A : PeelingAlgorithm} {r m : ℕ} {L : ℝ}
    {T W : Triangulation} (h : T ∈ largeClass A r m L W) :
    largeClass A r m L W = largeClass A r m L T := by
  let τ := stoppingLine A r m L
  have hv (U : Triangulation) : Valid (A.exploreAt U (τ U)) :=
    valid_of_reachable (explore_reachable A U _)
  have hWT := h.2.2.2
  ext U
  change (_ ∧ _ ∧ _ ∧ (A.exploreAt W (τ W)).Same (A.exploreAt U (τ U))) ↔
    (_ ∧ _ ∧ _ ∧ (A.exploreAt T (τ T)).Same (A.exploreAt U (τ U)))
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨same_trans (hv T) (same_symm (hv W) (hv T) hWT), same_trans (hv W) hWT⟩)))

private theorem largeClass_history_eq {A : PeelingAlgorithm} (hA : A.IsLayers) {r m : ℕ}
    {L : ℝ} {W : Triangulation} {k : ℕ} (hk : stoppingLine A r m L W = k) :
    largeClass A r m L W = {T | Finite T.Dart ∧ T.perimeter = 1 ∧
      (A.explore W k).Same (A.explore T k)} := by
  have hs : (A.explore W k).Same (A.explore W k) :=
    same_refl (A.explore W k)
  have h := (stopped_history_eq A (stoppingLine_isStoppingTime hA r m L) hk hs).1
  unfold largeClass
  dsimp only
  rw [hk]
  change {T | Finite T.Dart ∧ T.perimeter = 1 ∧
    T ∈ {T | stoppingLine A r m L T ≠ ⊤ ∧
      (A.explore W k).Same (A.exploreAt T (stoppingLine A r m L T))}} = _
  rw [h]
  rfl

private theorem largeClass_subset {A : PeelingAlgorithm} {r m : ℕ} {L : ℝ} {W : Triangulation}
    (hw : W ∈ largeHoleCase A r m L) : largeClass A r m L W ⊆ largeHoleCase A r m L := by
  rintro T ⟨_, _, hfin, hs⟩
  obtain ⟨k, hk, c, hc, hlen⟩ := hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  refine ⟨n, hn.symm, ?_⟩
  rw [hk, ← hn] at hs
  change (A.explore W k).Same (A.explore T n) at hs
  obtain ⟨f, hf⟩ := hs
  refine ⟨c.map (across f), ?_, by simpa using hlen⟩
  rw [hf.holes]
  exact List.mem_map_of_mem hc

/-- The probability of a bad ball on the large-hole branch, jointly with exact volume,
is bounded by the large-hole mass times the reservoir's exact-volume failure bound. -/
theorem largeHole_badBall_exact_le {A : PeelingAlgorithm} (hA : A.IsLayers) {r R s m k : ℕ}
    (hr : r ≤ R) (hm : 1 ≤ m) {L : ℝ} {b : ℝ}
    (E : LemmaF.ReservoirExploration m 0 (R - r) s b) {K : ℝ≥0∞}
    (hK : ∀ a, boltzmann m (E.failure ∩ Lemma24.exactVolume a m) ≤ K) :
    boltzmann 1 ((rootSmallBall R s ∩ largeHoleCase A r m L) ∩ exactMonogonVolume k) ≤
      boltzmann 1 (largeHoleCase A r m L) * K := by
  classical
  let τ := stoppingLine A r m L
  let P := {u : PolygonIndex 1 // polygonRep u ∈ largeHoleCase A r m L}
  let f (u : P) := largeClass A r m L (polygonRep u.val)
  let I := Set.range f
  let D := (rootSmallBall R s ∩ largeHoleCase A r m L) ∩ exactMonogonVolume k
  let : Countable I := (Set.countable_range f).to_subtype
  have hx (a : P) := (polygonRep_spec a.val)
  refine measure_le_of_classes (fun x : I => x.val) K ?_ ?_ ?_ ?_ ?_
  · intro x y hxy
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    rw [← ha, ← hb]
    apply Set.disjoint_left.mpr
    intro T hTa hTb
    exact hxy (Subtype.ext (ha.symm.trans ((largeClass_change hTa).trans
      ((largeClass_change hTb).symm.trans hb))))
  · rintro ⟨_, ⟨a, rfl⟩⟩
    obtain ⟨n, hn, _⟩ := a.property
    change NullMeasurableSet (largeClass A r m L (polygonRep a.val)) (boltzmann 1)
    rw [largeClass_history_eq hA hn]
    have he : {T | Finite T.Dart ∧ T.perimeter = 1 ∧
        (A.explore (polygonRep a.val) n).Same (A.explore T n)} =
        {T | Finite T.Dart ∧ T.perimeter = 1} ∩
        {T | (A.explore (polygonRep a.val) n).Same (A.explore T n)} := by
      ext T; simp [and_assoc]
    rw [he]
    exact (BoltzmannProbability.measurableSet_finite_perimeter 1).nullMeasurableSet.inter
      (nullMeasurableSet_history 1 A (polygonRep a.val) n)
  · rintro ⟨_, ⟨a, rfl⟩⟩
    exact largeClass_subset a.property
  · rintro T ⟨⟨_, hT⟩, hfin, hp, _⟩
    obtain ⟨a, hai⟩ := exists_polygonRep T hfin hp
    obtain ⟨e⟩ := iso_mapIso hai
    obtain ⟨j, hj, c, hc, hlen⟩ := hT
    have hs : (A.explore (polygonRep a) j).Same (A.explore T j) := ⟨e.darts, explore_iso A e j⟩
    have hj' : τ (polygonRep a) = (j : WithTop ℕ) :=
      (mem_of_history A ((stoppingLine_isStoppingTime hA r m L).measurableSet_eq_of_countable j)
        hs).mpr hj
    have ha : polygonRep a ∈ largeHoleCase A r m L := by
      obtain ⟨g, hg⟩ := same_symm (valid_of_reachable (explore_reachable A (polygonRep a) j))
        (valid_of_reachable (explore_reachable A T j)) hs
      refine ⟨j, hj', c.map (across g), ?_, by simpa using hlen⟩
      rw [hg.holes]
      exact List.mem_map_of_mem hc
    have hclass : T ∈ largeClass A r m L (polygonRep a) := by
      rw [largeClass_history_eq hA hj']
      exact ⟨hfin, hp, hs⟩
    let x : P := ⟨a, ha⟩
    exact mem_iUnion.mpr ⟨⟨f x, mem_range_self x⟩, hclass⟩
  · rintro ⟨_, ⟨a, rfl⟩⟩
    let W := polygonRep a.val
    let S := largeClass A r m L W
    change boltzmann 1 (D ∩ S) ≤ boltzmann 1 S * K
    obtain ⟨n, hn, c₀, hc₀, hlen⟩ := largeHoleCase_exact hA (hx a).2 hm a.property
    let H := A.explore W n
    let J (T : Triangulation) := A.exploreAt T (τ T)
    have hreach := explore_reachable A W n
    obtain ⟨j, hj, hC⟩ := List.getElem_of_mem hc₀
    let i : Fin H.holes.length := ⟨j, hj⟩
    have hi : H.holes[i].length = m := congrArg List.length hC |>.trans hlen
    have hJ (T : Triangulation) (hTS : T ∈ S) : (J T).Reachable ∧ H.Same (J T) := by
      refine ⟨explore_reachable A T _, ?_⟩
      have h := hTS.2.2.2
      change (A.exploreAt W (τ W)).Same (J T) at h
      have hn' : τ W = (n : WithTop ℕ) := hn
      rw [hn'] at h
      exact h
    have hprod (B : ℕ → Set Triangulation) (hB : ∀ j, MeasurableSet (B j)) :
      boltzmann 1 {T ∈ S | ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} =
        boltzmann 1 S * ∏ j : Fin H.holes.length, boltzmann H.holes[j].length (B j) := by
      let S' := {T | τ T ≠ ⊤ ∧ H.Same (J T)}
      have heS : S =ᵐ[boltzmann 1] S' :=
        (BoltzmannProbability.ae_finite_perimeter 1).mono fun T h => by
          change (T ∈ S) = (T ∈ S')
          change (_ ∧ _ ∧ _ ∧ (A.exploreAt W (τ W)).Same (J T)) = (_ ∧ H.Same (J T))
          have hn' : τ W = (n : WithTop ℕ) := hn
          rw [hn']
          simp only [h.1, h.2, true_and]
          rfl
      have heB : {T ∈ S | ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} =ᵐ[
          boltzmann 1] {T ∈ S' | ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} :=
        heS.mono fun T h => by
          change (T ∈ S) = (T ∈ S') at h
          change (_ ∧ _) = (_ ∧ _)
          rw [h]
      rw [measure_congr heB, measure_congr heS]
      by_cases h : boltzmann 1 S' = 0
      · rw [h, zero_mul]
        exact measure_mono_null (fun _ ht => ht.1) h
      · exact fillingsAtStoppingTime_proof A 1 le_rfl τ (stoppingLine_isStoppingTime hA r m L)
          W n (pos_iff_ne_zero.mpr h) B hB
    have hlocal := exact_volume_with_designated_filling_le hreach (boltzmann 1) S J hJ hprod
      i E.failure E.failureMeasurable k K (fun a => by rw [hi, inter_comm]; exact hK a)
    refine (measure_mono ?_).trans hlocal
    rintro T ⟨⟨⟨hbad, hlarge⟩, hfin, hTp, hvol⟩, hTS⟩
    let : Finite T.Dart := hfin
    have hs := (hJ T hTS).2
    have hidx : i.val < (J T).holes.length := (same_hole_count hs) ▸ i.isLt
    let q := (J T).holes[i.val]
    have hq : q ∈ (J T).holes := List.getElem_mem hidx
    have hpm : q.length = m := by
      have he := congrArg (fun l : List ℕ => l[i.val]?) (same_perimeters hs)
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at he
      exact he.symm.trans hi
    obtain ⟨U, hU, hUp, _, hUf, _⟩ := exists_filling_unique reachableRegions (hJ T hTS).1 hq
    let : Finite U.Dart := hUf hfin
    obtain ⟨regions, hreg⟩ := reachableRegions T _ (hJ T hTS).1
    have henc := hreg.encloses (valid_of_reachable (hJ T hTS).1).external hq
    obtain ⟨j, hj, hprev, _⟩ := stoppingLine_cases hA T r m L
    have hq' : q ∈ (A.explore T j).holes := by
      have he : J T = A.explore T j := by
        change A.exploreAt T (stoppingLine A r m L T) = _
        rw [hj]
        rfl
      exact he ▸ hq
    have hdist := (root_dist_at_stop hA hTp hprev).2 q hq'
    have hfailed := filling_failure_of_rootSmallBall henc hU hr E (hUp.trans hpm) hdist hbad
    exact ⟨hTS, hfin, hvol, q, U, List.getElem?_eq_getElem hidx, hfailed, hU⟩

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
