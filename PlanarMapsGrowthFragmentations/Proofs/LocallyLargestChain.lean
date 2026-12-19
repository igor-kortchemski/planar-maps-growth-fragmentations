/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import PlanarMapsGrowthFragmentations.Statements.Discrete
public import PlanarMapsGrowthFragmentations.Twigs.ChainTraceSpec
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals

/-!
# The marked chain of the locally largest cycle
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Classical Topology

namespace PlanarMapsGrowthFragmentations
namespace LocallyLargestChainNode

open WithHoles PeelingD2 Proposition3Finite MartingaleNode Twigs

private theorem markedKernel_nonneg (p : ℕ) (z : ℕ × ℕ) : 0 ≤ markedKernel p z := by
  by_cases hp : p = 0
  · subst p
    simp only [markedKernel, ite_true]
    split_ifs <;> positivity
  · have hq : 0 < p := Nat.pos_of_ne_zero hp
    rw [markedKernel, ite_eq_right hp]
    refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun k hk => ?_)
    · split_ifs
      · exact eventWeight_nonneg hq (E := .grow) trivial
      · exact le_rfl
    · split_ifs with h
      · exact eventWeight_nonneg hq (E := .close) h.1
      · exact le_rfl
    · split_ifs
      · exact eventWeight_nonneg hq (E := .split k) (Finset.mem_range.mp hk)
      · exact le_rfl

variable (N : ℕ) (x y : ℕ → ℕ)

private def target (i : ℕ) : ℕ × ℕ := (x (i + 1), y i)

private def prefixMatches (w : List (ℕ × ℕ)) : Prop :=
  ∀ i < min w.length N, w[i]? = some (target x y i)

private noncomputable def tailWeight (j : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.Ico j N, ENNReal.ofReal (markedKernel (x i) (target x y i))

private noncomputable def forecast (w : List (ℕ × ℕ)) : ℝ≥0∞ :=
  if prefixMatches N x y w then tailWeight N x y w.length else 0

private theorem tailWeight_ne_top (j : ℕ) : tailWeight N x y j ≠ ⊤ :=
  ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

private theorem matches_snoc {w : List (ℕ × ℕ)} {z : ℕ × ℕ} :
    prefixMatches N x y (w ++ [z]) ↔
      prefixMatches N x y w ∧ (w.length < N → z = target x y w.length) := by
  unfold prefixMatches
  simp only [List.length_append, List.length_singleton]
  constructor
  · intro hm
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · simpa only [List.getElem?_append_left (by omega : i < w.length)] using
        hm i (by omega)
    · simpa [List.getElem?_append_right le_rfl] using hm w.length (by omega)
  · rintro ⟨hm, hz⟩ i hi
    by_cases hw : i < w.length
    · rw [List.getElem?_append_left hw, hm i (by omega)]
    · have he : i = w.length := by omega
      subst i
      simp [hz (by omega)]

private theorem forecast_snoc_ge {w : List (ℕ × ℕ)} (hw : N ≤ w.length) (z : ℕ × ℕ) :
    forecast N x y (w ++ [z]) = forecast N x y w := by
  have he : Finset.Ico w.length N = ∅ := Finset.Ico_eq_empty_of_le hw
  have he' : Finset.Ico (w.length + 1) N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
  simp [forecast, matches_snoc, Nat.not_lt_of_ge hw, tailWeight, he, he']

private theorem forecast_snoc_lt {w : List (ℕ × ℕ)} (hw : w.length < N) (z : ℕ × ℕ) :
    forecast N x y (w ++ [z]) =
      (if prefixMatches N x y w then tailWeight N x y (w.length + 1) else 0) *
        (if z = target x y w.length then 1 else 0) := by
  simp only [forecast, matches_snoc, hw, true_implies, List.length_append, List.length_singleton]
  by_cases hm : prefixMatches N x y w <;> by_cases hz : z = target x y w.length <;> simp [hm, hz]

private theorem forecast_eq_mul {w : List (ℕ × ℕ)} (hw : w.length < N) :
    forecast N x y w =
      (if prefixMatches N x y w then tailWeight N x y (w.length + 1) else 0) *
        ENNReal.ofReal (markedKernel (x w.length) (target x y w.length)) := by
  unfold forecast tailWeight
  rw [Finset.prod_eq_prod_Ico_succ_bot hw]
  by_cases hm : prefixMatches N x y w <;> simp [hm, mul_comm]

private theorem active_size {A : PeelingAlgorithm} {T : Triangulation} {k : ℕ}
    (h0 : T.perimeter = x 0) (hm : prefixMatches N x y (trace A T k).2)
    (hj : (trace A T k).2.length < N) :
    (((trace A T k).1.map fun s => s.2.length).getD 0) = x (trace A T k).2.length := by
  let j := (trace A T k).2.length
  have ht := (trace_spec A T k).1
  change (trace A T k).1 = A.twigFrom T (0, T.boundary) j at ht
  change (((trace A T k).1.map fun s => s.2.length).getD 0) = x j
  rw [ht]
  cases he : j with
  | zero => simpa [PeelingAlgorithm.twigFrom, length_boundary] using h0
  | succ i =>
    have hw := (trace_spec A T k).2.2 i (by omega)
    have hh := hm i (by omega)
    rw [hw, Option.some.injEq] at hh
    have hs := congrArg Prod.fst hh
    change (A.cycle T [] (i + 1)).length = x (i + 1) at hs
    rw [← hs]
    simp only [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, Option.bind_some]
    cases A.twigFrom T (0, T.boundary) (i + 1) <;> rfl

private theorem forecast_dead {w : List (ℕ × ℕ)}
    (hx : w.length < N → prefixMatches N x y w → x w.length = 0) :
    forecast N x y (w ++ [(0, 0)]) = forecast N x y w := by
  by_cases h : w.length < N
  · rw [forecast_snoc_lt N x y h, forecast_eq_mul N x y h]
    by_cases hw : prefixMatches N x y w
    · rw [hx h hw, markedKernel]
      by_cases hz : (0, 0) = target x y w.length <;>
        simp [hz, eq_comm (a := target x y w.length)]
    · simp [hw]
  · exact forecast_snoc_ge N x y (Nat.le_of_not_gt h) _

private theorem forecast_step (A : PeelingAlgorithm) {T : Triangulation} (k : ℕ)
    (h0 : T.perimeter = x 0) :
    let S := {U : Triangulation | (A.explore T k).Same (A.explore U k)}
    (∫⁻ U in S, forecast N x y (trace A U (k + 1)).2 ∂boltzmann T.perimeter) =
      ∫⁻ U in S, forecast N x y (trace A U k).2 ∂boltzmann T.perimeter := by
  let S := {U : Triangulation | (A.explore T k).Same (A.explore U k)}
  let w := (trace A T k).2
  have hm := nullMeasurableSet_history T.perimeter A T k
  have historyAE {F G : Triangulation → ℝ≥0∞} (he : ∀ U ∈ S, F U = G U) :
      F =ᵐ[(boltzmann T.perimeter).restrict S] G :=
    (ae_restrict_iff'₀ hm).mpr (Eventually.of_forall he)
  have he : (fun U => forecast N x y (trace A U k).2) =ᵐ[
      (boltzmann T.perimeter).restrict S] fun _ => forecast N x y w :=
    historyAE fun U ⟨f, hf⟩ => by rw [trace_iso A hf]
  change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
  rw [lintegral_congr_ae he]
  generalize ha : (trace A T k).1 = a
  have iso {U : Triangulation} {f : T.Dart → U.Dart}
      (hf : IsIso f (A.explore T k) (A.explore U k)) :
      trace A U k = (a.map (fun s => (s.1, s.2.map (across f))), w) := by
    rw [trace_iso A hf, ha]
  have next {U : Triangulation} {f : T.Dart → U.Dart}
      (hf : IsIso f (A.explore T k) (A.explore U k)) :=
    A.next_eq T U _ _ _ (explore_reachable A T k) (explore_reachable A U k) hf
  cases a with
  | none =>
    apply lintegral_congr_ae
    apply historyAE
    rintro U ⟨f, hf⟩
    simp only [trace, iso hf, Option.map_none]
    apply forecast_dead
    intro hj hw
    have hs := active_size N x y h0 hw hj
    rw [ha] at hs
    exact hs.symm
  | some s =>
    have hc := trace_active_mem A T k ha
    cases hn : A.next T (A.explore T k) with
    | none =>
      apply lintegral_congr_ae
      apply historyAE
      rintro U ⟨f, hf⟩
      simp [trace, iso hf, next hf, hn]
    | some d =>
      have transport {U : Triangulation} {f : T.Dart → U.Dart}
          (hf : IsIso f (A.explore T k) (A.explore U k)) :
          across f d ∈ s.2.map (across f) ↔ d ∈ s.2 := by
        refine ⟨?_, List.mem_map_of_mem⟩
        intro h
        obtain ⟨e, he, hed⟩ := List.mem_map.mp h
        obtain ⟨c, hc', hd⟩ := A.mem_hole T _ _ hn
        let hv := valid_of_reachable (explore_reachable A T k)
        exact T.edge.injective (hf.bijOn.injOn (hv.right_side _ hc _ he)
          (hv.right_side _ hc' _ hd) (U.edge.injective hed)) ▸ he
      by_cases hd : d ∈ s.2
      · by_cases hw : w.length < N
        · obtain ⟨L, R, hh⟩ := List.append_of_mem hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
          let C := if prefixMatches N x y w then tailWeight N x y (w.length + 1) else 0
          let G (U : Triangulation) : ℝ≥0∞ :=
            if mark (replacementBlock L.length R.length
              ((A.explore U (k + 1)).holes.map List.length)) = target x y w.length then 1 else 0
          have hG : (fun U => forecast N x y (trace A U (k + 1)).2) =ᵐ[
              (boltzmann T.perimeter).restrict S] fun U => C * G U := by
            apply historyAE
            rintro U ⟨f, hf⟩
            have hh' : (A.explore U k).holes =
                L.map (List.map (across f)) ++ s.2.map (across f) ::
                  R.map (List.map (across f)) := by
              rw [hf.holes, hh, List.map_append, List.map_cons]
            have hn' : A.next U (A.explore U k) = some (across f s.2[i]) := by
              rw [next hf, hn]
              rfl
            have hd' := (transport hf).mpr hd
            obtain ⟨B, hB⟩ := reachableRegions U _ (explore_reachable A U k)
            have hb : replacementBlock L.length R.length
                ((A.explore U (k + 1)).holes.map List.length) =
                  (peelHole (across f s.2[i])
                    (after (across f s.2[i]) (s.2.map (across f)))).map List.length := by
              rw [explore_succ_some hn', peel_holes_append hB hh' hd', List.map_append,
                List.map_append]
              simpa only [List.length_map] using replacementBlock_append
                ((L.map (List.map (across f))).map List.length) _
                ((R.map (List.map (across f))).map List.length)
            simp only [trace, iso hf, Option.map_some, hn', ite_eq_left hd',
              forecast_snoc_lt N x y hw,
              G, hb, C]
          have hC : C ≠ ⊤ := by
            dsimp [C]
            split_ifs
            · exact tailWeight_ne_top N x y _
            · exact ENNReal.zero_ne_top
          rw [lintegral_congr_ae hG, lintegral_const_mul' C G hC]
          change C * (∫⁻ U in S, G U ∂boltzmann T.perimeter) = _
          rw [marked_one_step A hh hi hn, lintegral_const, Measure.restrict_apply_univ,
            forecast_eq_mul N x y hw]
          by_cases hm' : prefixMatches N x y w
          · have hs := active_size N x y h0 hm' hw
            rw [ha] at hs
            change s.2.length = x w.length at hs
            rw [hs]
            change C * (_ * _) = (C * _) * _
            ac_rfl
          · simp [C, hm']
        · apply lintegral_congr_ae
          apply historyAE
          rintro U ⟨f, hf⟩
          simp only [trace, iso hf, Option.map_some, next hf, hn, (transport hf).mpr hd,
            ite_true]
          exact forecast_snoc_ge N x y (Nat.le_of_not_gt hw) _
      · apply lintegral_congr_ae
        apply historyAE
        rintro U ⟨f, hf⟩
        simp [trace, iso hf, next hf, hn, mt (transport hf).mp hd]


private theorem forecast_measurable (A : PeelingAlgorithm) (k : ℕ) :
    Measurable (fun T => forecast N x y (trace A T k).2) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.mono _ (A.filtration.le k)
  apply stronglyMeasurable_history measurableSet_history A k
  rintro T U ⟨f, hf⟩
  rw [trace_iso A hf]

private theorem forecast_eventually (A : PeelingAlgorithm)
    (hA : ∀ T k, A.next T (A.explore T k) = none → (A.explore T k).holes = [])
    (p : ℕ) (h0 : x 0 = p) :
    ∀ᵐ T ∂boltzmann p, ∀ᶠ k in atTop,
      forecast N x y (trace A T k).2 =
        if (∀ i ≤ N, (A.cycle T [] i).length = x i) ∧
          (∀ i < N, A.daughterSize T [] i = y i) then 1 else 0 := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
  let := ht.1
  obtain ⟨k, hk⟩ : ∃ k, A.next T (A.explore T k) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using stopTime_lt_top A T
  filter_upwards [eventually_ge_atTop (k + N)] with m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  have hj : N ≤ (trace A T (k + j)).2.length :=
    (show N ≤ j by omega).trans (trace_grows_after_exhaustion A (hA T k hk) hk j)
  have hs := (trace_spec A T (k + j)).2.2
  have he : prefixMatches N x y (trace A T (k + j)).2 ↔
      (∀ i ≤ N, (A.cycle T [] i).length = x i) ∧
        (∀ i < N, A.daughterSize T [] i = y i) := by
    unfold prefixMatches
    rw [min_eq_right hj]
    have mark_iff (i : ℕ) (hi : i < N) :
        (trace A T (k + j)).2[i]? = some (target x y i) ↔
          (A.cycle T [] (i + 1)).length = x (i + 1) ∧ A.daughterSize T [] i = y i := by
      rw [hs i (hi.trans_le hj), Option.some.injEq, rootMark, target, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ((mark_iff i hi).mp (h i hi)).2⟩
      cases i with
      | zero =>
        change T.boundary.length = x 0
        rw [length_boundary, ht.2, h0]
      | succ i => exact ((mark_iff i (by omega)).mp (h i (by omega))).1
    · rintro ⟨h, hy⟩ i hi
      exact (mark_iff i hi).mpr ⟨h (i + 1) (by omega), hy i hi⟩
  simp [forecast, he, tailWeight, Finset.Ico_eq_empty_of_le hj]

/-- Cylinder probabilities for the marked root twig of an exhaustive peeling algorithm. -/
theorem law : LocallyLargestChain := by
  intro A hA p hp N x y h0
  let := boltzmannProbability p hp
  let F (k : ℕ) (T : Triangulation) := forecast N x y (trace A T k).2
  let E : Set Triangulation := {T | (∀ i ≤ N, (A.cycle T [] i).length = x i) ∧
    ∀ i < N, A.daughterSize T [] i = y i}
  have hF (k : ℕ) : Measurable (F k) := forecast_measurable N x y A k
  have hstep (k : ℕ) : (∫⁻ T, F (k + 1) T ∂boltzmann p) = ∫⁻ T, F k T ∂boltzmann p := by
    simpa only [Measure.restrict_univ] using
      setLIntegral_eq_of_history A k p (F (k + 1)) (F k)
        (fun T _ hp' => by
          have h := forecast_step N x y A k (hp'.trans h0.symm)
          simpa only [hp'] using h)
        (S := Set.univ) MeasurableSet.univ
  have hconst (k : ℕ) : (∫⁻ T, F k T ∂boltzmann p) = tailWeight N x y 0 := by
    induction k with
    | zero =>
      have he : F 0 = fun _ => tailWeight N x y 0 := by
        funext T
        simp [F, forecast, trace, prefixMatches]
      rw [he, lintegral_const, measure_univ, mul_one]
    | succ k ih => rw [hstep, ih]
  let B := ∑ j ∈ Finset.range (N + 1), tailWeight N x y j
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => tailWeight_ne_top N x y j)
  have hbound (k : ℕ) : F k ≤ᵐ[boltzmann p] fun _ => B := by
    apply Eventually.of_forall
    intro T
    let j := (trace A T k).2.length
    have hj : tailWeight N x y j = tailWeight N x y (min j N) := by
      by_cases h : j ≤ N
      · rw [min_eq_left h]
      · simp [tailWeight, min_eq_right (Nat.le_of_not_ge h),
          Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge h)]
    have hb : tailWeight N x y (min j N) ≤ B :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))
    change forecast N x y (trace A T k).2 ≤ B
    unfold forecast
    split_ifs
    · exact hj.trans_le hb
    · exact zero_le
  have hev : ∀ᵐ T ∂boltzmann p, ∀ᶠ k in atTop, F k T = E.indicator 1 T := by
    filter_upwards [forecast_eventually N x y A hA p h0] with T hT
    simpa only [E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using hT
  have hlim : Tendsto (fun k => ∫⁻ T, F k T ∂boltzmann p) atTop
      (𝓝 (∫⁻ T, E.indicator 1 T ∂boltzmann p)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => B) hF hbound
      (by rwa [lintegral_const, measure_univ, mul_one])
      (hev.mono fun _ h => (tendsto_congr' h).mpr tendsto_const_nhds)
  have heq : (∫⁻ T, E.indicator 1 T ∂boltzmann p) = tailWeight N x y 0 := by
    simp only [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let E' : Set Triangulation := ⋃ k : ℕ, ⋂ m : ℕ, {T | F (k + m) T = 1}
  have hE' : MeasurableSet E' :=
    MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m =>
      measurableSet_eq_fun (hF (k + m)) measurable_const
  have hae : E =ᵐ[boltzmann p] E' := by
    filter_upwards [hev] with T hT
    obtain ⟨k, hk⟩ := eventually_atTop.mp hT
    apply propext
    simp only [E', mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨k, fun m => (hk _ (Nat.le_add_right k m)).trans (by simp [Set.indicator_of_mem h])⟩
    · rintro ⟨l, hl⟩
      by_contra hn
      have hz := hk (l + k) (Nat.le_add_left k l)
      rw [hl k, Set.indicator_of_notMem hn] at hz
      exact one_ne_zero hz
  have hEI : E.indicator (1 : Triangulation → ℝ≥0∞) =ᵐ[boltzmann p] E'.indicator 1 := by
    filter_upwards [hae] with T h
    simp only [Set.indicator, h]
  change boltzmann p E = _
  rw [measure_congr hae, ← lintegral_indicator_one hE', ← lintegral_congr_ae hEI, heq,
    tailWeight, ← Finset.range_eq_Ico, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => markedKernel_nonneg (x i) (target x y i))]
  rfl

end LocallyLargestChainNode
end PlanarMapsGrowthFragmentations
