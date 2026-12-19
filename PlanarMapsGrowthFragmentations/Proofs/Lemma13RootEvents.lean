/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Filtration
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterDrift

/-!
# Oriented events along the root twig
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Twigs LocallyLargestChainNode MartingaleNode Proposition3Finite

/-- The oriented event at the global exploration step that peels root cycle `i`. -/
noncomputable def rootEvent (A : PeelingAlgorithm) (i : ℕ) (T : Triangulation) : Event :=
  if h : ∃ n, RootPeelAt A T i n then
    match A.next T (A.explore T (Nat.find h)) with
    | some d => event d (after d (A.cycle T [] i))
    | none => .close
  else .close

/-- At the actual peel the root event is the oriented event of the peeled dart. -/
theorem rootEvent_eq {A : PeelingAlgorithm} {T : Triangulation} {i n : ℕ}
    (h : RootPeelAt A T i n) {d : T.Dart} (hd : A.next T (A.explore T n) = some d) :
    rootEvent A i T = event d (after d (A.cycle T [] i)) := by
  let H : ∃ k, RootPeelAt A T i k := ⟨n, h⟩
  have he := RootPeelAt.unique (Nat.find_spec H) h
  unfold rootEvent
  rw [dite_eq_left H, he, hd]

private theorem decode_eq_rootEvent {A : PeelingAlgorithm} {T : Triangulation} {i n : ℕ}
    (h : RootPeelAt A T i n) {d : T.Dart} (hd : A.next T (A.explore T n) = some d)
    (hc : d ∈ A.cycle T [] i) {L R : List (List T.Dart)}
    (hh : (A.explore T n).holes = L ++ A.cycle T [] i :: R) :
    decodeEvent L.length R.length ((A.explore T (n + 1)).holes.map List.length) =
      rootEvent A i T := by
  obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
  rw [explore_succ_of_some hd, peel_holes_append hS hh hc, List.map_append, List.map_append,
    replacement_perimeters _ hc _ rfl, ← List.length_map (f := List.length) (as := L),
    ← List.length_map (f := List.length) (as := R), decode_replacement, rootEvent_eq h hd]

/-- The conditional test-function mean of the oriented event at a perimeter `m`. -/
noncomputable def rootEventMean (F : ℕ → Event → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑' E : {E // Admissible m E}, ENNReal.ofReal (eventWeight m E.val) * F m E.val

private theorem rootPeelAt_event_law {A : PeelingAlgorithm} {T : Triangulation} {i n : ℕ}
    (hp : RootPeelAt A T i n) (hm : 3 ≤ (A.cycle T [] i).length)
    (F : ℕ → Event → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, F (A.cycle U [] i).length (rootEvent A i U) ∂boltzmann T.perimeter) =
      boltzmann T.perimeter S * rootEventMean F (A.cycle T [] i).length := by
  obtain ⟨hi, x, d, hx, hd, hn⟩ := hp
  have hp : RootPeelAt A T i n := ⟨hi, x, d, hx, hd, hn⟩
  have hc := trace_active_mem A T n hx
  have he := trace_active_cycle hx
  rw [hi] at he
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  have hstay : ∀ U ∈ S, F (A.cycle U [] i).length (rootEvent A i U) =
      F x.2.length (decodeEvent L.length R.length
        ((A.explore U (n + 1)).holes.map List.length)) := by
    rintro U ⟨f, hf⟩
    have hu := trace_iso A hf
    have hxu : (trace A U n).1 = some (x.1, x.2.map (across f)) := by rw [hu, hx]; rfl
    have hiu : (trace A U n).2.length = i := by rw [hu, hi]
    have hcu := trace_active_cycle hxu
    rw [hiu] at hcu
    have hnu : A.next U (A.explore U n) = some (across f x.2[k]) := by
      rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
      rfl
    have hpu := (rootPeelAt_iff_of_iso hf).mp hp
    have hlen : (A.cycle U [] i).length = x.2.length := by rw [hcu, List.length_map]
    have hmu : 3 ≤ (A.cycle U [] i).length := by rwa [hlen, ← he]
    have hhu : (A.explore U n).holes =
        L.map (List.map (across f)) ++ A.cycle U [] i :: R.map (List.map (across f)) := by
      rw [hf.holes, hh, List.map_append, List.map_cons, hcu]
    have hh := decode_eq_rootEvent hpu hnu (rootPeelAt_child hpu hmu hnu).1 hhu
    rw [List.length_map, List.length_map] at hh
    rw [hlen, hh]
  have hS := nullMeasurableSet_history T.perimeter A T n
  change (∫⁻ U in S, _ ∂_) = _
  rw [lintegral_congr_ae ((ae_restrict_iff'₀ hS).mpr (Eventually.of_forall hstay)), he]
  have h := one_step_event_law A hh hk hn (F x.2.length)
  have hpos := boltzmann_history_pos reachableRegions A T n
  let := boltzmannProbability T.perimeter T.perimeter_pos
  have heq := congrArg (fun z => z * boltzmann T.perimeter S) h
  rw [ENNReal.div_mul_cancel hpos.ne' (measure_ne_top _ _), mul_comm] at heq
  exact heq

/-- For any test set in the root past, the integral of a test of the oriented event equals
the integral of its conditional mean on cycles of perimeter at least three. -/
theorem setLIntegral_root_event {A : PeelingAlgorithm} (hA : A.IsLayers) (p i : ℕ)
    (F : ℕ → Event → ℝ≥0∞) {B : Set Triangulation}
    (hB : MeasurableSet[rootFiltration hA i] B) :
    (∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
      F (A.cycle T [] i).length (rootEvent A i T) ∂boltzmann p) =
      ∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
        rootEventMean F (A.cycle T [] i).length ∂boltzmann p := by
  apply setLIntegral_root_of_history hA p i _ _ B (fun _ => rootPast_event_at_peel hA hB)
  · intro T U n f hT hf
    rw [(rootPeelAt_state_eq hA hT.1 hf).1]
  · intro n T hT
    exact rootPeelAt_event_law hT.1 hT.2 F

/-- An oriented split that omits one low vertex either changes layer or reduces the low count. -/
theorem lowCount_succ_of_rootEvent {A : PeelingAlgorithm} {i : ℕ}
    {T : Triangulation} [Finite T.Dart]
    (hA : A.IsLayers) (hm : 4 ≤ (A.cycle T [] i).length)
    (he : rootEvent A i T = .split ((A.cycle T [] i).length - 2))
    (hH : A.minHeight T (i + 1) = A.minHeight T i) :
    lowCount (A.cycle T [] (i + 1)) + 1 = lowCount (A.cycle T [] i) := by
  have hne : A.cycle T [] i ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨n, h⟩ := exists_rootPeelAt hA hne
  obtain ⟨_, x, d, hx, _, hn⟩ := (show RootPeelAt A T i n from h)
  obtain ⟨hd', hq⟩ := rootPeelAt_child h (by omega : 3 ≤ (A.cycle T [] i).length) hn
  have hmem : A.cycle T [] i ∈ (A.explore T n).holes := by
    have hh := trace_active_cycle hx
    rw [h.1] at hh
    exact hh.symm ▸ trace_active_mem A T n hx
  rw [rootEvent_eq h hn] at he
  exact split_omit_one_low hA hmem hd' hn hm he hq hH

/-- The probability of the split omitting one low vertex is uniformly positive at large
perimeters, also when tested against an event of the root past. -/
theorem measure_le_lintegral_root_omit_one_low :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 4 ≤ M ∧ ∀ {A : PeelingAlgorithm} (hA : A.IsLayers)
      (p i : ℕ) {B : Set Triangulation}, MeasurableSet[rootFiltration hA i] B →
      (∀ T ∈ B, M ≤ (A.cycle T [] i).length) →
      ENNReal.ofReal c * boltzmann p B ≤
        ∫⁻ T in B, (if rootEvent A i T = .split ((A.cycle T [] i).length - 2)
          then 1 else 0) ∂boltzmann p := by
  obtain ⟨c, hc, M, hM⟩ := one_low_probability_lower partitionFunction
  refine ⟨c, hc, max 4 M, le_max_left _ _, ?_⟩
  intro A hA p i B hB hb
  let F : ℕ → Event → ℝ≥0∞ := fun m E => if E = .split (m - 2) then 1 else 0
  have he : B ∩ {T | 3 ≤ (A.cycle T [] i).length} = B :=
    inter_eq_left.mpr fun T hT => by
      have hh := hb T hT
      change 3 ≤ (A.cycle T [] i).length
      omega
  have hm := setLIntegral_root_event hA p i F hB
  rw [he] at hm
  change _ ≤ ∫⁻ T in B, F (A.cycle T [] i).length (rootEvent A i T) ∂boltzmann p
  rw [hm, ← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := boltzmann p) ((rootFiltration hA).le _ _ hB)] with T ht
  let m := (A.cycle T [] i).length
  have h₄ : 4 ≤ m := le_trans (le_max_left _ _) (hb T ht)
  have hlarge : M ≤ m := le_trans (le_max_right _ _) (hb T ht)
  have hE : Admissible m (.split (m - 2)) := by
    change m - 2 < m
    omega
  apply (ENNReal.ofReal_le_ofReal (hM m hlarge)).trans
  unfold rootEventMean
  have hh := ENNReal.le_tsum (⟨.split (m - 2), hE⟩ : {E // Admissible m E})
    (f := fun E => ENNReal.ofReal (eventWeight m E.val) * F m E.val)
  simpa [F, eventWeight] using hh

/-- The locally largest successor perimeter of an oriented peeling event. -/
def eventPerimeter (m : ℕ) : Event → ℕ
  | .close => 0
  | .grow => m + 1
  | .split k => max (k + 1) (m - k)

/-- The next root perimeter is the largest replacement perimeter of the oriented event. -/
theorem root_perimeter_succ_eq {A : PeelingAlgorithm} {T : Triangulation} [Finite T.Dart]
    {i : ℕ} (hA : A.IsLayers) (hm : 3 ≤ (A.cycle T [] i).length) :
    (A.cycle T [] (i + 1)).length = eventPerimeter (A.cycle T [] i).length (rootEvent A i T) := by
  let c := A.cycle T [] i
  have hc : c ≠ [] := List.length_pos_iff.mp (by omega : 0 < (A.cycle T [] i).length)
  obtain ⟨n, h⟩ := exists_rootPeelAt hA hc
  obtain ⟨_, x, d, _, _, hn⟩ := (show RootPeelAt A T i n from h)
  obtain ⟨hd, hq⟩ := rootPeelAt_child h hm hn
  rw [rootEvent_eq h hn]
  change (A.cycle T [] (i + 1)).length = eventPerimeter c.length (event d (after d c))
  have he := (newCycles_perm d c).map List.length
  have hs : (newCycles d c).Pairwise (fun a b => b.length ≤ a.length) := by
    have hh := List.pairwise_mergeSort
      (le := fun (a b : List T.Dart) => decide (b.length ≤ a.length))
      (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (peelHole d (after d c))
    exact hh.imp fun h => by simpa using h
  rw [peelHole_perimeters, Twigs.length_cons_after hd] at he
  cases hE : event d (after d c) with
  | close =>
    simp [hE] at he
    rw [he] at hq
    cases hq
  | grow =>
    simp only [hE] at he
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp (by simpa using he.length_eq)
    rw [hw] at hq he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    rw [← hq]
    simpa [eventPerimeter] using congrArg (fun l : List ℕ => l.head!) (List.perm_singleton.mp he)
  | split k =>
    simp only [hE] at he
    obtain ⟨v, w, hw⟩ := List.length_eq_two.mp (by simpa using he.length_eq)
    rw [hw] at hq he hs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    rw [← hq]
    have hsort : w.length ≤ v.length := by simpa using hs
    simp only [List.map_cons, List.map_nil] at he
    have h₁ : v.length = k + 1 ∨ v.length = c.length - k := by
      simpa using (he.mem_iff.mp (List.mem_cons_self ..))
    have h₂ : k + 1 = v.length ∨ k + 1 = w.length := by
      simpa using (he.symm.mem_iff.mp (List.mem_cons_self ..))
    have h₃ : c.length - k = v.length ∨ c.length - k = w.length := by
      simpa using (he.symm.mem_iff.mp (by simp : c.length - k ∈ [k + 1, c.length - k]))
    simp only [eventPerimeter]
    omega

/-- The predictable law of any nonnegative test of the next larger perimeter. -/
theorem setLIntegral_root_perimeter {A : PeelingAlgorithm} (hA : A.IsLayers) (p i : ℕ)
    (F : ℕ → ℕ → ℝ≥0∞) {B : Set Triangulation}
    (hB : MeasurableSet[rootFiltration hA i] B) :
    (∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
      F (A.cycle T [] i).length (A.cycle T [] (i + 1)).length ∂boltzmann p) =
      ∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
        rootEventMean (fun m E => F m (eventPerimeter m E)) (A.cycle T [] i).length
          ∂boltzmann p := by
  have he := setLIntegral_root_event hA p i (fun m E => F m (eventPerimeter m E)) hB
  refine (lintegral_congr_ae ?_).trans he
  have hf := BoltzmannProbability.ae_finite_perimeter p
  have hM : MeasurableSet (B ∩ {T | 3 ≤ (A.cycle T [] i).length}) :=
    ((rootFiltration hA).le _ _ hB).inter
      (measurableSet_le measurable_const (measurable_rootState hA i).fst)
  apply (ae_restrict_iff' hM).mpr
  filter_upwards [hf] with T ht hT
  let := ht.1
  rw [root_perimeter_succ_eq hA hT.2]

/-- A split decreases the perimeter by the smaller of the two arc losses. -/
theorem eventPerimeter_split_sub {m k : ℕ} (hk : k < m) :
    (eventPerimeter m (.split k) : ℝ) - m = -((min k (m - 1 - k) : ℕ) : ℝ) := by
  have he : eventPerimeter m (.split k) + min k (m - 1 - k) = m := by
    change max (k + 1) (m - k) + min k (m - 1 - k) = m
    omega
  have he' : (eventPerimeter m (.split k) : ℝ) + (min k (m - 1 - k) : ℕ) = m := by
    exact_mod_cast he
  linarith

/-- The kernel bound for discarded perimeter increments holds on any predictable test set. -/
theorem setLIntegral_root_perimeter_tail_le_of_mean {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hmean : ∀ m ≥ 1, perimeterTailMean B m ≤ η)
    {A : PeelingAlgorithm} (hA : A.IsLayers) (p i : ℕ) {S : Set Triangulation}
    (hS : MeasurableSet[rootFiltration hA i] S) (hlarge : ∀ T ∈ S, 3 ≤ (A.cycle T [] i).length) :
    (∫⁻ T in S,
      let d := ((A.cycle T [] (i + 1)).length : ℝ) - (A.cycle T [] i).length
      if (B : ℝ) ≤ |d| then ENNReal.ofReal |d| else 0 ∂boltzmann p) ≤
        ENNReal.ofReal η * boltzmann p S := by
  let F (m n : ℕ) : ℝ≥0∞ :=
    if (B : ℝ) ≤ |(n : ℝ) - m| then ENNReal.ofReal |(n : ℝ) - m| else 0
  have h := setLIntegral_root_perimeter hA p i F hS
  have he : S ∩ {T | 3 ≤ (A.cycle T [] i).length} = S := inter_eq_left.mpr hlarge
  rw [he] at h
  change (∫⁻ T in S, F (A.cycle T [] i).length (A.cycle T [] (i + 1)).length ∂boltzmann p) ≤ _
  rw [h, ← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := boltzmann p) ((rootFiltration hA).le _ _ hS)] with T ht
  let m := (A.cycle T [] i).length
  have hm : 3 ≤ m := hlarge T ht
  have hm' : 1 ≤ m := by omega
  have hzero : F m (eventPerimeter m .grow) = 0 := by
    have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
    simp [F, eventPerimeter, not_le.mpr hb]
  change rootEventMean (fun m E => F m (eventPerimeter m E)) m ≤ _
  unfold rootEventMean
  rw [tsum_events_large hm (fun E => ENNReal.ofReal (eventWeight m E) *
    F m (eventPerimeter m E)), hzero, mul_zero, zero_add]
  have hw (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ bSplit m k :=
    K1Weights.bSplit_nonneg partitionFunction hm' (Finset.mem_range.mp hk)
  calc
    _ ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal
        (if B ≤ min k (m - 1 - k) then bSplit m k * (min k (m - 1 - k) : ℕ)
          else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hh := eventPerimeter_split_sub (Finset.mem_range.mp hk)
      simp only [F, hh, abs_neg, Nat.abs_cast, Nat.cast_le, eventWeight]
      split
      · rename_i _hle
        rw [ENNReal.ofReal_mul (hw k hk)]
      · simp
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · exact ENNReal.ofReal_le_ofReal (hmean m hm')
      · intro k hk
        split <;> first | exact mul_nonneg (hw k hk) (Nat.cast_nonneg _) | exact le_rfl

/-- The expected absolute perimeter increment discarded above a fixed truncation level can
be made uniformly small, even when tested on a set of histories of the root twig. -/
theorem setLIntegral_root_perimeter_tail_le :
    ∀ η : ℝ, 0 < η → ∃ B : ℕ, 2 ≤ B ∧ ∀ {A : PeelingAlgorithm} (hA : A.IsLayers)
      (p i : ℕ) {S : Set Triangulation}, MeasurableSet[rootFiltration hA i] S →
      (∀ T ∈ S, 3 ≤ (A.cycle T [] i).length) →
      (∫⁻ T in S,
        let d := ((A.cycle T [] (i + 1)).length : ℝ) - (A.cycle T [] i).length
        if (B : ℝ) ≤ |d| then ENNReal.ofReal |d| else 0 ∂boltzmann p) ≤
          ENNReal.ofReal η * boltzmann p S := by
  intro η hη
  obtain ⟨B, _, hB, _, hmean⟩ := truncatedPerimeterDrift_and_tail_le partitionFunction η hη
  refine ⟨B, hB, ?_⟩
  intro A hA p i S hS hlarge
  exact setLIntegral_root_perimeter_tail_le_of_mean hB hmean hA p i hS hlarge

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
