/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Conditional
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals
public import PlanarMapsGrowthFragmentations.Twigs.ChainTraceSpec
public import PlanarMapsGrowthFragmentations.Layers.Intrinsic

/-!
# The oriented height increment at a root-twig peel
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Twigs LocallyLargestChainNode MartingaleNode Proposition3Finite

variable {A : PeelingAlgorithm} {T U : Triangulation} {n i : ℕ}

/-- The exploration step `n` peels the root cycle of index `i`. -/
def RootPeelAt (A : PeelingAlgorithm) (T : Triangulation) (i n : ℕ) : Prop :=
  (trace A T n).2.length = i ∧
    ∃ x d, (trace A T n).1 = some x ∧ d ∈ x.2 ∧ A.next T (A.explore T n) = some d

/-- The selected root cycle is the one indexed by the length of the trace. -/
theorem trace_active_cycle {x : ℕ × List T.Dart} (hx : (trace A T n).1 = some x) :
    A.cycle T [] (trace A T n).2.length = x.2 := by
  apply cycle_of_twig
  simpa only [twig, PeelingAlgorithm.twigStart, Option.bind_some] using
    (trace_spec A T n).1.symm.trans hx

private theorem next_mem_across {f : T.Dart → U.Dart} (hf : IsIso f
    (A.explore T n) (A.explore U n))
    {c : List T.Dart} (hc : c ∈ (A.explore T n).holes)
    {d : T.Dart} (hn : A.next T (A.explore T n) = some d) :
    across f d ∈ c.map (across f) ↔ d ∈ c := by
  refine ⟨?_, List.mem_map_of_mem⟩
  intro h
  obtain ⟨e, he, hed⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hd⟩ := A.mem_hole T _ _ hn
  let hv := valid_of_reachable (explore_reachable A T n)
  exact T.edge.injective (hf.bijOn.injOn (hv.right_side _ hc _ he)
    (hv.right_side _ hq _ hd) (U.edge.injective hed)) ▸ he

/-- Whether this step peels the indicated root-twig cycle is determined by the current history. -/
theorem rootPeelAt_iff_of_iso {f : T.Dart → U.Dart}
    (hf : IsIso f (A.explore T n) (A.explore U n)) :
    RootPeelAt A T i n ↔ RootPeelAt A U i n := by
  have ht := trace_iso A hf
  have hn := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf
  cases hx : (trace A T n).1 with
  | none => simp [RootPeelAt, ht, hx]
  | some x =>
    cases hd : A.next T (A.explore T n) with
    | none => simp [RootPeelAt, ht, hx, hn, hd]
    | some d =>
      have hc := trace_active_mem A T n hx
      simp [RootPeelAt, ht, hx, hn, hd, next_mem_across hf hc hd]

/-- Root-twig peel events belong to the exploration filtration before the peel. -/
theorem measurableSet_rootPeelAt (A : PeelingAlgorithm) (i n : ℕ) :
    MeasurableSet[A.filtration n] {T | RootPeelAt A T i n} := by
  have hm : StronglyMeasurable[A.filtration n]
      (fun T => if RootPeelAt A T i n then (1 : ℝ) else 0) := by
    apply stronglyMeasurable_history measurableSet_history A n
    rintro T U ⟨f, hf⟩
    simp only [rootPeelAt_iff_of_iso hf]
  convert measurableSet_eq_fun hm.measurable (measurable_const (a := (1 : ℝ))) using 1
  ext T
  simp

/-- The whole height word of a hole is determined by the revealed history of peeling by layers. -/
theorem heights_map_across (hA : A.IsLayers) {f : T.Dart → U.Dart}
    (hf : IsIso f (A.explore T n) (A.explore U n))
    {c : List T.Dart} (hc : c ∈ (A.explore T n).holes) :
    heights (c.map (across f)) = heights c := by
  have hT := explore_reachable A T n
  have hU := explore_reachable A U n
  obtain ⟨R, hr⟩ := reachableRegions T _ hT
  obtain ⟨R', hr'⟩ := reachableRegions U _ hU
  have hv := valid_of_reachable hT
  have hv' := valid_of_reachable hU
  have hc' : c.map (across f) ∈ (A.explore U n).holes := by
    rw [hf.holes]
    exact List.mem_map_of_mem hc
  simp only [heights, List.map_map]
  apply List.map_congr_left
  intro d hd
  have hs := hv.right_side _ hc _ hd
  have hs' := hv'.right_side _ hc' _ (List.mem_map_of_mem hd)
  have he := (levels_across T.perimeter_pos U.perimeter_pos hf hv hv' hr hr' hs).1
  rwa [(layersState_explore reachableRegions hA U n).originLevel_eq hs',
    (layersState_explore reachableRegions hA T n).originLevel_eq hs] at he

/-- High counts depend only on the height word of the boundary. -/
theorem highCount_eq_of_heights_eq {T U : RootedMap} {c : List T.Dart} {q : List U.Dart}
    (he : heights c = heights q) :
    highCount c = highCount q := by
  have hmin : minOn T c = minOn U q := by
    apply le_antisymm <;> apply le_minOn_iff.mpr
    · intro d hd
      have hm : U.height (U.origin d) ∈ heights q := List.mem_map_of_mem hd
      rw [← he] at hm
      obtain ⟨e, he, h⟩ := List.mem_map.mp hm
      exact h ▸ minOn_le he
    · intro d hd
      have hm : T.height (T.origin d) ∈ heights c := List.mem_map_of_mem hd
      rw [he] at hm
      obtain ⟨e, he, h⟩ := List.mem_map.mp hm
      exact h ▸ minOn_le he
  rw [highCount, highCount, hmin, he]

/-- At the root peel, the next root cycle is the head of the ordered replacement, if it exists. -/
theorem rootPeelAt_child (hp : RootPeelAt A T i n) (hm : 3 ≤ (A.cycle T [] i).length)
    {d : T.Dart} (hn : A.next T (A.explore T n) = some d) :
    d ∈ A.cycle T [] i ∧
      (newCycles d (A.cycle T [] i))[0]? = some (A.cycle T [] (i + 1)) := by
  obtain ⟨hi, x, e, hx, he, hne⟩ := hp
  have hd : d ∈ x.2 := Option.some.inj (hn.symm.trans hne) ▸ he
  have hc := trace_active_cycle hx
  rw [hi] at hc
  have hw := (trace_spec A T n).1
  rw [hi, hx] at hw
  have ha := (trace_spec A T n).2.1 x hx
  have hchild := children_of_peel ha hd hn
  have hsucc := twigFrom_succ_of hw.symm
  rw [hchild, List.getElem?_map] at hsucc
  rw [hc]
  refine ⟨hd, ?_⟩
  cases hq : (newCycles d x.2)[0]? with
  | none =>
    have hnil := List.head?_eq_none_iff.mp (by rwa [List.head?_eq_getElem?])
    rcases newCycles_cases hd with h | h | h
    · rw [hc] at hm
      omega
    · obtain ⟨q, hq', _⟩ := h
      rw [hnil] at hq'
      cases hq'
    · obtain ⟨q, q', hq', _⟩ := h
      rw [hnil] at hq'
      cases hq'
  | some q =>
    have hq' : twig A T [] (i + 1) = some (n + 1, q) := by
      simpa only [twig, PeelingAlgorithm.twigStart, Option.bind_some, hq, Option.map_some]
        using hsucc
    rw [cycle_of_twig hq']

/-- The nonnegative test-function mean of the height increment at a live root cycle. -/
noncomputable def heightStepMean (m j : ℕ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' E : {E // Admissible m E},
    ENNReal.ofReal (eventWeight m E.val) * F (eventIncrement m j E.val)

/-- At a revealed history that peels root cycle `i`, the conditional law tests the actual
twig height increment against the oriented event probabilities. -/
theorem rootPeelAt_height_law (hA : A.IsLayers) (hp : RootPeelAt A T i n)
    (hm : 3 ≤ (A.cycle T [] i).length) (F : ℝ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, F (meanHeight (A.cycle U [] (i + 1)) - meanHeight (A.cycle U [] i))
      ∂boltzmann T.perimeter) =
      boltzmann T.perimeter S * heightStepMean (A.cycle T [] i).length
        (highCount (A.cycle T [] i)) F := by
  obtain ⟨hi, x, d, hx, hd, hn⟩ := hp
  have hp : RootPeelAt A T i n := ⟨hi, x, d, hx, hd, hn⟩
  have hc := trace_active_mem A T n hx
  have he := trace_active_cycle hx
  rw [hi] at he
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  have hstay : ∀ U ∈ S,
      meanHeight (A.cycle U [] (i + 1)) - meanHeight (A.cycle U [] i) =
        eventIncrement x.2.length (highCount x.2)
          (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length)) := by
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
    obtain ⟨hdu, hqu⟩ := rootPeelAt_child hpu hmu hnu
    have hhu : (A.explore U n).holes =
        L.map (List.map (across f)) ++ A.cycle U [] i :: R.map (List.map (across f)) := by
      rw [hf.holes, hh, List.map_append, List.map_cons, hcu]
    have hhigh : highCount (A.cycle U [] i) = highCount x.2 :=
      highCount_eq_of_heights_eq (by rw [hcu]; exact heights_map_across hA hf hc)
    simpa only [hlen, hhigh, List.length_map] using
      decoded_root_height_increment hA hmu hhu hdu hnu hqu
  have hS := nullMeasurableSet_history T.perimeter A T n
  change (∫⁻ U in S, _ ∂_) = _
  rw [lintegral_congr_ae ((ae_restrict_iff'₀ hS).mpr
    (Eventually.of_forall fun U hU => congrArg F (hstay U hU))), he]
  have h := one_step_height_law A hh hk hn (highCount x.2) F
  have hpos := boltzmann_history_pos reachableRegions A T n
  let := boltzmannProbability T.perimeter T.perimeter_pos
  have heq := congrArg (fun z => z * boltzmann T.perimeter S) h
  rw [ENNReal.div_mul_cancel hpos.ne' (measure_ne_top _ _), mul_comm] at heq
  exact heq


/-- The trace index stays fixed or increases by one at each exploration step. -/
theorem trace_index_bounds (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (trace A T n).2.length ≤ (trace A T (n + 1)).2.length ∧
      (trace A T (n + 1)).2.length ≤ (trace A T n).2.length + 1 := by
  cases h : trace A T n with
  | mk x w =>
    cases x with
    | none => simp [trace, h]
    | some x =>
      cases hn : A.next T (A.explore T n) with
      | none => simp [trace, h, hn]
      | some d => by_cases hd : d ∈ x.2 <;> simp [trace, h, hn, hd]

/-- At a root peel the trace index increases. -/
theorem RootPeelAt.index_succ (hp : RootPeelAt A T i n) :
    (trace A T (n + 1)).2.length = i + 1 := by
  obtain ⟨hi, x, d, hx, hd, hn⟩ := hp
  cases hs : trace A T n with
  | mk x' w =>
    simp only [hs] at hx hi
    subst x'
    simp [trace, hs, hn, hd, hi]

/-- The global peel time of a given live root cycle is unique. -/
theorem RootPeelAt.unique {m : ℕ} (hn : RootPeelAt A T i n) (hm : RootPeelAt A T i m) :
    n = m := by
  have hmono : Monotone fun k => (trace A T k).2.length :=
    monotone_nat_of_le_succ fun k => (trace_index_bounds A T k).1
  rcases lt_trichotomy n m with h | h | h
  · have hh : (trace A T (n + 1)).2.length ≤ (trace A T m).2.length :=
      hmono (Nat.succ_le_of_lt h)
    rw [hn.index_succ, hm.1] at hh
    omega
  · exact h
  · have hh : (trace A T (m + 1)).2.length ≤ (trace A T n).2.length :=
      hmono (Nat.succ_le_of_lt h)
    rw [hm.index_succ, hn.1] at hh
    omega

/-- On a finite triangulation explored by layers, each live root cycle is peeled at some
exploration step. -/
theorem exists_rootPeelAt (hA : A.IsLayers) [Finite T.Dart] (hc : A.cycle T [] i ≠ []) :
    ∃ n, RootPeelAt A T i n := by
  obtain ⟨N, hN⟩ : ∃ n, A.next T (A.explore T n) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using stopTime_lt_top A T
  have hE : ∃ n, i < (trace A T n).2.length :=
    ⟨N + (i + 1), (Nat.lt_succ_self i).trans_le
      (trace_grows_after_exhaustion A (IsLayers.holes_of_next_none hA hN) hN (i + 1))⟩
  have hfind := Nat.find_spec hE
  cases hn : Nat.find hE with
  | zero => simp [hn, trace] at hfind
  | succ n =>
    have hbefore : (trace A T n).2.length ≤ i := by
      exact le_of_not_gt (Nat.find_min hE (by omega))
    have hi : (trace A T n).2.length = i := by
      have hh := (trace_index_bounds A T n).2
      rw [hn] at hfind
      omega
    cases hs : trace A T n with
    | mk x w =>
      have hw : w.length = i := by simpa [hs] using hi
      cases x with
      | none =>
        have ht := (trace_spec A T n).1
        rw [hi, hs] at ht
        exact (hc (cycle_of_twig_none (by simpa [twig, PeelingAlgorithm.twigStart] using
          ht.symm))).elim
      | some x =>
        cases hd : A.next T (A.explore T n) with
        | none => simp [hn, trace, hs, hd, hw] at hfind
        | some d =>
          by_cases hdx : d ∈ x.2
          · exact ⟨n, hi, x, d, by rw [hs], hdx, hd⟩
          · simp [hn, trace, hs, hd, hdx, hw] at hfind


/-- The state of the root cycle on a root-peel event is invariant under history isomorphism. -/
theorem rootPeelAt_state_eq (hA : A.IsLayers) (hp : RootPeelAt A T i n)
    {f : T.Dart → U.Dart} (hf : IsIso f (A.explore T n) (A.explore U n)) :
    (A.cycle U [] i).length = (A.cycle T [] i).length ∧
      highCount (A.cycle U [] i) = highCount (A.cycle T [] i) := by
  obtain ⟨hi, x, d, hx, hd, hn⟩ := hp
  have ht := trace_iso A hf
  have hu : (trace A U n).1 = some (x.1, x.2.map (across f)) := by rw [ht, hx]; rfl
  have he := trace_active_cycle hx
  have he' := trace_active_cycle hu
  rw [hi] at he
  rw [show (trace A U n).2.length = i by rw [ht, hi]] at he'
  rw [he', he]
  exact ⟨List.length_map _, highCount_eq_of_heights_eq
    (heights_map_across hA hf (trace_active_mem A T n hx))⟩

/-- The guarded peel event at a root cycle of perimeter at least three. -/
def largeRootPeel (A : PeelingAlgorithm) (i n : ℕ) : Set Triangulation :=
  {T | RootPeelAt A T i n ∧ 3 ≤ (A.cycle T [] i).length}

/-- The guarded peel event is preserved by isomorphism of histories. -/
theorem largeRootPeel_iff (hA : A.IsLayers) {f : T.Dart → U.Dart}
    (hf : IsIso f (A.explore T n) (A.explore U n)) :
    T ∈ largeRootPeel A i n ↔ U ∈ largeRootPeel A i n := by
  have hp := rootPeelAt_iff_of_iso (i := i) hf
  change (RootPeelAt A T i n ∧ _) ↔ (RootPeelAt A U i n ∧ _)
  constructor
  · intro h
    exact ⟨hp.mp h.1, (rootPeelAt_state_eq hA h.1 hf).1.symm ▸ h.2⟩
  · intro h
    have ht := hp.mpr h.1
    exact ⟨ht, (rootPeelAt_state_eq hA ht hf).1 ▸ h.2⟩

/-- The root-step guard and its perimeter cutoff are measurable before peeling. -/
theorem measurableSet_largeRootPeel (hA : A.IsLayers) (i n : ℕ) :
    MeasurableSet[A.filtration n] (largeRootPeel A i n) := by
  have hm : StronglyMeasurable[A.filtration n]
      (fun T => if T ∈ largeRootPeel A i n then (1 : ℝ) else 0) := by
    apply stronglyMeasurable_history measurableSet_history A n
    rintro T U ⟨f, hf⟩
    simp only [largeRootPeel_iff hA hf]
  convert measurableSet_eq_fun hm.measurable (measurable_const (a := (1 : ℝ))) using 1
  ext T
  simp

/-- A conditional identity on each revealed history transfers to test sets measurable
at the corresponding random root peel. -/
theorem setLIntegral_root_of_history (hA : A.IsLayers) (p i : ℕ)
    (P Q : Triangulation → ℝ≥0∞) (B : Set Triangulation)
    (hB : ∀ n : ℕ, MeasurableSet[A.filtration n] (B ∩ largeRootPeel A i n))
    (hQ : ∀ {T U : Triangulation} {n : ℕ} {f : T.Dart → U.Dart},
      T ∈ largeRootPeel A i n → IsIso f (A.explore T n) (A.explore U n) → Q U = Q T)
    (hlocal : ∀ n T, T ∈ largeRootPeel A i n →
      let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
      (∫⁻ U in S, P U ∂boltzmann T.perimeter) = boltzmann T.perimeter S * Q T) :
    (∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length}, P T ∂boltzmann p) =
      ∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length}, Q T ∂boltzmann p := by
  let D (n : ℕ) := B ∩ largeRootPeel A i n
  have he : B ∩ {T | 3 ≤ (A.cycle T [] i).length} =ᵐ[boltzmann p] ⋃ n, D n := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    let := ht.1
    apply propext
    constructor
    · rintro ⟨hB, hm⟩
      change 3 ≤ (A.cycle T [] i).length at hm
      have hne : A.cycle T [] i ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨n, hn⟩ := exists_rootPeelAt hA hne
      exact mem_iUnion.mpr ⟨n, hB, hn, hm⟩
    · intro h
      obtain ⟨n, hB, hn, hm⟩ := mem_iUnion.mp h
      exact ⟨hB, hm⟩
  have hd : Pairwise fun n m => Disjoint (D n) (D m) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro T hn hm
    exact hnm (RootPeelAt.unique hn.2.1 hm.2.1)
  have hD (n : ℕ) : MeasurableSet (D n) := (A.filtration.le n) _ (hB n)
  change (∫⁻ T in _, P T ∂_) = ∫⁻ T in _, Q T ∂_
  rw [Measure.restrict_congr_set he, lintegral_iUnion hD hd, lintegral_iUnion hD hd]
  apply tsum_congr
  intro n
  have hG := measurableSet_largeRootPeel hA i n
  let G := largeRootPeel A i n
  have hsub : D n ⊆ G := inter_subset_right
  have heq := setLIntegral_eq_of_history A n p (G.indicator P) (G.indicator Q) (fun T _ hp => by
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    have hS := nullMeasurableSet_history p A T n
    have hAE {X Y : Triangulation → ℝ≥0∞} (h : ∀ U ∈ S, X U = Y U) :
        X =ᵐ[(boltzmann p).restrict S] Y :=
      (ae_restrict_iff'₀ hS).mpr (Eventually.of_forall h)
    change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
    by_cases hT : T ∈ G
    · have hP : G.indicator P =ᵐ[(boltzmann p).restrict S] P := hAE
        (fun U ⟨f, hf⟩ => Set.indicator_of_mem ((largeRootPeel_iff hA hf).mp hT) P)
      have hQ' : G.indicator Q =ᵐ[(boltzmann p).restrict S] fun _ => Q T := hAE
        (fun U ⟨f, hf⟩ => by
          rw [Set.indicator_of_mem ((largeRootPeel_iff hA hf).mp hT)]
          exact hQ hT hf)
      rw [lintegral_congr_ae hP, lintegral_congr_ae hQ', lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
      simpa only [hp] using hlocal n T hT
    · apply lintegral_congr_ae
      apply hAE
      rintro U ⟨f, hf⟩
      have hU : U ∉ G := fun h => hT ((largeRootPeel_iff hA hf).mpr h)
      rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]) (hB n)
  have hm := ae_restrict_mem (μ := boltzmann p) (hD n)
  rw [lintegral_congr_ae (hm.mono fun T hT => Set.indicator_of_mem (hsub hT) P),
    lintegral_congr_ae (hm.mono fun T hT => Set.indicator_of_mem (hsub hT) Q)] at heq
  exact heq


/-- Transfer the conditional height law to a random root-twig peel. A test set may depend on
the past, provided its intersection with each possible peel time is measurable by that time. -/
theorem setLIntegral_root_height (hA : A.IsLayers) (p i : ℕ) (F : ℝ → ℝ≥0∞)
    (B : Set Triangulation)
    (hB : ∀ n : ℕ, MeasurableSet[A.filtration n] (B ∩ largeRootPeel A i n)) :
    (∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
      F (meanHeight (A.cycle T [] (i + 1)) - meanHeight (A.cycle T [] i)) ∂boltzmann p) =
    ∫⁻ T in B ∩ {T | 3 ≤ (A.cycle T [] i).length},
      heightStepMean (A.cycle T [] i).length (highCount (A.cycle T [] i)) F ∂boltzmann p := by
  apply setLIntegral_root_of_history hA p i _ _ B hB
  · intro T U n f hT hf
    obtain ⟨hm, hj⟩ := rootPeelAt_state_eq hA hT.1 hf
    rw [hm, hj]
  · intro n T hT
    exact rootPeelAt_height_law hA hT.1 hT.2 F

/-- The trace index is monotone. -/
theorem trace_index_mono (A : PeelingAlgorithm) (T : Triangulation) :
    Monotone fun n => (trace A T n).2.length :=
  monotone_nat_of_le_succ fun n => (trace_index_bounds A T n).1

private theorem trace_eq_of_length_eq_succ (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (h : (trace A T (n + 1)).2.length = (trace A T n).2.length) :
    trace A T (n + 1) = trace A T n := by
  cases hs : trace A T n with
  | mk x w =>
    cases x with
    | none => simp [trace, hs] at h
    | some x =>
      cases hn : A.next T (A.explore T n) with
      | none => simp [trace, hs, hn]
      | some d =>
        by_cases hd : d ∈ x.2
        · simp [trace, hs, hn, hd] at h
        · simp [trace, hs, hn, hd]

/-- Every trace index is eventually exceeded along a peeling by layers. -/
theorem tendsto_trace_index (hA : A.IsLayers) (T : Triangulation) :
    Tendsto (fun n => (trace A T n).2.length) atTop atTop := by
  apply (trace_index_mono A T).tendsto_atTop_atTop_iff.mpr
  intro i
  by_contra! h
  let R := Set.range fun n => (trace A T n).2.length
  have hb : BddAbove R := ⟨i, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
  have hR : R.Nonempty := Set.range_nonempty _
  obtain ⟨n, hn⟩ : sSup R ∈ R := Nat.sSup_mem hR hb
  have hlen (m : ℕ) (hm : n ≤ m) : (trace A T m).2.length = (trace A T n).2.length :=
    le_antisymm ((le_csSup hb ⟨m, rfl⟩).trans_eq hn.symm) (trace_index_mono A T hm)
  have he (m : ℕ) (hm : n ≤ m) : trace A T m = trace A T n := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      exact trace_eq_of_length_eq_succ A T k
        ((hlen (k + 1) (hk.trans (Nat.le_succ k))).trans (hlen k hk).symm)
  cases hs : trace A T n with
  | mk x w =>
    cases x with
    | none =>
      have hh := he (n + 1) (Nat.le_succ n)
      have hh' := congrArg (fun s : Option (ℕ × List T.Dart) × List (ℕ × ℕ) => s.2.length) hh
      simp [trace, hs] at hh'
    | some x =>
      have hx : (trace A T n).1 = some x := by rw [hs]
      have hrecord := twigFrom_recorded (A := A)
        (by simp [Recorded, PeelingAlgorithm.explore, start])
        ((trace_spec A T n).1.symm.trans hx)
      have halive := (trace_spec A T n).2.1 x hx
      obtain ⟨m, hm⟩ := peeled_of_isLayers reachableRegions hA hrecord
      have hnm : n ≤ m := le_of_not_gt fun hmn => halive.2 m hmn hm
      obtain ⟨_, d, hd, hnext⟩ := hm
      have hxm : (trace A T m).1 = some x := by rw [he m hnm, hx]
      have hp : RootPeelAt A T (trace A T m).2.length m :=
        ⟨rfl, x, d, hxm, hd, hnext⟩
      have hh := hp.index_succ
      rw [hlen (m + 1) (hnm.trans (Nat.le_succ _)), hlen m hnm] at hh
      omega

/-- Each earlier twig index occurs in the trace by the time the trace reaches a later index. -/
theorem exists_trace_index_le (hj : i ≤ (trace A T n).2.length) :
    ∃ m ≤ n, (trace A T m).2.length = i := by
  induction n with
  | zero =>
    have : i = 0 := by simpa [trace] using hj
    exact ⟨0, le_rfl, by simp [trace, this]⟩
  | succ n ih =>
    by_cases h : i ≤ (trace A T n).2.length
    · obtain ⟨m, hm, he⟩ := ih h
      exact ⟨m, hm.trans (Nat.le_succ _), he⟩
    · have hstep := (trace_index_bounds A T n).2
      exact ⟨n + 1, le_rfl, by omega⟩

/-- When the trace has reached index `i`, the perimeter and high count at that index
are determined by the global exploration history. -/
theorem root_word_eq_of_history (hA : A.IsLayers) {f : T.Dart → U.Dart}
    (hf : IsIso f (A.explore T n) (A.explore U n)) (hi : i ≤ (trace A T n).2.length) :
    heights (A.cycle U [] i) = heights (A.cycle T [] i) := by
  obtain ⟨m, hm, hj⟩ := exists_trace_index_le hi
  have hf' := explore_isIso_of_le reachableRegions A hm hf
  have ht := trace_iso A hf'
  have hu : (trace A U m).2.length = i := by rw [ht, hj]
  cases hx : (trace A T m).1 with
  | none =>
    have ht' := (trace_spec A T m).1
    have hu' := (trace_spec A U m).1
    rw [hj, hx] at ht'
    rw [hu, ht, hx, Option.map_none] at hu'
    have hT : A.cycle T [] i = [] := cycle_of_twig_none
      (by simpa [twig, PeelingAlgorithm.twigStart] using ht'.symm)
    have hU : A.cycle U [] i = [] := cycle_of_twig_none
      (by simpa [twig, PeelingAlgorithm.twigStart] using hu'.symm)
    simp [hT, hU, heights]
  | some x =>
    have hxu : (trace A U m).1 = some (x.1, x.2.map (across f)) := by rw [ht, hx]; rfl
    have he := trace_active_cycle hx
    have he' := trace_active_cycle hxu
    rw [hj] at he
    rw [hu] at he'
    rw [he', he]
    exact heights_map_across hA hf' (trace_active_mem A T m hx)


end Lemma13Geometry
end PlanarMapsGrowthFragmentations
