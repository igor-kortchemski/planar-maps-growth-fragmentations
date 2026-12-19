/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteNormalization
public import PlanarMapsGrowthFragmentations.Counting.RootStepProbability

/-!
# Single-hole tests used in the cycle-weight normalization
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation WithHoles PeelingD2 UIPT RootStep BoltzmannProbability

/-- The peeling outcome of a polygon at the prescribed boundary index. -/
def outcomeEvent (p k : ℕ) (e : Event) : Set Triangulation :=
  {T | T.perimeter = p ∧ ∃ d : T.Dart, T.boundary[k]? = some d ∧
    event d (after d T.boundary) = e}

/-- The single-polygon outcome is determined by the radius-`p + 3` ball. -/
theorem outcomeEvent_ball_invariant {p k : ℕ} (hk : k < p) (e : Event)
    (T V : Triangulation) (hTV : T.toRootedMap.AgreeUpTo (p + 3) V.toRootedMap) :
    T ∈ outcomeEvent p k e ↔ V ∈ outcomeEvent p k e := by
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr hTV
  have move {T V : Triangulation} (f : BallIso (p + 3) T.toRootedMap V.toRootedMap)
      (hT : T ∈ outcomeEvent p k e) : V ∈ outcomeEvent p k e := by
    obtain ⟨hp, d, hd, he⟩ := hT
    have hr : T.perimeter + 1 ≤ p + 3 := by omega
    have hf := isIso_start_of_ballIso f hr
    have hp' := (perimeter_eq_of_ballIso f (by omega)).symm.trans hp
    have hdmem := List.mem_of_getElem? hd
    have hdk : k < T.boundary.length := by simpa only [length_boundary, hp] using hk
    have hdk' : k < V.boundary.length := by simpa only [length_boundary, hp'] using hk
    have hdp : d = contour T.toRootedMap k := by
      rw [List.getElem?_eq_getElem hdk, getElem_boundary hdk] at hd
      exact Option.some.inj hd.symm
    have hdp' : V.boundary[k]? = some (f.darts d) := by
      rw [List.getElem?_eq_getElem hdk', getElem_boundary hdk', hdp, contour_map f _ (by omega)]
    have hbd (a : T.Dart) (ha : a ∈ T.boundary) : a ∈ near T.toRootedMap p := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [getElem_boundary hi]
      exact near_mono (by rw [length_boundary, hp] at hi; omega) (contour_near _ _)
    have hbd' (a : T.Dart) (ha : a ∈ T.boundary) : across f.darts a = f.darts a := by
      rw [across, edge_map f (near_mono (by omega) (hbd a ha))
        (near_mono (by omega) (edge_near_succ (hbd a ha))), V.edge_edge]
    have hmap : V.boundary = T.boundary.map (across f.darts) := List.cons.inj hf.holes |>.1
    have ha := after_map_across hf (Valid.start T.perimeter_pos) (by simp [start]) hdmem
    rw [← hmap, hbd' d hdmem] at ha
    have hmem {z : T.Dart} (hz : z ∈ after d T.boundary) : z ∈ T.boundary :=
      (mem_cons_after_iff hdmem).mp (List.mem_cons_of_mem _ hz)
    have ha' : (after d T.boundary).map (across f.darts) = (after d T.boundary).map f.darts :=
      List.map_congr_left (fun z hz => hbd' z (hmem hz))
    rw [ha'] at ha
    have hdr := hbd d hdmem
    have hde := edge_near_succ hdr
    have hdf : T.face d ∈ near T.toRootedMap (p + 1) := vertex_near hde
    have hev := event_map f (near_mono (by omega) hdr) (near_mono (by omega) hde)
      (near_mono (by omega) hdf) (near_mono (by omega) (edge_near_succ hdf))
      (fun z hz => near_mono (by omega) (hbd z (hmem hz)))
    exact ⟨hp', _, hdp', ha.symm ▸ hev.symm.trans he⟩
  exact ⟨move f, move f.symm⟩

/-- Every single-polygon outcome event is measurable. -/
theorem measurableSet_outcomeEvent {p k : ℕ} (hk : k < p) (e : Event) :
    MeasurableSet (outcomeEvent p k e) :=
  measurableSet_of_ball_invariant _ (outcomeEvent_ball_invariant hk e)

private theorem holes_length_of_outcome {T : Triangulation} {d : T.Dart}
    (hd : d ∈ T.boundary) :
    ((start T.toRootedMap).peel d).holes.length =
      match event d (after d T.boundary) with
      | .close => 0
      | .split _ => 2
      | .grow => 1 := by
  rw [holes_peel_start hd]
  have hh := congrArg List.length (peelHole_perimeters d (after d T.boundary))
  cases he : event d (after d T.boundary) <;> simpa only [he, List.length_map, List.length_cons,
    List.length_nil] using hh

/-- A growth outcome has the Boltzmann discovery probability. -/
theorem boltzmann_outcome_grow (hR : ReachableRegions) {p k : ℕ} (hk : k < p) :
    boltzmann p (outcomeEvent p k .grow) = ENNReal.ofReal (bNew p) := by
  have hEq : outcomeEvent p k .grow = growEvent p k univ := by
    ext T
    constructor
    · rintro ⟨hp, d, hd, he⟩
      have hdm := List.mem_of_getElem? hd
      let H := (start T.toRootedMap).peel d
      have hh : H.Reachable := .peel _ _ .start ⟨T.boundary, by simp [start], hdm⟩
      obtain ⟨c, hc⟩ : ∃ c, H.holes = [c] := by
        apply List.length_eq_one_iff.mp
        simpa [H, he] using holes_length_of_outcome hdm
      obtain ⟨t, ht, -⟩ := exists_filling_unique hR hh (hc ▸ List.mem_cons_self (a := c))
      exact ⟨hp, t, mem_univ _, d, hd, he, c, hc, ht⟩
    · rintro ⟨hp, t, -, d, hd, he, -⟩
      exact ⟨hp, d, hd, he⟩
  have : IsProbabilityMeasure (boltzmann (p + 1)) := boltzmannProbability _ (by omega)
  rw [hEq, boltzmann_grow (fun _ _ _ _ => isFilling_iff_iso) hk MeasurableSet.univ,
    measure_univ, mul_one]

/-- A split outcome has the Boltzmann probability of its ordered split index. -/
theorem boltzmann_outcome_split (hR : ReachableRegions) {p k j : ℕ} (hk : k < p)
    (hj : j < p) :
    boltzmann p (outcomeEvent p k (.split j)) = ENNReal.ofReal (bSplit p j) := by
  have hEq : outcomeEvent p k (.split j) = splitEvent p k j univ univ := by
    ext T
    constructor
    · rintro ⟨hp, d, hd, he⟩
      have hdm := List.mem_of_getElem? hd
      let H := (start T.toRootedMap).peel d
      have hh : H.Reachable := .peel _ _ .start ⟨T.boundary, by simp [start], hdm⟩
      obtain ⟨c, c', hc⟩ : ∃ c c', H.holes = [c, c'] := by
        have hlen : H.holes.length = 2 := by simpa [H, he] using holes_length_of_outcome hdm
        exact ⟨H.holes[0]'(by omega), H.holes[1]'(by omega), by
          apply List.ext_getElem
          · simpa using hlen
          · intro i hi _
            have hi' : i < 2 := hlen ▸ hi
            interval_cases i <;> rfl⟩
      have hcm : c ∈ H.holes := by simp [hc]
      have hcm' : c' ∈ H.holes := by simp [hc]
      obtain ⟨t, ht, -⟩ := exists_filling_unique hR hh hcm
      obtain ⟨u, hu, -⟩ := exists_filling_unique hR hh hcm'
      exact ⟨hp, t, mem_univ _, u, mem_univ _, d, hd, he, c, c', hc, ht, hu⟩
    · rintro ⟨hp, t, -, u, -, d, hd, he, -⟩
      exact ⟨hp, d, hd, he⟩
  have : IsProbabilityMeasure (boltzmann (j + 1)) := boltzmannProbability _ (by omega)
  have : IsProbabilityMeasure (boltzmann (p - j)) := boltzmannProbability _ (by omega)
  rw [hEq, boltzmann_split (fun _ _ _ _ => isFilling_iff_iso) hk hj MeasurableSet.univ
    MeasurableSet.univ, measure_univ, measure_univ, mul_one, mul_one]

private theorem cycle_pos {p : ℕ} (hp : 0 < p) : 0 < cycleWeight p := by
  apply div_pos _ (Z_pos partitionFunction hp)
  unfold C
  have : 0 < (p : ℝ) := by exact_mod_cast hp
  positivity

private theorem sum_cycles_nonneg {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {l : List (List T.Dart)} (hl : ∀ c ∈ l, c ∈ H.holes) :
    0 ≤ (l.map fun c => cycleWeight c.length).sum := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact (cycle_pos (List.length_pos_iff.mpr ((valid_of_reachable hH).nonempty c (hl c hc)))).le

/-- The finite branching law and the harmonic cycle weights preserve the normalized cycle
expectation over one step, even when the algorithm stops. -/
theorem cycleStep_of_harmonic (hR : ReachableRegions) (hfin : FiniteLaw) (hf : CycleHarmonic) :
    CycleStep := by
  intro A T₀ n
  let p := T₀.perimeter
  let H := A.explore T₀ n
  let S := historyEvent A T₀ n
  let μ := boltzmann p
  let ν := μ.restrict S
  let w := cycleWeight p
  have hw : 0 < w := cycle_pos T₀.perimeter_pos
  have hS : MeasurableSet S := measurableSet_historyEvent hR A T₀ n
  change (∫⁻ T, ENNReal.ofReal (A.M (n + 1) T / w) ∂ν) =
    ENNReal.ofReal (A.M n T₀ / w) * μ S
  have prev {T : Triangulation} (hT : T ∈ S) : A.M n T = A.M n T₀ := by
    have h := congrArg (fun l : List ℕ => (l.map cycleWeight).sum) (same_perimeters hT)
    simpa only [PeelingAlgorithm.M, List.map_map, Function.comp_def] using h.symm
  have hH := explore_reachable A T₀ n
  have hv := valid_of_reachable hH
  rcases hnext : A.next T₀ H with _ | d
  · have he : (fun T => ENNReal.ofReal (A.M (n + 1) T / w)) =ᵐ[ν]
        fun _ => ENNReal.ofReal (A.M n T₀ / w) := by
      filter_upwards [ae_restrict_mem hS] with T hT
      obtain ⟨f, hf⟩ := hT
      have hh := A.next_eq T₀ T H (A.explore T n) f hH (explore_reachable A T n) hf
      rw [hnext] at hh
      have hnext' : A.next T (A.explore T n) = none := hh
      simp only [PeelingAlgorithm.M, PeelingAlgorithm.explore, hnext']
      exact congrArg (fun x : ℝ => ENNReal.ofReal (x / w)) (prev ⟨f, hf⟩)
    rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]
  · obtain ⟨c, hc, hd⟩ := A.mem_hole T₀ H d hnext
    obtain ⟨l, u, hlu⟩ := List.append_of_mem hc
    obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
    let j := l.length
    let q := c.length
    have hj : j < H.holes.length := by dsimp [j]; rw [hlu]; simp
    have hcj : H.holes[j]? = some c := by simp [j, hlu]
    have hq : 0 < q := by omega
    let rest := (l.map fun c => cycleWeight c.length).sum +
      (u.map fun c => cycleWeight c.length).sum
    have hrest : 0 ≤ rest :=
      add_nonneg (sum_cycles_nonneg hH fun z hz => hlu ▸ List.mem_append_left _ hz)
        (sum_cycles_nonneg hH fun z hz => hlu ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have hprev : A.M n T₀ = rest + cycleWeight q := by
      simp only [PeelingAlgorithm.M, show A.explore T₀ n = H from rfl, hlu, List.map_append,
        List.map_cons, List.sum_append, List.sum_cons, rest, q]
      ring
    let D (e : Event) (i : ℕ) := if i = j then outcomeEvent q k e else univ
    let L (e : Event) := fillingEvent A n H (D e)
    have hD (e : Event) (i : ℕ) : MeasurableSet (D e i) := by
      by_cases hi : i = j
      · simpa [D, hi] using measurableSet_outcomeEvent hk e
      · simp [D, hi]
    have hL (e : Event) : MeasurableSet (L e) := by
      obtain ⟨R, hR⟩ := fillingEvent_of_ball_invariant hR A T₀ n (D e) (hD e)
        (fun _ => q + 3) (by
          intro i T V hTV
          by_cases hi : i = j
          · simpa [D, hi] using outcomeEvent_ball_invariant hk e T V hTV
          · simp [D, hi])
      exact measurableSet_of_ball_invariant R hR
    have hLS (e : Event) : L e ⊆ S := fun _ h => h.1
    have hmass (e : Event) : μ (L e) = μ S * boltzmann q (outcomeEvent q k e) := by
      have hb := (hfin A T₀ n).1
      change μ S = ENNReal.ofReal (boltzmannWeight p H) at hb
      rw [hb]
      have h := (hfin A T₀ n).2 (D e) (hD e)
      change μ (L e) = ENNReal.ofReal (boltzmannWeight p H) *
        ∏ i : Fin H.holes.length, boltzmann H.holes[i].length (D e i) at h
      rw [h]
      congr 1
      let J : Fin H.holes.length := ⟨j, hj⟩
      have hcJ : H.holes[J] = c := by
        simpa only [List.getElem?_eq_getElem hj, Option.some.injEq, Fin.getElem_fin] using hcj
      rw [Finset.prod_eq_single J]
      · simp [D, J, hcJ, q]
      · intro i _ hi
        have hne : i.val ≠ j := fun h => hi (Fin.ext h)
        have : IsProbabilityMeasure (boltzmann H.holes[i].length) :=
          boltzmannProbability _ (List.length_pos_iff.mpr
            (hv.nonempty _ (List.getElem_mem i.isLt)))
        simp [D, hne]
      · simp
    let child (e : Event) : ℝ := match e with
      | .close => 0
      | .grow => cycleWeight (q + 1)
      | .split i => cycleWeight (i + 1) + cycleWeight (q - i)
    have data (T : Triangulation) (hT : T ∈ S) : ∃ e : Event,
        (∀ i, e = .split i → i < q) ∧ (∀ e', T ∈ L e' ↔ e = e') ∧
        A.M (n + 1) T = rest + child e := by
      let J := A.explore T n
      obtain ⟨g, hg⟩ := hT
      have hJ := explore_reachable A T n
      obtain ⟨P, hP⟩ := hR T J hJ
      let g' := across g
      let c' := c.map g'
      let d' := g' d
      have hd' : d' ∈ c' := List.mem_map_of_mem hd
      have hc' : c' ∈ J.holes := mapped_hole_mem hg hc
      have hlen : c'.length = q := List.length_map _
      have hk' : k < c'.length := hlen.symm ▸ hk
      have hdk : c'[k] = d' := by simp [c', d', List.getElem_map, hkd]
      let e := event d' (after d' c')
      have hrot := congrArg List.length (cons_after hd')
      simp only [List.length_rotate] at hrot
      have hj' : J.holes[j]? = some c' := by
        rw [hg.holes, List.getElem?_map, hcj, Option.map_some]
      have hn' : A.next T J = some d' := by
        rw [A.next_eq T₀ T H J g hH hJ hg, hnext]; rfl
      refine ⟨e, fun i hi => (event_split_lt hi).trans_le (hrot.trans hlen).le, ?_, ?_⟩
      · intro e'
        have test {t : Triangulation} (ht : T.IsFilling c' t) :
            t ∈ outcomeEvent q k e' ↔ e = e' := by
          have hp' : t.perimeter = q := (isFilling_perimeter ht).trans hlen
          have hkt : k < t.boundary.length := by rwa [length_boundary, hp']
          have he := (event_peel_filling hR hJ hc' ht hk' hkt)
          rw [hdk] at he
          constructor
          · rintro ⟨-, a, ha, he'⟩
            rw [List.getElem?_eq_getElem hkt] at ha
            exact he.trans ((Option.some.inj ha).symm ▸ he')
          · intro h
            exact ⟨hp', _, List.getElem?_eq_getElem hkt, he.symm.trans h⟩
        constructor
        · intro h
          obtain ⟨t, ht, hct⟩ := h.2 j c' hj'
          exact (test hct).mp (by simpa [D] using ht)
        · intro he
          refine ⟨⟨g, hg⟩, ?_⟩
          intro i a ha
          obtain ⟨t, ht, -⟩ := exists_filling_unique hR hJ (List.mem_of_getElem? ha)
          by_cases hi : i = j
          · subst i
            have heq : a = c' := Option.some.inj (ha.symm.trans hj')
            subst a
            exact ⟨t, by simpa [D] using (test ht).mpr he, ht⟩
          · exact ⟨t, by simp [D, hi], ht⟩
      · have hop : J.holes = l.map (List.map g') ++ c' :: u.map (List.map g') := by
          rw [hg.holes, hlu, List.map_append, List.map_cons]
        have hholes := peel_holes_append hP hop hd'
        have hper := peelHole_perimeters d' (after d' c')
        rw [hrot, hlen] at hper
        have hcycles := congrArg (fun l : List ℕ => (l.map cycleWeight).sum) hper
        simp only [List.map_map, Function.comp_def] at hcycles
        unfold PeelingAlgorithm.M
        rw [PeelingAlgorithm.explore]
        change ((match A.next T J with | some x => J.peel x | none => J).holes.map
          fun c : List T.Dart => cycleWeight c.length).sum = _
        rw [hn', hholes]
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
          List.length_map, hcycles, rest, child]
        cases he : event d' (after d' c') <;> simp [he, e] <;> ring
    let F (e : Event) (T : Triangulation) :=
      (L e).indicator (fun _ => ENNReal.ofReal (child e / w)) T
    have hmF (e : Event) : Measurable (F e) := measurable_const.indicator (hL e)
    have hsplit (i : ℕ) (hi : i < q) : 0 ≤ child (.split i) :=
      add_nonneg (cycle_pos (by omega)).le (cycle_pos (by omega)).le
    have hterm : (fun T => ENNReal.ofReal (A.M (n + 1) T / w)) =ᵐ[ν]
        fun T => ENNReal.ofReal (rest / w) +
          (F .grow T + ∑ i ∈ Finset.range q, F (.split i) T) := by
      filter_upwards [ae_restrict_mem hS] with T hT
      obtain ⟨e, he, hmem, hM⟩ := data T hT
      have write : ∀ e', F e' T =
          if e = e' then ENNReal.ofReal (child e' / w) else 0 := by
        intro e'
        simp only [F, indicator, hmem]
      simp_rw [hM, write]
      have hchild : 0 ≤ child e := by
        cases e with
        | close => exact le_rfl
        | grow => exact (cycle_pos (by omega)).le
        | split i => exact hsplit i (he i rfl)
      rw [add_div, ENNReal.ofReal_add (div_nonneg hrest hw.le) (div_nonneg hchild hw.le)]
      congr 1
      cases e with
      | close => simp [child]
      | grow => simp
      | split i =>
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'
          simp [Ne.symm hi']
        · exact fun hn => (hn (Finset.mem_range.mpr (he i rfl))).elim
    have hi (e : Event) : (∫⁻ T, F e T ∂ν) = ENNReal.ofReal (child e / w) * μ (L e) := by
      rw [lintegral_indicator_const (hL e), Measure.restrict_apply (hL e),
        inter_eq_left.mpr (hLS e)]
    rw [lintegral_congr_ae hterm, lintegral_add_left measurable_const,
      lintegral_add_left (hmF .grow), lintegral_finsetSum _ (fun i _ => hmF (.split i)),
      lintegral_const, Measure.restrict_apply_univ, hprev]
    simp_rw [hi, hmass]
    rw [boltzmann_outcome_grow hR (p := q) hk]
    have bnonneg (i : ℕ) (hi : i ∈ Finset.range q) : 0 ≤ bSplit q i := by
      unfold bSplit
      have hi' := Finset.mem_range.mp hi
      have hz₁ := Z_pos partitionFunction (p := i + 1) (by omega)
      have hz₂ := Z_pos partitionFunction (p := q - i) (by omega)
      have hz := Z_pos partitionFunction hq
      positivity
    have hsum : (∑ i ∈ Finset.range q, ENNReal.ofReal (child (.split i) / w) *
        (μ S * boltzmann q (outcomeEvent q k (.split i)))) =
        (∑ i ∈ Finset.range q, ENNReal.ofReal (bSplit q i * child (.split i) / w)) * μ S := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hr := boltzmann_outcome_split hR (p := q) (j := i) hk (Finset.mem_range.mp hi)
      rw [hr, mul_div_assoc, ENNReal.ofReal_mul (bnonneg i hi)]
      ac_rfl
    have hg : 0 ≤ bNew q := by
      unfold bNew criticalWeight
      have hz := Z_pos partitionFunction hq
      have hz' := Z_pos partitionFunction (p := q + 1) (by omega)
      positivity
    have hgprod :
        ENNReal.ofReal (child .grow / w) * (μ S * ENNReal.ofReal (bNew q)) =
          ENNReal.ofReal (bNew q * child .grow / w) * μ S := by
      rw [mul_div_assoc, ENNReal.ofReal_mul hg]
      ac_rfl
    rw [hgprod, hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i hi =>
      div_nonneg (mul_nonneg (bnonneg i hi) (hsplit i (Finset.mem_range.mp hi))) hw.le),
      ← Finset.sum_div]
    have hn : 0 ≤ bNew q * child .grow / w :=
      div_nonneg (mul_nonneg hg (cycle_pos (by omega)).le) hw.le
    have hs : 0 ≤ (∑ i ∈ Finset.range q, bSplit q i * child (.split i)) / w := by
      exact div_nonneg (Finset.sum_nonneg fun i hi =>
        mul_nonneg (bnonneg i hi) (hsplit i (Finset.mem_range.mp hi))) hw.le
    rw [← add_mul, ← ENNReal.ofReal_add hn hs, ← add_div]
    have hh : bNew q * child .grow + ∑ i ∈ Finset.range q, bSplit q i * child (.split i) =
        cycleWeight q := hf q hq
    rw [hh, ← add_mul, ← ENNReal.ofReal_add (div_nonneg hrest hw.le)
      (div_nonneg (cycle_pos hq).le hw.le), ← add_div]

/-- The infinite half of Proposition 3 under the reachable-regions, finite-law and
cycle-harmonicity inputs. -/
theorem infiniteLaw (hR : ReachableRegions) (hfin : FiniteLaw) (hf : CycleHarmonic) : InfiniteLaw :=
  infiniteLaw_of_cycleExpectation hR hfin
    (cycleExpectation_of_cycleStep hR (cycleStep_of_harmonic hR hfin hf))

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
