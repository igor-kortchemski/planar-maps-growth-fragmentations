/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitWeight

/-!
# Excursions back to large perimeter after a visit to a small state
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Preorder
open scoped ENNReal NNReal Real
open BGW.Probability.TimeChange

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open D61

private def highBy (y : ℝ) (r : ℕ) : Set (ℕ → ℕ) :=
  {w | ∃ k ≤ r, y ≤ w k}

private def high (y : ℝ) : Set (ℕ → ℕ) := {w | ∃ k, y ≤ w k}

private theorem measurableSet_highBy (y : ℝ) (r : ℕ) : MeasurableSet (highBy y r) := by
  rw [show highBy y r = ⋃ k : ℕ, ⋃ _ : k ≤ r, {w : ℕ → ℕ | y ≤ (w k : ℝ)} by
    ext w
    simp [highBy]]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const ((measurable_of_countable _).comp (measurable_pi_apply k))

private theorem measure_highBy (y : ℝ) (B : ℝ≥0∞)
    (hB : ∀ q : ℕ, y ≤ q → B ≤ ENNReal.ofReal (cycleWeight q)) :
    ∀ r p, B * trajectory p (highBy y r) ≤ ENNReal.ofReal (cycleWeight p) := by
  intro r
  induction r with
  | zero =>
    intro p
    have hstart := ae_apply_zero_canonicalChainMeasure perimeterKernel p
    by_cases hp : y ≤ (p : ℝ)
    · exact (mul_le_mul_right (prob_le_one : trajectory p (highBy y 0) ≤ 1) B).trans
        (by simpa using hB p hp)
    · have hnull : trajectory p (highBy y 0) = 0 := by
        apply measure_mono_null (t := {w | w 0 ≠ p}) _ (ae_iff.mp hstart)
        intro w hw he
        exact hp (he ▸ (by simpa [highBy] using hw : y ≤ (w 0 : ℝ)))
      rw [hnull, mul_zero]
      exact zero_le
  | succ r ih =>
    intro p
    by_cases hp : y ≤ (p : ℝ)
    · exact (mul_le_mul_right (prob_le_one : trajectory p (highBy y (r + 1)) ≤ 1) B).trans
        (by simpa using hB p hp)
    let A (q : ℕ) : Set (ℕ → ℕ) := (fun w : ℕ → ℕ => w 1) ⁻¹' {q}
    let U : Set (ℕ → ℕ) :=
      ⋃ q, A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r
    have hstart := ae_apply_zero_canonicalChainMeasure perimeterKernel p
    have he : trajectory p (highBy y (r + 1)) = trajectory p U := by
      apply measure_congr
      filter_upwards [hstart] with w hw
      apply propext
      constructor
      · rintro ⟨k, hk, hy⟩
        have hk0 : k ≠ 0 := by
          rintro rfl
          exact hp (hw ▸ hy)
        exact mem_iUnion.mpr ⟨w 1, rfl, ⟨k - 1, by omega, by
          change y ≤ (w (1 + (k - 1)) : ℝ)
          rwa [show 1 + (k - 1) = k by omega]⟩⟩
      · intro h
        obtain ⟨q, _, k, hk, hy⟩ := mem_iUnion.mp h
        exact ⟨1 + k, by omega, hy⟩
    have hh (q : ℕ) : trajectory p (A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r) =
        perimeterKernel p {q} * trajectory q (highBy y r) := by
      have hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) 1] (A q) :=
        measurableSet_historyCoordinate le_rfl {q}
      have h := Lamperti.canonicalChain_shift_inter_of_measurable p 1 q hA
        (fun _ hw => hw) (measurableSet_highBy y r) (P := perimeterKernel)
      change trajectory p _ = trajectory p (A q) * trajectory q (highBy y r) at h
      rw [h]
      congr 1
      rw [trajectory, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
        map_one_canonicalChainMeasure]
    calc
      _ = B * trajectory p U := by rw [he]
      _ ≤ B * ∑' q, perimeterKernel p {q} * trajectory q (highBy y r) := by
        apply mul_le_mul_right
        simpa only [hh] using measure_iUnion_le (μ := trajectory p)
          (fun q => A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r)
      _ ≤ ∑' q, perimeterKernel p {q} * ENNReal.ofReal (cycleWeight q) := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro q
        rw [mul_left_comm]
        exact mul_le_mul_right (ih q) _
      _ ≤ _ := weight_row_bound p

private theorem measure_high (y : ℝ) (B : ℝ≥0∞)
    (hB : ∀ q : ℕ, y ≤ q → B ≤ ENNReal.ofReal (cycleWeight q)) (p : ℕ) :
    B * trajectory p (high y) ≤ ENNReal.ofReal (cycleWeight p) := by
  have hmon : Monotone (highBy y) :=
    fun _ _ h _ ⟨k, hk, hy⟩ => ⟨k, hk.trans h, hy⟩
  rw [show high y = ⋃ r, highBy y r by
    ext w
    simp only [high, highBy, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩,
    hmon.directed_le.measure_iUnion,
    ENNReal.mul_iSup]
  exact iSup_le fun r => measure_highBy y B hB r p

/-- An excursion reaching the level `y` at or after a visit to perimeter at most `z`. -/
def lowThenHigh (z y : ℝ) : Set (ℕ → ℕ) :=
  {w | ∃ j k, j ≤ k ∧ (w j : ℝ) ≤ z ∧ y ≤ w k}

private def firstLow (z : ℝ) (j q : ℕ) : Set (ℕ → ℕ) :=
  {w | w j = q ∧ ∀ i < j, z < (w i : ℝ)}

private theorem measurableSet_firstLow (z : ℝ) (j q : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j] (firstLow z j q) := by
  have he : firstLow z j q = {w : ℕ → ℕ | w j = q} ∩
      ⋂ i : ℕ, ⋂ _ : i < j, {w : ℕ → ℕ | z < (w i : ℝ)} := by
    ext w
    simp [firstLow]
  rw [he]
  refine (measurableSet_historyCoordinate (j := j) le_rfl {q}).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_historyCoordinate hi.le {q : ℕ | z < (q : ℝ)}

/-- The probability of a high excursion is controlled by the maximal weight at the low states. -/
theorem measure_lowThenHigh_le (p : ℕ) (z y : ℝ) {B C : ℝ≥0∞}
    (hB : ∀ q : ℕ, y ≤ q → B ≤ ENNReal.ofReal (cycleWeight q))
    (hC : ∀ q : ℕ, (q : ℝ) ≤ z → ENNReal.ofReal (cycleWeight q) ≤ C) :
    B * trajectory p (lowThenHigh z y) ≤ C := by
  classical
  let Q := {q : ℕ // (q : ℝ) ≤ z}
  let S (i : ℕ × Q) := firstLow z i.1 i.2
  let E (i : ℕ × Q) := S i ∩ (fun w k => w (i.1 + k)) ⁻¹' high y
  have hcov : lowThenHigh z y ⊆ ⋃ i, E i := by
    intro w hw
    obtain ⟨j, k, hjk, hj, hk⟩ := hw
    have hex : ∃ i, (w i : ℝ) ≤ z := ⟨j, hj⟩
    let i := Nat.find hex
    have hi : (w i : ℝ) ≤ z := Nat.find_spec hex
    have hik : i ≤ k := (Nat.find_min' hex hj).trans hjk
    refine mem_iUnion.mpr ⟨(i, ⟨w i, hi⟩), ⟨rfl, ?_⟩, k - i, ?_⟩
    · exact fun l hl => lt_of_not_ge (Nat.find_min hex hl)
    · change y ≤ (w (i + (k - i)) : ℝ)
      rwa [Nat.add_sub_of_le hik]
  have hS (i : ℕ × Q) :
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) i.1] (S i) :=
    measurableSet_firstLow z i.1 i.2
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro ⟨i, q⟩ ⟨j, r⟩ h
    apply Set.disjoint_left.mpr
    intro w hi hj
    have hq : w i = q := hi.1
    have hr : w j = r := hj.1
    have hij : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · have hb := hj.2 i hij
        exact ((not_lt_of_ge q.property) (by rwa [hq] at hb)).elim
      · exact hij
      · have hb := hi.2 j hij
        exact ((not_lt_of_ge r.property) (by rwa [hr] at hb)).elim
    subst j
    apply h
    exact Prod.ext rfl (Subtype.ext (hq.symm.trans hr))
  have hhigh : MeasurableSet (high y) := by
    rw [show high y = ⋃ k : ℕ, {w : ℕ → ℕ | y ≤ (w k : ℝ)} by ext w; simp [high]]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      ((measurable_of_countable _).comp (measurable_pi_apply k))
  calc
    B * trajectory p (lowThenHigh z y) ≤ B * ∑' i, trajectory p (E i) :=
      mul_le_mul_right ((measure_mono hcov).trans (measure_iUnion_le _)) _
    _ ≤ ∑' i, trajectory p (S i) * C := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      have he := Lamperti.canonicalChain_shift_inter_of_measurable p i.1 i.2 (hS i)
        (fun _ hw => hw.1) hhigh (P := perimeterKernel)
      change trajectory p (E i) = trajectory p (S i) * trajectory i.2 (high y) at he
      rw [he, mul_left_comm]
      exact mul_le_mul_right ((measure_high y B hB i.2).trans (hC i.2 i.2.property)) _
    _ = trajectory p (⋃ i, S i) * C := by
      rw [ENNReal.tsum_mul_right, measure_iUnion hd
        (fun i => (Filtration.piLE (X := fun _ : ℕ => ℕ)).le i.1 _ (hS i))]
    _ ≤ C := by simpa using mul_le_mul_left (prob_le_one : trajectory p (⋃ i, S i) ≤ 1) C


/-- The excursion event is measurable in the coordinate sigma algebra. -/
theorem measurableSet_lowThenHigh (z y : ℝ) : MeasurableSet (lowThenHigh z y) := by
  rw [show lowThenHigh z y =
    ⋃ j : ℕ, ⋃ k : ℕ, ⋃ _ : j ≤ k, {w : ℕ → ℕ | (w j : ℝ) ≤ z ∧ y ≤ (w k : ℝ)} by
    ext w
    simp only [lowThenHigh, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨j, k, hjk, hj, hk⟩ => ⟨j, k, hjk, hj, hk⟩,
      fun ⟨j, k, hjk, hj, hk⟩ => ⟨j, k, hjk, hj, hk⟩⟩]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro _
  have hm (i : ℕ) : Measurable fun w : ℕ → ℕ => (w i : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply i)
  exact (measurableSet_le (hm j) measurable_const).inter (measurableSet_le measurable_const (hm k))

/-- The probability of a return to a high perimeter is bounded by the cube of the ratio
of the entrance and target perimeters. -/
theorem measure_lowThenHigh_cubic (p : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    trajectory p (lowThenHigh z y) ≤ ENNReal.ofReal (18 * (z / y) ^ 3) := by
  let c : ℝ := √6 / (18 * √Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : √6 / √Real.pi = 18 * c := by
    dsimp [c]
    ring
  have hB (q : ℕ) (hq : y ≤ q) :
      ENNReal.ofReal (c * y ^ 3) ≤ ENNReal.ofReal (cycleWeight q) := by
    apply ENNReal.ofReal_le_ofReal
    have hq1 : 1 ≤ q := by
      by_contra! h
      interval_cases q
      simp only [Nat.cast_zero] at hq
      linarith
    have hw := (K1Weights.cycleWeight_comparison partitionFunction hq1).1
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hq 3) hc.le).trans hw
  have hC (q : ℕ) (hq : (q : ℝ) ≤ z) :
      ENNReal.ofReal (cycleWeight q) ≤ ENNReal.ofReal (18 * c * z ^ 3) := by
    apply ENNReal.ofReal_le_ofReal
    cases q with
    | zero =>
      rw [show cycleWeight 0 = 0 by simp [cycleWeight, C]]
      positivity
    | succ q =>
      have hw := (K1Weights.cycleWeight_comparison partitionFunction
        (Nat.succ_pos q)).2
      rw [hc'] at hw
      exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 3)
        (by positivity))
  have hbound := measure_lowThenHigh_le p z y hB hC
  apply (ENNReal.mul_le_mul_iff_left
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < c * y ^ 3)))
    ENNReal.ofReal_ne_top).mp
  rw [mul_comm (trajectory p _), mul_comm (ENNReal.ofReal (18 * (z / y) ^ 3))]
  refine hbound.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c * y ^ 3)]
  congr 1
  field_simp [hy.ne']

/-- The same return bound applies to each realization of the largest-cycle chain. -/
theorem chain_measure_lowThenHigh_cubic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℕ → ℕ} {p : ℕ} (hL : IsLargestCycleChain μ p L)
    {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    μ (L ⁻¹' lowThenHigh z y) ≤ ENNReal.ofReal (18 * (z / y) ^ 3) := by
  rw [← Measure.map_apply (Measurable.of_eval hL.1) (measurableSet_lowThenHigh z y),
    map_eq_trajectory hL]
  exact measure_lowThenHigh_cubic p hz hy

end PlanarMapsGrowthFragmentations.Proposition12Node
