/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalMaximum
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalProgress

/-!
# Compensation of oriented split counts along a chronological twig
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Proposition3Finite Lemma13Geometry Lemma17Node MartingaleNode
open LocallyLargestChainNode

/-- The selected split of Lemma 13 that removes one low vertex. -/
noncomputable def selectedOneLow (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) : ℝ :=
  if selectedEvent A T n = .split ((selectedCycle A T n).length - 2) then 1 else 0

/-- The predicted probability of the one-low split. -/
noncomputable def selectedOneLowProbability (A : PeelingAlgorithm) (n : ℕ)
    (T : Triangulation) : ℝ :=
  let m := (selectedCycle A T n).length
  bSplit m (m - 2)

private theorem measurable_selectedOneLow (A : PeelingAlgorithm) (n : ℕ) :
    Measurable[A.filtration (n + 1)] (selectedOneLow A n) := by
  apply StronglyMeasurable.measurable
  apply stronglyMeasurable_history measurableSet_history A (n + 1)
  rintro T U ⟨f, hf⟩
  have hprev := explore_isIso_of_le reachableRegions A (Nat.le_succ n) hf
  unfold selectedOneLow
  rw [selectedEvent_eq_observation, selectedEvent_eq_observation,
    peelObservation_iso A hf, selectedCycle_iso A hprev, List.length_map]

private theorem measurable_selectedOneLowProbability (A : PeelingAlgorithm)
    (hA : A.IsLayers) (n : ℕ) :
    Measurable[A.filtration n] (selectedOneLowProbability A n) := by
  let _ := A.filtration n
  exact (measurable_of_countable (fun m : ℕ => bSplit m (m - 2))).comp
    (measurable_selectedCount A hA n).fst

private theorem selectedOneLow_range (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    selectedOneLow A n T ∈ Icc (0 : ℝ) 1 := by
  unfold selectedOneLow
  split <;> simp

private theorem selectedOneLowProbability_range {A : PeelingAlgorithm} {n : ℕ}
    {T : Triangulation} (hm : 3 ≤ (selectedCycle A T n).length) :
    selectedOneLowProbability A n T ∈ Icc (0 : ℝ) 1 := by
  let m := (selectedCycle A T n).length
  have hj : m - 2 < m := by omega
  have hpos : 1 ≤ m := by omega
  have hsum := K1Weights.peeling_probabilities partitionFunction hpos
  have hnn := K1Weights.bSplit_nonneg partitionFunction hpos hj
  change 0 ≤ bSplit m (m - 2) ∧ bSplit m (m - 2) ≤ 1
  refine ⟨hnn, ?_⟩
  have hle : bSplit m (m - 2) ≤ ∑ j ∈ Finset.range m, bSplit m j :=
    Finset.single_le_sum (fun j hj => K1Weights.bSplit_nonneg partitionFunction hpos
      (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hj)
  have he : m ≠ 2 := by omega
  have hg := K1Weights.bNew_nonneg partitionFunction hpos
  simp only [he, ite_false, add_zero] at hsum
  linarith

/-- The conditional first moment of the one-low indicator on a predictable test set. -/
theorem setIntegral_selectedOneLow (A : PeelingAlgorithm) (hA : A.IsLayers) (p n : ℕ)
    {B : Set Triangulation} (hB : MeasurableSet[A.filtration n] B)
    (hlarge : ∀ T ∈ B, 3 ≤ (selectedCycle A T n).length) :
    (∫ T in B, selectedOneLow A n T ∂boltzmann p) =
      ∫ T in B, selectedOneLowProbability A n T ∂boltzmann p := by
  let F : ℕ → ℕ → Event → ℝ → ℝ≥0∞ := fun m _ e _ => if e = .split (m - 2) then 1 else 0
  have hF (m j : ℕ) (hm : 3 ≤ m) :
      selectedStepMean m j F = ENNReal.ofReal (bSplit m (m - 2)) := by
    let e : {E // Admissible m E} := ⟨.split (m - 2), by change m - 2 < m; omega⟩
    unfold selectedStepMean
    rw [tsum_eq_single e]
    · simp [e, F, eventWeight]
    · intro a ha
      have ha' : a.val ≠ .split (m - 2) := fun h => ha (Subtype.ext h)
      simp [F, ha']
  have he := setLIntegral_selectedStep A hA p n F hB hlarge
  have hB' := A.filtration.le _ _ hB
  have hae := ae_restrict_mem (μ := boltzmann p) hB'
  have he' : (∫⁻ T in B, ENNReal.ofReal (selectedOneLow A n T) ∂boltzmann p) =
      ∫⁻ T in B, ENNReal.ofReal (selectedOneLowProbability A n T) ∂boltzmann p := by
    have eq (T : Triangulation) : ENNReal.ofReal (selectedOneLow A n T) =
        F (selectedCycle A T n).length (highCount (selectedCycle A T n))
          (selectedEvent A T n) (selectedIncrement A T n) := by
      unfold selectedOneLow F
      split <;> simp
    simp_rw [eq]
    exact he.trans (lintegral_congr_ae (hae.mono fun T hT => hF _ _ (hlarge T hT)))
  have hx := (measurable_selectedOneLow A n).mono (A.filtration.le _) le_rfl
  have hy := (measurable_selectedOneLowProbability A hA n).mono (A.filtration.le _) le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun T => (selectedOneLow_range A n T).1)
      hx.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (hae.mono fun T hT => (selectedOneLowProbability_range (hlarge T hT)).1)
      hy.aestronglyMeasurable, he']

/-- The chronological cutoff restricted to boundary peels. -/
def chronologicalBoundaryPeel (A : PeelingAlgorithm) (cutoff b : ℝ) (u : Ulam)
    (N K n : ℕ) : Set Triangulation :=
  chronologicalCutoffPeel A cutoff b u N n ∩ {T |
    highCount (selectedCycle A T n) < K ∨
      (selectedCycle A T n).length - highCount (selectedCycle A T n) < K}

theorem measurableSet_chronologicalBoundaryPeel (A : PeelingAlgorithm) (hA : A.IsLayers)
    (cutoff b : ℝ) (u : Ulam) (N K n : ℕ) :
    MeasurableSet[A.filtration n] (chronologicalBoundaryPeel A cutoff b u N K n) := by
  let _ := A.filtration n
  let P (m j : ℕ) := j < K ∨ m - j < K
  exact (measurableSet_chronologicalCutoffPeel A hA cutoff b u N n).inter
    ((measurable_selectedCount A hA n) (MeasurableSet.of_discrete
      (s := {z : ℕ × ℕ | P z.1 z.2})))

/-- Predicted minus observed one-low splits on a predictable mask. -/
noncomputable def oneLowError (A : PeelingAlgorithm) (S : ℕ → Set Triangulation)
    (n : ℕ) : Triangulation → ℝ :=
  (S n).indicator fun T => selectedOneLowProbability A n T - selectedOneLow A n T

noncomputable def oneLowErrorSum (A : PeelingAlgorithm) (S : ℕ → Set Triangulation)
    (J : ℕ) (T : Triangulation) : ℝ :=
  ∑ n ∈ Finset.range J, oneLowError A S n T

theorem abs_oneLowError_le (A : PeelingAlgorithm) (S : ℕ → Set Triangulation)
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length) (n : ℕ) (T : Triangulation) :
    |oneLowError A S n T| ≤ (S n).indicator (fun _ => 1) T := by
  by_cases hT : T ∈ S n
  · rw [oneLowError, indicator_of_mem hT, indicator_of_mem hT]
    have hx := selectedOneLow_range A n T
    have hy := selectedOneLowProbability_range (hlarge n T hT)
    exact abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  · rw [oneLowError, indicator_of_notMem hT, indicator_of_notMem hT, abs_zero]

/-- The compensated one-low split count is a martingale for the full exploration. -/
theorem martingale_oneLowErrorSum (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) (hp : 1 ≤ p)
    (S : ℕ → Set Triangulation) (hS : ∀ n, MeasurableSet[A.filtration n] (S n))
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length) :
    Martingale (oneLowErrorSum A S) A.filtration (boltzmann p) := by
  let := boltzmannProbability p hp
  let μ := boltzmann p
  have hm (n : ℕ) : Measurable[A.filtration (n + 1)] (oneLowError A S n) :=
    (((measurable_selectedOneLowProbability A hA n).mono (A.filtration.mono (Nat.le_succ n))
      le_rfl).sub (measurable_selectedOneLow A n)).indicator
      (A.filtration.mono (Nat.le_succ n) _ (hS n))
  have hi (n : ℕ) : Integrable (oneLowError A S n) μ :=
    Integrable.of_bound ((hm n).mono (A.filtration.le (n + 1)) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun T => by
        rw [Real.norm_eq_abs]
        exact (abs_oneLowError_le A S hlarge n T).trans (indicator_le_self' (by simp) _))
  have hI (n : ℕ) : Integrable (oneLowErrorSum A S n) μ :=
    integrable_finsetSum _ fun i _ => hi i
  have hA' : StronglyAdapted A.filtration (oneLowErrorSum A S) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i hi
    exact (hm i).mono (A.filtration.mono (Finset.mem_range.mp hi)) le_rfl
  apply martingale_of_setIntegral_eq_succ hA' hI
  intro n B hB
  have e : oneLowErrorSum A S (n + 1) = fun T =>
      oneLowErrorSum A S n T + oneLowError A S n T := funext fun _ => Finset.sum_range_succ _ _
  rw [e, integral_add (hI n).integrableOn (hi n).integrableOn]
  let C := B ∩ S n
  have hC : MeasurableSet[A.filtration n] C := hB.inter (hS n)
  have hae := ae_restrict_mem (μ := μ) (A.filtration.le _ _ hC)
  have hx : IntegrableOn (selectedOneLow A n) C μ := by
    refine Integrable.of_bound ((measurable_selectedOneLow A n).mono (A.filtration.le _)
      le_rfl).aestronglyMeasurable 1 ?_
    exact ae_of_all _ (fun T => by
      have h := selectedOneLow_range A n T
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have hy : IntegrableOn (selectedOneLowProbability A n) C μ := by
    refine Integrable.of_bound ((measurable_selectedOneLowProbability A hA n).mono
      (A.filtration.le _) le_rfl).aestronglyMeasurable 1 ?_
    exact hae.mono fun T hT => by
      have h := selectedOneLowProbability_range (hlarge n T hT.2)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  rw [oneLowError, setIntegral_indicator (A.filtration.le _ _ (hS n)), integral_sub hy hx,
    setIntegral_selectedOneLow A hA p n hC (fun T hT => hlarge n T hT.2), sub_self, add_zero]

/-- The expected squared error is bounded by the maximum number of retained peels. -/
theorem integral_sq_oneLowErrorSum_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p) (S : ℕ → Set Triangulation)
    (hS : ∀ n, MeasurableSet[A.filtration n] (S n))
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length) (N J : ℕ)
    (hcard : ∀ T, ((Finset.range J).filter (fun n => T ∈ S n)).card ≤ N) :
    (∫ T, oneLowErrorSum A S J T ^ 2 ∂boltzmann p) ≤ N := by
  let μ := boltzmann p
  let := boltzmannProbability p hp
  have hM := martingale_oneLowErrorSum A hA p hp S hS hlarge
  have hbound (n : ℕ) (T : Triangulation) : |oneLowErrorSum A S n T| ≤ (n : ℝ) := by
    unfold oneLowErrorSum
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hle (i : ℕ) : |oneLowError A S i T| ≤ 1 :=
      (abs_oneLowError_le A S hlarge i T).trans (indicator_le_self' (by simp) _)
    simpa using Finset.sum_le_sum (s := Finset.range n) fun i _ => hle i
  have h0 : oneLowErrorSum A S 0 = 0 := by funext T; simp [oneLowErrorSum]
  rw [integral_sq_martingale_eq_sum hM h0 (fun n => ⟨n, hbound n⟩)]
  let F (i : ℕ) := (S i).indicator (1 : Triangulation → ℝ)
  have hF (i : ℕ) : Integrable (F i) μ :=
    (integrable_const 1).indicator (A.filtration.le _ _ (hS i))
  have hZ (i : ℕ) : Integrable (fun T => oneLowError A S i T ^ 2) μ := by
    have hm : Measurable (oneLowError A S i) := by
      have hm' := ((hM.stronglyMeasurable (i + 1)).measurable.mono (A.filtration.le _)
        le_rfl).sub ((hM.stronglyMeasurable i).measurable.mono (A.filtration.le _) le_rfl)
      have heq : oneLowErrorSum A S (i + 1) - oneLowErrorSum A S i = oneLowError A S i := by
        funext T
        simp [oneLowErrorSum, Finset.sum_range_succ]
      exact heq ▸ hm'
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_oneLowError_le A S hlarge i T).trans
      (indicator_le_self' (by simp) _)) _
  calc
    _ ≤ ∑ i ∈ Finset.range J, ∫ T, F i T ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [oneLowErrorSum, Finset.sum_range_succ, add_sub_cancel_left]
      apply integral_mono (hZ i) (hF i)
      intro T
      have h := abs_oneLowError_le A S hlarge i T
      by_cases hT : T ∈ S i
      · change |oneLowError A S i T| ≤ F i T at h
        rw [show F i T = 1 by simp [F, hT]]
        rw [show F i T = 1 by simp [F, hT]] at h
        change oneLowError A S i T ^ 2 ≤ 1
        rw [← sq_abs, ← one_pow 2]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      · simp [oneLowError, F, hT]
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun i _ => hF i)]
      calc
        _ ≤ ∫ _ : Triangulation, (N : ℝ) ∂μ := by
          apply integral_mono (integrable_finsetSum _ (fun i _ => hF i)) (integrable_const _)
          intro T
          simpa only [F, indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_one, Nat.cast_le] using (Nat.cast_le.mpr (hcard T) : _ ≤ (N : ℝ))
        _ = _ := by simp [μ]

/-- At the peeling scale the error in the compensated boundary success count is
uniformly negligible, even across the entire exploration. -/
theorem tendsto_measure_chronologicalOneLowError (A : PeelingAlgorithm) (hA : A.IsLayers)
    (u : Ulam) {ε : ℝ} (hε : 0 < ε) (cutoff : ℕ → ℝ) (N : ℕ → ℕ)
    (hN : ∃ L : ℝ, ∀ᶠ p in atTop, (N p : ℝ) ≤ L * (p : ℝ) ^ (3 / 2 : ℝ))
    (K : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℕ => boltzmann p {T | ∃ J, r * (p : ℝ) ^ (3 / 2 : ℝ) ≤
      |oneLowErrorSum A (chronologicalBoundaryPeel A (cutoff p) (ε * p) u (N p) K) J T|})
      atTop (𝓝 0) := by
  obtain ⟨L, hLN⟩ := hN
  let D := (1 + L) / r
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt := Real.tendsto_sqrt_atTop.comp hcast
  have hlim : Tendsto (fun p : ℕ => ENNReal.ofReal (D / √(p : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop hsqrt :
        Tendsto (fun p : ℕ => D / √(p : ℝ)) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hLN, (hcast.const_mul_atTop hε).eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (1 : ℕ)] with p hpN hb hp
  let μ := boltzmann p
  let := boltzmannProbability p hp
  let S := chronologicalBoundaryPeel A (cutoff p) (ε * p) u (N p) K
  let M := oneLowErrorSum A S
  let a := (p : ℝ) ^ (3 / 2 : ℝ)
  let t := r * a
  let B (J : ℕ) := {T | ∃ n ≤ J, t ≤ |M n T|}
  have htpos : 0 < t := by dsimp [t, a]; positivity
  have hS (n : ℕ) : MeasurableSet[A.filtration n] (S n) :=
    measurableSet_chronologicalBoundaryPeel A hA _ _ u _ K n
  have hlarge (n : ℕ) (T : Triangulation) (hT : T ∈ S n) :
      3 ≤ (selectedCycle A T n).length := by
    obtain ⟨i, hi, htime, hcur, hpast⟩ := hT.1
    exact_mod_cast hb.trans_lt hcur
  have hM : Martingale M A.filtration μ := martingale_oneLowErrorSum A hA p hp S hS hlarge
  have hmono : Monotone B := fun i j hij _ ⟨n, hn, hh⟩ => ⟨n, hn.trans hij, hh⟩
  have he : {T | ∃ n, t ≤ |M n T|} = ⋃ J, B J := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  change μ {T | ∃ n, t ≤ |M n T|} ≤ _
  rw [he, hmono.measure_iUnion]
  apply iSup_le
  intro J
  have hcard (T : Triangulation) : ((Finset.range J).filter (fun n => T ∈ S n)).card ≤ N p := by
    have hh : (Finset.range J).filter (fun n => T ∈ S n) ⊆
        (Finset.range J).filter
          (fun n => T ∈ chronologicalCutoffPeel A (cutoff p) (ε * p) u (N p) n) :=
      fun n hn => by
        obtain ⟨hn₁, hn₂⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hn₁, hn₂.1⟩
    exact (Finset.card_le_card hh).trans
      (card_chronologicalCutoffPeel_le A (cutoff p) (ε * p) u (N p) J T)
  have hsq := integral_sq_oneLowErrorSum_le A hA p hp S hS hlarge (N p) J hcard
  change (∫ T, M J T ^ 2 ∂μ) ≤ N p at hsq
  have hbar (T : Triangulation) : |M J T| ≤ (J : ℝ) := by
    unfold M oneLowErrorSum
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hu (i : ℕ) : |oneLowError A S i T| ≤ 1 :=
      (abs_oneLowError_le A S hlarge i T).trans (indicator_le_self' (by simp) _)
    simpa using Finset.sum_le_sum (s := Finset.range J) fun i _ => hu i
  have hi : Integrable (fun T => M J T ^ 2) μ := by
    have hg := (hM.stronglyMeasurable J).measurable.mono (A.filtration.le _) le_rfl
    refine Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable ((J : ℝ) ^ 2)
      (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbar T) _
  let q := √(p : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hmean : (∫ T, |M J T| ∂μ) ≤ q + (N p : ℝ) / q := by
    calc
      _ ≤ ∫ T, q + M J T ^ 2 / q ∂μ := by
        apply integral_mono (hM.integrable J).abs ((integrable_const _).add (hi.div_const _))
        intro T
        change |M J T| ≤ q + M J T ^ 2 / q
        apply (le_of_mul_le_mul_right ?_ hq)
        rw [add_mul, div_mul_cancel₀ _ hq.ne', ← sq_abs]
        nlinarith [sq_nonneg (|M J T| - q)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hi.div_const _), integral_const,
          probReal_univ, one_smul, integral_div]
        exact add_le_add_right (div_le_div_of_nonneg_right hsq hq.le) q
  refine (measure_martingale_max_le hM J htpos).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ htpos).mpr
  apply hmean.trans
  have ha : a = (p : ℝ) * q := by
    dsimp [a, q]
    rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity : (p : ℝ) ≠ 0)]
    norm_num
  have hq2 : q ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpa : (p : ℝ) ≤ a := by
    rw [ha]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hpR)
  change q + (N p : ℝ) / q ≤ (D / q) * (r * a)
  apply (le_of_mul_le_mul_right ?_ hq)
  have he : D * r = 1 + L := by dsimp [D]; field_simp
  have hright : (D / q) * (r * a) * q = (1 + L) * a := by
    calc
      _ = (D * r) * a := by field_simp
      _ = _ := by rw [he]
  rw [hright, add_mul, div_mul_cancel₀ _ hq.ne', ← pow_two, hq2]
  change (N p : ℝ) ≤ L * a at hpN
  linarith

end PlanarMapsGrowthFragmentations.Corollary18Node
