/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitKernel
public import PlanarMapsGrowthFragmentations.Limit.XiMeasure
public import PlanarMapsGrowthFragmentations.Results.Lemma10

/-!
# The asymptotic characteristics of the perimeter chain
-/

@[expose] public section

open Filter MeasureTheory Set Topology Asymptotics
open scoped ENNReal NNReal
open SelfSimilarMarkovChains

namespace PlanarMapsGrowthFragmentations.D61

/-- The regularly varying time scale of the locally largest cycle chain. -/
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 2 : ℝ)

/-- The Lévy measure for the accelerated perimeter limit. -/
noncomputable def jumpMeasure : Measure ℝ := (2 * tTri : ℝ≥0) • levyMeasure

/-- The compensated drift of the accelerated perimeter limit. -/
noncomputable def drift : ℝ := -(tTri : ℝ) * (32 * (3 * Real.pi - 7) / 9)

/-- The power scale has index (3/2). -/
theorem isScale : IsScale (3 / 2) scale := by
  refine ⟨by norm_num, fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _, ?_⟩
  intro x hx
  have h := (tendsto_nat_floor_mul_div_atTop hx.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr := h.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne')
  apply hr.congr
  intro n
  exact Real.div_rpow (by positivity) (by positivity) _

/-- Rows above two have exactly the logarithmic step distribution used in Lemma 10. -/
theorem jumpLaw_eq {n : ℕ+} (hn : 3 ≤ (n : ℕ)) :
    jumpLaw positiveKernel n = logStepLaw n := by
  classical
  ext s hs
  have hme : Measurable (fun k : ℕ+ => Real.log k - Real.log n) :=
    measurable_of_countable _
  rw [jumpLaw, Measure.map_apply hme hs, PMF.toMeasure_apply _ (hme hs)]
  let w (q : ℕ) := s.indicator (fun x => ENNReal.ofReal (kernel n q))
    (Real.log ((q : ℝ) / (n : ℝ)))
  have he : (fun k : ℕ+ => ((fun k : ℕ+ => Real.log k - Real.log n) ⁻¹' s).indicator
      (positiveKernel n) k) = fun k : ℕ+ => w k := by
    funext k
    have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    simp only [w, indicator, mem_preimage, positiveKernel_apply_of_ge hn]
    change (if Real.log (k : ℝ) - Real.log (n : ℝ) ∈ s then _ else _) = _
    rw [← Real.log_div hk.ne' hn0.ne']
  rw [he]
  change (∑' q : ↥({q : ℕ | 0 < q}), w q) = _
  rw [_root_.tsum_subtype {q : ℕ | 0 < q} w]
  have hw (q : ℕ) (hq : q ∉ Finset.Icc 1 ((n : ℕ) + 1)) :
      ({q : ℕ | 0 < q}).indicator w q = 0 := by
    have hz : kernel n q = 0 := by
      apply kernel_eq_zero_of_outside hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hq
      omega
    simp [w, hz]
  rw [tsum_eq_sum hw]
  unfold logStepLaw
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  rw [indicator_of_mem (show q ∈ {q : ℕ | 0 < q} from hq0)]
  by_cases h : Real.log ((q : ℝ) / (n : ℝ)) ∈ s <;> simp [w, h]

private theorem jumpLaw_ae_mem (n : ℕ+) :
    ∀ᵐ x ∂jumpLaw positiveKernel n, x ∈ Ico (-1 : ℝ) 1 := by
  have hme : Measurable (fun k : ℕ+ => Real.log k - Real.log n) :=
    measurable_of_countable _
  have hs : MeasurableSet {x : ℝ | x ∈ Ico (-1 : ℝ) 1} := measurableSet_Ico
  rw [jumpLaw, ae_map_iff hme.aemeasurable hs, ae_iff]
  change (positiveKernel n).toMeasure
    ((fun k : ℕ+ => Real.log k - Real.log n) ⁻¹' (Ico (-1 : ℝ) 1)ᶜ) = 0
  rw [PMF.toMeasure_apply _ (hme measurableSet_Ico.compl)]
  refine ENNReal.tsum_eq_zero.mpr ?_
  intro k
  by_cases hn : 3 ≤ (n : ℕ)
  · by_cases hq : (k : ℕ) ≤ (n : ℕ) + 1 ∧ (n : ℕ) ≤ 2 * (k : ℕ)
    · apply indicator_of_notMem
      change ¬ (Real.log k - Real.log n ∉ Ico (-1 : ℝ) 1)
      have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
      have hlo : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hq.2
      have hhi : (k : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (show (k : ℕ) ≤ 2 * (n : ℕ) by omega)
      have hc : Real.log 2 < 1 := by
        linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1)]
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
        ((le_div_iff₀ hn0).mpr (show (1 / 2 : ℝ) * n ≤ k by linarith [hlo]))
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        Real.log_div hk.ne' hn0.ne'] at hl
      have hh := Real.log_le_log (div_pos hk hn0) ((div_le_iff₀ hn0).mpr hhi)
      rw [Real.log_div hk.ne' hn0.ne'] at hh
      exact not_not_intro ⟨by linarith, hh.trans_lt hc⟩
    · have hz := kernel_eq_zero_of_outside hn (q := (k : ℕ)) (by omega)
      simp [indicator, positiveKernel_apply_of_ge hn, hz]
  · have hn' : (n : ℕ) < 3 := by omega
    by_cases h : k = n
    · subst k
      simp [indicator, mem_preimage, mem_Ico]
    · simp [indicator, positiveKernel_apply_of_lt hn', h]

private theorem jumpMeasure_ae_mem :
    ∀ᵐ x ∂jumpMeasure, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure
    (Xi.ae_mem_levyMeasure.mono fun _ hx => ⟨hx.1.le, hx.2.le.trans zero_le_one⟩) _

/-- The scaled logarithmic step measures converge vaguely off zero. -/
theorem a1 : A1 positiveKernel scale jumpMeasure := by
  intro f hf hzero
  have hcont : Continuous fun x : ℝ => f (x : EReal) := hf.comp continuous_coe_real_ereal
  have hz : ∀ᶠ x : ℝ in 𝓝 0, f (x : EReal) = 0 :=
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).eventually (by simpa using hzero)
  have ho : (fun x : ℝ => f (x : EReal)) =O[𝓝 0] (fun x => x ^ 2) :=
    (IsBigO.of_bound 0 (hz.mono fun x hx => by simp [hx]))
  have h := (Lemma10Proof.tendsto_log_test partitionFunction hcont ho).comp
    tendsto_PNat_val_atTop_atTop
  rw [jumpMeasure, integral_smul_nnreal_measure]
  apply h.congr'
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (3 : ℕ))]
    with n hn
  rw [jumpLaw_eq hn]
  rfl

/-- The truncated drift and variance converge, with no Gaussian component. -/
theorem a2 : A2 positiveKernel scale jumpMeasure drift 0 := by
  have hlarge := tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (3 : ℕ))
  constructor
  · have h := (show Lemma10 from lemma10).2.comp tendsto_PNat_val_atTop_atTop
    apply h.congr'
    filter_upwards [hlarge] with n hn
    rw [jumpLaw_eq hn]
    rfl
  · have h := (Lemma10Proof.tendsto_log_test (F := fun x => x ^ 2) partitionFunction
      (by fun_prop) (isBigO_refl _ _)).comp tendsto_PNat_val_atTop_atTop
    rw [Measure.restrict_eq_self_of_ae_mem jumpMeasure_ae_mem, jumpMeasure,
      integral_smul_nnreal_measure]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    apply h.congr'
    filter_upwards [hlarge] with n hn
    rw [jumpLaw_eq hn, K1Weights.integral_logStepLaw_restrict partitionFunction hn]
    rfl

/-- No row has an upward logarithmic jump reaching one. -/
theorem a3 : A3 positiveKernel scale := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hz (n : ℕ+) : (jumpLaw positiveKernel n).restrict (Ici 1) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    change (jumpLaw positiveKernel n) {x | 1 ≤ x} = 0
    simpa only [not_not] using ae_iff.mp ((jumpLaw_ae_mem n).mono fun _ hx => not_le.mpr hx.2)
  simp [UpwardTailBound, hz]

end PlanarMapsGrowthFragmentations.D61
