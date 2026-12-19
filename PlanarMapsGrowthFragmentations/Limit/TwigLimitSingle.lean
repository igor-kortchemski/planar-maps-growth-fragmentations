/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitMarginal
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPoissonTransfer
public import PlanarMapsGrowthFragmentations.Results.Proposition9

/-!
# Proposition 9 for one Poissonized twig
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open D61 K4Clocks

/-- The positive sampling rate, with the rate at zero chosen for a zero career. -/
noncomputable def twigRate (p : ℕ) : ℝ≥0 := (max 1 p : ℕ) ^ (3 / 2 : ℝ)

theorem twigRate_pos (p : ℕ) : 0 < twigRate p := by
  unfold twigRate
  positivity

theorem twigRate_eq {p : ℕ} (hp : 1 ≤ p) : (twigRate p : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) := by
  simp [twigRate, max_eq_right hp, NNReal.coe_rpow]

private theorem tendsto_twigRate : Tendsto twigRate atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  apply ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  exact (twigRate_eq hp).symm

/-- The canonical marked career law has the unmarked Markov marginals of Proposition 9. -/
theorem markedCareerLaw_isLargestCycleChain (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) :
    IsLargestCycleChain (markedCareerLaw A p) p (fun w k => (w k).1) := by
  let _ := (markedSeed_isDriving A hA).1
  let _ (m : ℕ) : IsProbabilityMeasure (markedCareerLaw A m) :=
    markedCareerLaw_isProbability A m
  let w (z : MarkedSeedSpace) := z [] p
  have hw : Measurable w := (measurable_pi_apply p).comp (measurable_pi_apply ([] : Ulam))
  have hmap : (markedSeedMeasure A).map w = markedCareerLaw A p := by
    change (markedSeedMeasure A).map ((fun f : ℕ → ℕ → ℕ × ℕ => f p) ∘ fun z => z []) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
      markedSeedMeasure, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  refine ⟨fun k => (measurable_pi_apply k).fst, fun n x hx => ?_⟩
  let S := {w : ℕ → ℕ × ℕ | ∀ k ≤ n, (w k).1 = x k}
  have hm : MeasurableSet S := by
    rw [show S = ⋂ k : ℕ, ⋂ _ : k ≤ n, {w : ℕ → ℕ × ℕ | (w k).1 = x k} by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply k).fst measurable_const
  change markedCareerLaw A p S = _
  rw [← hmap, Measure.map_apply hw hm]
  exact (markedDriver_isLargestCycleChain (markedSeed_isDriving A hA).2 [] p).2 n x hx

/-- The canonical one-twig law after exponential holding times. -/
noncomputable def poissonCareerLaw (A : PeelingAlgorithm) (p : ℕ) :
    Measure ((ℕ → ℕ × ℕ) × (ℕ → ℝ)) :=
  (markedCareerLaw A p).prod twigGapLaw

instance (A : PeelingAlgorithm) (p : ℕ) : IsProbabilityMeasure (poissonCareerLaw A p) := by
  let _ := markedCareerLaw_isProbability A p
  unfold poissonCareerLaw
  infer_instance

/-- The normalized perimeter at relative age `t` in the canonical Poissonized career. -/
noncomputable def poissonCareer (p : ℕ) (z : (ℕ → ℕ × ℕ) × (ℕ → ℝ))
    (t : ℝ≥0) : ℝ :=
  holdingPath (twigRate p) z.2 (fun k => ((z.1 k).1 : ℝ) / p) t

/-- The normalized perimeter career on the deterministic discrete-time grid. -/
noncomputable def floorCareer (p : ℕ) (z : ℕ → ℕ × ℕ) : ℝ≥0 → ℝ :=
  natFloorPath (twigRate p) (fun k => ((z k).1 : ℝ) / p)

/-- Proposition 9 applied to the canonical marked career. -/
theorem tendstoInLaw_floorCareer (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ ν) :
    TendstoInLaw atTop (markedCareerLaw A) floorCareer ν
      (fun ω t => cellXTilde (ξ ω) (2 * tTri * t)) := by
  let _ (p : ℕ) := markedCareerLaw_isProbability A p
  let w (p : ℕ) (z : ℕ → ℕ × ℕ) (k : ℕ) : ℝ := ((z k).1 : ℝ) / p
  have hm (p : ℕ) : Measurable (w p) := by
    apply Measurable.of_eval
    intro k
    exact (measurable_of_countable (fun x : ℕ × ℕ => (x.1 : ℝ) / p)).comp
      (measurable_pi_apply k)
  have hp := proposition9 (fun _ => ℕ → ℕ × ℕ) (markedCareerLaw A)
    (fun _ z k => (z k).1) (markedCareerLaw_isLargestCycleChain A hA) Ω ν ξ hξ
  refine ⟨fun n => ⟨fun t => ((measurable_pi_apply _).comp (hm n)).aemeasurable,
    aemeasurable_const⟩, hp.2.1, fun p => ae_of_all _ fun z =>
    isCadlag_natFloorPath _ (NNReal.coe_nonneg _) _, hp.2.2.2.1, ?_⟩
  intro Φ hΦ hBound hcont
  apply (hp.2.2.2.2 Φ hΦ hBound hcont).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p h₁
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (fun f : ℝ≥0 → ℝ => Φ (f, ()))
  funext t
  change ((z ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊).1 : ℝ) / p =
    ((z ⌊(twigRate p : ℝ) * (t : ℝ)⌋₊).1 : ℝ) / p
  rw [twigRate_eq h₁]

/-- Proposition 9 persists after independent rate-one exponential holding times. -/
theorem tendstoInLaw_poissonCareer (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ ν) :
    TendstoInLaw atTop (poissonCareerLaw A) poissonCareer ν
      (fun ω t => cellXTilde (ξ ω) (2 * tTri * t)) := by
  let _ (p : ℕ) := markedCareerLaw_isProbability A p
  let w (p : ℕ) (z : ℕ → ℕ × ℕ) (k : ℕ) : ℝ := ((z k).1 : ℝ) / p
  have hm (p : ℕ) : Measurable (w p) := by
    apply Measurable.of_eval
    intro k
    exact (measurable_of_countable (fun x : ℕ × ℕ => (x.1 : ℝ) / p)).comp
      (measurable_pi_apply k)
  exact tendstoInLawJoint_holdingPath twigRate_pos tendsto_twigRate hm
    (tendstoInLaw_floorCareer A hA hξ)

/-- With one common gap sequence, pathwise convergence of the deterministic careers
persists after Poissonization. -/
theorem poissonCareer_j1_of_floorCareer {w : ℕ → ℕ → ℕ × ℕ} {e : ℕ → ℝ}
    (he : ∀ i, 0 < e i) (havg : Tendsto (fun n : ℕ => twigArrival e n / n) atTop (𝓝 1))
    {g : ℝ≥0 → ℝ} (h : J1Tendsto (fun n => floorCareer n (w n)) g) :
    J1Tendsto (fun n => poissonCareer n (w n, e)) g :=
  holdingPath_j1_of_floorPath twigRate_pos tendsto_twigRate he havg h

end Lemma17Node
end PlanarMapsGrowthFragmentations
