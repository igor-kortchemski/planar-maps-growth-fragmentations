/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitKernel
public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import SelfSimilarMarkovChains.Bridges.ChainLaw

/-!
# The original perimeter chain on its canonical path space
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Preorder
open scoped ENNReal NNReal
open SelfSimilarMarkovChains
open BGW.Probability.TimeChange

namespace PlanarMapsGrowthFragmentations.D61

/-- The probability row on all natural perimeters, including zero. -/
noncomputable def perimeterRow (m : ℕ) : PMF ℕ :=
  ⟨fun q => ENNReal.ofReal (kernel m q), by
    have h := K1Weights.hasSum_kernel partitionFunction m
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (K1Weights.kernel_nonneg partitionFunction m)
      h.summable, h.tsum_eq, ENNReal.ofReal_one]⟩

/-- The probability transition kernel of the original perimeter chain. -/
noncomputable def perimeterKernel : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun m => (perimeterRow m).toMeasure

instance perimeterKernel_isMarkov : IsMarkovKernel perimeterKernel where
  isProbabilityMeasure m := by
    change IsProbabilityMeasure (perimeterRow m).toMeasure
    infer_instance

theorem perimeterKernel_singleton (m q : ℕ) :
    perimeterKernel m {q} = ENNReal.ofReal (kernel m q) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- The path measure associated with the original perimeter chain. -/
noncomputable def trajectory (p : ℕ) : Measure (ℕ → ℕ) :=
  canonicalChainMeasure perimeterKernel p

instance trajectory_isProbability (p : ℕ) : IsProbabilityMeasure (trajectory p) := by
  unfold trajectory
  infer_instance

/-- The event that the chain follows a prescribed prefix. -/
def prefixEvent {Ω : Type*} (L : Ω → ℕ → ℕ) (k : ℕ) (x : ℕ → ℕ) : Set Ω :=
  {ω | ∀ i ≤ k, L ω i = x i}

theorem prefix_eq_preimage {Ω : Type*} (L : Ω → ℕ → ℕ) (k : ℕ) (x : ℕ → ℕ) :
    prefixEvent L k x = (fun ω => frestrictLe k (L ω)) ⁻¹' {frestrictLe k x} := by
  ext ω
  simp only [prefixEvent, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
    frestrictLe_apply]
  exact ⟨fun h i => h i (Finset.mem_Iic.mp i.property),
    fun h i hi => h ⟨i, Finset.mem_Iic.mpr hi⟩⟩

private theorem prefix_succ {Ω : Type*} (L : Ω → ℕ → ℕ) (k : ℕ) (x : ℕ → ℕ) :
    prefixEvent L (k + 1) x = prefixEvent L k x ∩ {ω | L ω (k + 1) = x (k + 1)} := by
  ext ω
  simp only [prefixEvent, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩,
    fun ⟨h, h'⟩ i hi => if hik : i ≤ k then h i hik else by
      rwa [show i = k + 1 by omega]⟩

theorem ae_start {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℕ → ℕ} {p : ℕ} (h : IsLargestCycleChain μ p L) :
    ∀ᵐ ω ∂μ, L ω 0 = p := by
  have he := h.2 0 (fun _ => p) rfl
  simp only [Nat.le_zero, forall_eq, Finset.range_zero, Finset.prod_empty,
    ENNReal.ofReal_one] at he
  exact (ae_iff_prob_eq_one ((h.1 0).eq measurable_const)).mpr he

/-- The state at a previous time is measurable for the trajectory filtration. -/
theorem measurableSet_historyCoordinate {j k : ℕ} (hj : j ≤ k) (s : Set ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      ((fun w : ℕ → ℕ => w j) ⁻¹' s) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨(fun u : Finset.Iic k → ℕ => u ⟨j, Finset.mem_Iic.mpr hj⟩) ⁻¹' s,
    MeasurableSet.of_discrete, rfl⟩

/-- The trajectory law obeys the one-step recursion on every cylinder. -/
theorem trajectory_step (p k : ℕ) (x : ℕ → ℕ) :
    trajectory p (prefixEvent id (k + 1) x) =
      trajectory p (prefixEvent id k x) * ENNReal.ofReal (kernel (x k) (x (k + 1))) := by
  have hm : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] (prefixEvent id k x) := by
    rw [prefix_eq_preimage, Filtration.piLE_eq_comap_frestrictLe]
    exact ⟨_, measurableSet_singleton _, rfl⟩
  let B : Set (ℕ → ℕ) := (fun w : ℕ → ℕ => w 1) ⁻¹' {x (k + 1)}
  have hB : MeasurableSet B := measurable_pi_apply 1 (measurableSet_singleton _)
  have he := Lamperti.canonicalChain_shift_inter_of_measurable p k (x k) hm
    (fun w hw => hw k le_rfl) hB (P := perimeterKernel)
  have hnext : trajectory (x k) B = ENNReal.ofReal (kernel (x k) (x (k + 1))) := by
    rw [trajectory, ← perimeterKernel_singleton, ← map_one_canonicalChainMeasure,
      Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _)]
  rw [prefix_succ, ← hnext]
  exact he

private theorem chain_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℕ → ℕ} {p : ℕ} (h : IsLargestCycleChain μ p L)
    (k : ℕ) (x : ℕ → ℕ) :
    μ (prefixEvent L (k + 1) x) =
      μ (prefixEvent L k x) * ENNReal.ofReal (kernel (x k) (x (k + 1))) := by
  by_cases hx : x 0 = p
  · rw [show μ (prefixEvent L (k + 1) x) = _ from h.2 (k + 1) x hx,
      show μ (prefixEvent L k x) = _ from h.2 k x hx,
      Finset.prod_range_succ, ENNReal.ofReal_mul
        (Finset.prod_nonneg fun i _ => K1Weights.kernel_nonneg partitionFunction _ _)]
  · have hz (j : ℕ) : μ (prefixEvent L j x) = 0 := by
      apply measure_mono_null (t := {ω | L ω 0 ≠ p})
      · exact fun ω hw ha => hx ((hw 0 (Nat.zero_le _)).symm.trans ha)
      · exact ae_iff.mp (ae_start h)
    rw [hz, hz, zero_mul]

/-- Every realization of the original chain has its canonical trajectory law. -/
theorem map_eq_trajectory {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℕ → ℕ} {p : ℕ} (h : IsLargestCycleChain μ p L) :
    μ.map L = trajectory p := by
  have hL : Measurable L := Measurable.of_eval h.1
  rw [trajectory, ChainBasic.canonicalChainMeasure_eq_trajMeasure]
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ L hL p (ae_start h)
  intro k
  apply Measure.ext_of_singleton
  rintro ⟨u, j⟩
  let x (i : ℕ) := if hi : i ≤ k then u ⟨i, Finset.mem_Iic.mpr hi⟩ else j
  have hx : frestrictLe k x = u := by
    funext i
    simp [x, frestrictLe_apply, Finset.mem_Iic.mp i.property]
  have hnext : x (k + 1) = j := by simp [x]
  have hp : (fun ω => (frestrictLe k (L ω), L ω (k + 1))) ⁻¹' {(u, j)} =
      prefixEvent L (k + 1) x := by
    rw [prefix_succ, prefix_eq_preimage, hx, hnext]
    ext ω
    simp
  have hprefix : Measurable (fun ω => frestrictLe k (L ω)) :=
    (measurable_frestrictLe k).comp hL
  have hpair := hprefix.prodMk (h.1 (k + 1))
  rw [Measure.map_apply hpair (measurableSet_singleton _), hp, chain_step h,
    prefix_eq_preimage, hx, hnext,
    show {(u, j)} = {u} ×ˢ {j} by ext; simp,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Measure.map_apply hprefix
      (measurableSet_singleton _)]
  rw [ChainBasic.lastKernel, Kernel.comap_apply, perimeterKernel_singleton]
  simp [x, mul_comm]

end PlanarMapsGrowthFragmentations.D61
