/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.ExistsMarkedDrivingChain
public import PlanarMapsGrowthFragmentations.Weights.Kernels
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Existence of the largest-cycle Markov chain
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function Preorder
open scoped ENNReal BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace ExistsLargestCycleChainProof

open ExistsMarkedDrivingChain

/-- The canonical trajectory construction proves the existence statement. -/
theorem existsLargestCycleChain_proof : ExistsLargestCycleChain := by
  intro p
  let K := discreteKernel (X := ℕ) kernel (K1Weights.kernel_nonneg partitionFunction)
    (K1Weights.hasSum_kernel partitionFunction)
  let μ := Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac p) (lastKernel K)
  refine ⟨ℕ → ℕ, inferInstance, μ, fun ω n => ω n, inferInstance, fun n => measurable_pi_apply n,
    fun n x hx => ?_⟩
  change μ {ω | ∀ i ≤ n, ω i = x i} = _
  rw [cylinder_trajMeasure (lastKernel K) p n x hx]
  calc
    _ = ∏ i ∈ Finset.range n, ENNReal.ofReal (kernel (x i) (x (i + 1))) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact historyKernel_singleton kernel (K1Weights.kernel_nonneg partitionFunction)
        (K1Weights.hasSum_kernel partitionFunction) i (fun j : Finset.Iic i => x j) (x (i + 1))
    _ = _ := (ENNReal.ofReal_prod_of_nonneg
      (fun i hi => K1Weights.kernel_nonneg partitionFunction _ _)).symm

end ExistsLargestCycleChainProof
end PlanarMapsGrowthFragmentations
