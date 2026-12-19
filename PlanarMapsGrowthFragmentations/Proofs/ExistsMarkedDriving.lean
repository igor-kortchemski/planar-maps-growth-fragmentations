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
# Existence of independent marked driving paths
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function Preorder
open scoped ENNReal BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace ExistsMarkedDrivingProof

open ExistsMarkedDrivingChain

private noncomputable def markedPathMeasure (m : ℕ) : Measure (ℕ → ℕ × ℕ) :=
  let K := discreteKernel (X := ℕ × ℕ) (fun a : ℕ × ℕ => markedKernel a.1)
    (fun a z => K1Weights.markedKernel_nonneg partitionFunction a.1 z)
    (fun a => K1Weights.hasSum_markedKernel partitionFunction a.1)
  Kernel.trajMeasure (X := fun _ : ℕ => ℕ × ℕ) (Measure.dirac (m, 0)) (lastKernel K)

private instance measurable_markedPathMeasure (m : ℕ) :
    IsProbabilityMeasure (markedPathMeasure m) := by
  unfold markedPathMeasure
  infer_instance

private noncomputable def drivingPath (ω : Ulam → ℕ → ℕ → ℕ × ℕ) :
    Ulam → ℕ → ℕ → ℕ × ℕ := fun u m k => ((ω u m k).1, (ω u m (k + 1)).2)

private noncomputable def drivingMeasure : Measure (Ulam → ℕ → ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun _ : Ulam => Measure.infinitePi fun m : ℕ => markedPathMeasure m

private instance drivingMeasure_isProbability : IsProbabilityMeasure drivingMeasure := by
  unfold drivingMeasure
  infer_instance

private lemma map_drivingMeasure (u : Ulam) (m : ℕ) :
    drivingMeasure.map (fun ω => ω u m) = markedPathMeasure m := by
  unfold drivingMeasure
  rw [show (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u m) =
    (fun f : ℕ → ℕ → ℕ × ℕ => f m) ∘ (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u) by rfl,
    ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply u),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma measurable_drivingPath (u : Ulam) (m k : ℕ) :
    Measurable fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => drivingPath ω u m k := by
  unfold drivingPath
  fun_prop

private lemma indep_drivingPath :
    iIndepFun (fun u ω => drivingPath ω u) drivingMeasure := by
  apply iIndepFun_infinitePi (X := fun (u : Ulam) (raw : ℕ → ℕ → ℕ × ℕ) (m k : ℕ) =>
    ((raw m k).1, (raw m (k + 1)).2))
  intro u
  exact Measurable.of_eval fun m => Measurable.of_eval fun k => by fun_prop

private lemma measurable_pathCylinder (n : ℕ) (z : ℕ → ℕ × ℕ) :
    MeasurableSet {w : ℕ → ℕ × ℕ | ∀ i ≤ n, w i = z i} := by
  rw [show {w : ℕ → ℕ × ℕ | ∀ i ≤ n, w i = z i} =
    ⋂ i ∈ Finset.range (n + 1), (fun w : ℕ → ℕ × ℕ => w i) ⁻¹' {z i} by
      ext w
      simp]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)

/-- The independent product construction proves `ExistsMarkedDriving`. -/
theorem existsMarkedDriving_proof : ExistsMarkedDriving := by
  refine ⟨Ulam → ℕ → ℕ → ℕ × ℕ, inferInstance, drivingMeasure, drivingPath, inferInstance,
    measurable_drivingPath, indep_drivingPath, ?_⟩
  intro u m n x y hx
  let K := discreteKernel (X := ℕ × ℕ) (fun a : ℕ × ℕ => markedKernel a.1)
    (fun a z => K1Weights.markedKernel_nonneg partitionFunction a.1 z)
    (fun a => K1Weights.hasSum_markedKernel partitionFunction a.1)
  let z : ℕ → ℕ × ℕ := fun i => (x i, if i = 0 then 0 else y (i - 1))
  have hz : z 0 = (m, 0) := by simp [z, hx]
  have hmap : drivingMeasure.map (fun ω => ω u m) = markedPathMeasure m :=
    map_drivingMeasure u m
  have hstart : ∀ᵐ ω ∂drivingMeasure, ω u m 0 = (m, 0) := by
    have hEvalStart : Measurable (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u m 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply m).comp (measurable_pi_apply u))
    apply (ae_map_iff hEvalStart.aemeasurable measurableSet_eq).mp
    have hmeasure : drivingMeasure.map (fun ω => ω u m 0) =
        (markedPathMeasure m).map (fun w => w 0) := by
      rw [show (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u m 0) =
        (fun w : ℕ → ℕ × ℕ => w 0) ∘ (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u m) by rfl,
        ← Measure.map_map (measurable_pi_apply 0)
          ((measurable_pi_apply m).comp (measurable_pi_apply u)), hmap]
    rw [hmeasure]
    exact ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_eq |>.mpr
      (trajectory_start (lastKernel K) (m, 0))
  have hset : {ω | (∀ i ≤ n, (drivingPath ω u m i).1 = x i) ∧
      ∀ i < n, (drivingPath ω u m i).2 = y i} =ᵐ[drivingMeasure]
      (fun ω => ω u m) ⁻¹' {w : ℕ → ℕ × ℕ | ∀ i ≤ n, w i = z i} := by
    filter_upwards [hstart] with ω h0
    apply propext
    constructor
    · rintro ⟨hx', hy⟩ i hi
      apply Prod.ext
      · simpa [drivingPath] using hx' i hi
      · by_cases hi0 : i = 0
        · subst i
          simpa [drivingPath, z] using congrArg Prod.snd h0
        · have hi_eq : i - 1 + 1 = i := by omega
          simpa [drivingPath, z, hi0, hi_eq] using hy (i - 1) (by omega)
    · intro h
      constructor
      · intro i hi
        simpa [drivingPath, z] using congrArg Prod.fst (h i hi)
      · intro i hi
        simpa [drivingPath, z] using congrArg Prod.snd (h (i + 1) (by omega))
  have hEval : Measurable (fun ω : Ulam → ℕ → ℕ → ℕ × ℕ => ω u m) :=
    Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply m).comp (measurable_pi_apply u))
  have hpre : drivingMeasure ((fun ω => ω u m) ⁻¹' {w : ℕ → ℕ × ℕ | ∀ i ≤ n, w i = z i}) =
      (drivingMeasure.map (fun ω => ω u m)) {w : ℕ → ℕ × ℕ | ∀ i ≤ n, w i = z i} :=
    (Measure.map_apply hEval (measurable_pathCylinder n z)).symm
  rw [measure_congr hset, hpre, hmap]
  change (Kernel.trajMeasure (X := fun _ : ℕ => ℕ × ℕ) (Measure.dirac (m, 0)) (lastKernel K))
    {w | ∀ i ≤ n, w i = z i} = _
  rw [cylinder_trajMeasure (lastKernel K) (m, 0) n z hz]
  calc
    _ = ∏ i ∈ Finset.range n, ENNReal.ofReal (markedKernel (x i) (x (i + 1), y i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [historyKernel_singleton (fun a : ℕ × ℕ => markedKernel a.1)
        (fun a z => K1Weights.markedKernel_nonneg partitionFunction a.1 z)
        (fun a => K1Weights.hasSum_markedKernel partitionFunction a.1) i
        (fun j : Finset.Iic i => z j) (z (i + 1))]
      simp [z]
    _ = _ := (ENNReal.ofReal_prod_of_nonneg
      (fun i hi => K1Weights.markedKernel_nonneg partitionFunction _ _)).symm

end ExistsMarkedDrivingProof
end PlanarMapsGrowthFragmentations
