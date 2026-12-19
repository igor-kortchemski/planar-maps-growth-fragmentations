/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Discrete
public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Time
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving

/-!
# Proof of Theorem 1: auxiliary results

The assembly applies the ranked truncation theorem along the Ulam blocks.  The discrete tail is
Lemma 22, the limiting tail follows from Bertoin's uniform `q`-summability, and finite-family
convergence is Corollary 19.  Finally the ranked twig sizes are identified with the cycles of the
balls, and the cell clock is converted to the clock of the growth-fragmentation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

universe u

open Theorem1Node Generations CellScale LampertiPath Proposition12Node CellLaw.Measurable

namespace Theorem1Node

/-- Convergence in law is preserved by almost-sure path equality. -/
theorem TendstoInLaw.congr_ae {E ι Ω' : Type*} {Ω : ι → Type*}
    [PseudoMetricSpace E] [MeasurableSpace E]
    {l : Filter ι} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'} {Y Y' : ∀ n, Ω n → ℝ≥0 → E}
    {Z Z' : Ω' → ℝ≥0 → E} (h : TendstoInLaw l μ Y ν Z)
    (hY : ∀ n, ∀ᵐ ω ∂μ n, Y n ω = Y' n ω) (hZ : ∀ᵐ ω ∂ν, Z ω = Z' ω) :
    TendstoInLaw l μ Y' ν Z' := by
  unfold TendstoInLaw TendstoInLawJoint at h ⊢
  refine ⟨fun n => ⟨fun t => ?_, aemeasurable_const⟩,
    ⟨fun t => ?_, aemeasurable_const⟩, ?_, ?_, ?_⟩
  · exact ((h.1 n).1 t).congr ((hY n).mono fun ω hω => congrFun hω t)
  · exact (h.2.1.1 t).congr (hZ.mono fun ω hω => congrFun hω t)
  · intro n
    filter_upwards [h.2.2.1 n, hY n] with ω hcad heq
    rw [← heq]
    exact hcad
  · filter_upwards [h.2.2.2.1, hZ] with ω hcad heq
    rw [← heq]
    exact hcad
  · intro Φ hΦ hb hc
    have hInt := h.2.2.2.2 Φ hΦ hb hc
    have heqY : (fun n => ∫ ω, Φ (Y n ω, ()) ∂μ n) =
        (fun n => ∫ ω, Φ (Y' n ω, ()) ∂μ n) := by
      funext n
      apply integral_congr_ae
      filter_upwards [hY n] with ω hω
      rw [hω]
    have heqZ : (∫ ω, Φ (Z ω, ()) ∂ν) = ∫ ω, Φ (Z' ω, ()) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hZ] with ω hω
      rw [hω]
    rw [← heqY, ← heqZ]
    exact hInt

end Theorem1Node

/-- **Theorem 1** from Corollary 19, Lemma 22, and Bertoin's uniform summability input. -/
theorem theorem1_of_inputs (h : Theorem1Inputs.{u}) : Theorem1.{u} := by
  intro Ω _ μ _ ξ hξ
  let c : ℝ≥0 := 2 * tTri / aTri
  have ha : 0 < aTri := by
    unfold aTri
    positivity
  have hc : 0 < c := div_pos peelingSpeed_pos ha
  have hγ : 0 < (1 / 2 : ℝ) := by norm_num
  have hsum_one := ae_cellCubeSummability hξ (zero_lt_one (α := ℝ≥0))
    (h.summability Ω μ ξ hξ 1 zero_lt_one)
  refine ⟨?_, ?_⟩
  · filter_upwards [hsum_one] with ω hω
    exact hω.2.1
  let A : PeelingAlgorithm := PeelingD2.layersAlgorithm PeelingD2.reachableRegions 0
  have hA : A.IsLayers := PeelingD2.layersAlgorithm_isLayers PeelingD2.reachableRegions 0
  let (p : ℕ) : IsProbabilityMeasure (boltzmann (p + 1)) :=
    boltzmannProbability (p + 1) (by omega)
  have hshift : Tendsto (fun p : ℕ => p + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  have hfamily : TendstoInLawFamily atTop (fun p => boltzmann (p + 1))
      (fun p T u t => (A.sizeAtHeight T u ⌊√(p + 1 : ℕ) * t⌋₊ : ℝ) / (p + 1 : ℕ))
      (fun _ _ _ => ()) μ (fun ω => cellAt (1 / 2) c (ξ ω)) (fun _ _ => ()) := by
    intro F
    exact (h.corollary19 A hA Ω μ ξ hξ F).comp_tendsto hshift
  have hcell (u : Ulam) : AEPath μ fun ω => cellAt (1 / 2) c (ξ ω) u :=
    (hfamily.coord u).aePath_limit
  have hreg : ∀ᵐ ω ∂μ, ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u) :=
    CellMoments.ae_cellPathRegularity μ hξ hγ hc
  have hsum := ae_cellCubeSummability hξ hc (h.summability Ω μ ξ hξ c hc)
  have hZpos : ∀ᵐ ω ∂μ, ∀ u t, 0 ≤ cellAt (1 / 2) c (ξ ω) u t := by
    filter_upwards [hsum] with ω hω
    exact hω.1
  have hcube : ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ (3 : ℝ) := by
    filter_upwards [hsum] with ω hω
    exact hω.2.2
  have hYpos : ∀ p, ∀ᵐ T ∂boltzmann (p + 1), ∀ u (t : ℝ≥0),
      0 ≤ (A.sizeAtHeight T u ⌊√(p + 1 : ℕ) * t⌋₊ : ℝ) / (p + 1 : ℕ) := by
    intro p
    filter_upwards [] with T
    intro u t
    positivity
  have hYtail (T : ℝ≥0) (η : ℝ) (hη : 0 < η) :=
    tendsto_limsup_discrete_cubeTail h.lemma22 hA 1 T hη
  have hZtail (T : ℝ≥0) (η : ℝ) (hη : 0 < η) :=
    tendsto_measure_limit_cubeTail hcell hreg hcube T hη
  have hYcadlag (p : ℕ) : ∀ᵐ T ∂boltzmann (p + 1), IsCadlag fun (t : ℝ≥0) =>
      ranked fun u => (A.sizeAtHeight T u ⌊√(p + 1 : ℕ) * t⌋₊ : ℝ) / (p + 1 : ℕ) :=
    ae_isCadlag_ranked_sizeAtHeight hA (p + 1)
  have hRanked := hfamily.tendstoInLaw_ranked_of_isCadlag
    (m := atTop) (G := Lemma21Proof.block) hYpos hZpos hYtail hZtail hYcadlag
  have hscalar (u : Ulam) (p : ℕ) : AEPath (boltzmann p)
      (fun T t => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) := by
    let F : Finset Ulam := {u}
    let j : F := ⟨u, Finset.mem_singleton_self _⟩
    have hv := (h.corollary19 A hA Ω μ ξ hξ F).aePath p
    have heval : Continuous (fun x : F → ℝ => x j) := continuous_apply j
    refine ⟨fun t => heval.measurable.comp_aemeasurable (hv.1 t), ?_⟩
    filter_upwards [hv.2] with T hT
    exact hT.continuous_comp heval
  have hAllPath (p : ℕ) : AEPath (boltzmann p) (fun T t =>
      ranked fun u => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) := by
    exact ⟨aemeasurable_ranked_eval (fun u => hscalar u p),
      ae_isCadlag_ranked_sizeAtHeight hA p⟩
  have hUnshifted : TendstoInLaw atTop boltzmann
      (fun p T t => ranked fun u => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ
      (fun ω t => ranked fun u => cellAt (1 / 2) c (ξ ω) u t) :=
    tendstoInLawJoint_of_nat_add hAllPath (fun _ => aemeasurable_const) 1 hRanked
  apply TendstoInLaw.congr_ae hUnshifted
  · intro p
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
    let _ := hT.1
    funext t
    exact (Twigs.ranked_ballCycles_eq PeelingD2.reachableRegions hA
      (Twigs.ends_of_finite PeelingD2.reachableRegions hA) (p : ℝ) ⌊√(p : ℝ) * t⌋₊).symm
  · have hregular : ∀ᵐ ω ∂μ, RegularCellDrivers (1 / 2) (ξ ω) :=
      CellLaw.Driving.ae_regularCellDrivers hξ hγ
    filter_upwards [hregular] with ω hy
    funext t
    apply congrArg ranked
    funext u
    exact cellAt_timeChange hc hy u t

end PlanarMapsGrowthFragmentations
