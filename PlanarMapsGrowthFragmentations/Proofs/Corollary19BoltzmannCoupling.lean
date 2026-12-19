/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19PathCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19ClockErrors
public import PlanarMapsGrowthFragmentations.Results.Lemma17
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitMap

/-!
# Couplings of Boltzmann samples over the given driving system
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Proposition12Node Lemma17Node

/-- Couple the map and its exponential holding times to the peeling-age limit of Lemma 17
on the same product extension of the driving space used for the height observations. -/
theorem exists_coupledBoltzmann_age {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ T : ℕ → unitInterval × Ω → Triangulation × (Ulam × ℕ → ℝ),
      (∀ n, MeasurePreserving (T n) P (mapWithClocksLaw (p n))) ∧
      ∀ᵐ w ∂P, J1Tendsto (fun n t (v : F) => mapAgeTwig A (p n) (T n w) v t)
        (fun t (v : F) => cell (3 / 2) (2 * tTri) (ξ w.2) v t) := by
  let G := Ulam × ℕ → ℝ
  let Q : Measure G := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let _ (n : ℕ) : IsProbabilityMeasure (boltzmann (p n)) := boltzmannProbability (p n) (hp n)
  let _ (n : ℕ) : IsProbabilityMeasure (mapWithClocksLaw (p n)) :=
    inferInstanceAs (IsProbabilityMeasure ((boltzmann (p n)).prod Q))
  let _ (n : ℕ) : IsProbabilityMeasure (boltzmannRepMeasure (p n)) :=
    isProbabilityMeasure_boltzmannRepMeasure (hp n)
  let ρ (n : ℕ) := (boltzmannRepMeasure (p n)).prod Q
  let _ (n : ℕ) : IsProbabilityMeasure (ρ n) := inferInstanceAs (IsProbabilityMeasure
    ((boltzmannRepMeasure (p n)).prod Q))
  let read (n : ℕ) : BoltzmannRep (p n) × G → Triangulation × G :=
    Prod.map BoltzmannRep.triangulation id
  have hm (n : ℕ) : MeasurePreserving (read n) (ρ n) (mapWithClocksLaw (p n)) :=
    (show MeasurePreserving (BoltzmannRep.triangulation (p := p n)) _ _ from
      ⟨measurable_of_countable _, map_boltzmannRepMeasure _⟩).prod (MeasurePreserving.id Q)
  have h := ((lemma17.{u} A hA).2 Ω μ ξ hξ F).comp_tendsto htop
  obtain ⟨T, hT, hconv⟩ := exists_coupledPaths_over_limit hm h
  exact ⟨T, hT, hconv.mono fun _ hw => hw.1⟩

/-- Corollary 18 gives a joint coupling of the relative paths and birth marks on the same
product type. The discrete samples carry their full Boltzmann laws. -/
theorem exists_coupledBoltzmann_relative (h18 : RelativeHeightInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ T : ℕ → unitInterval × Ω → Triangulation,
      (∀ n, MeasurePreserving (T n) P (boltzmann (p n))) ∧
      ∀ᵐ w ∂P, J1Tendsto
        (fun n t (v : F) => (A.relativeSize (T n w) v ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
        (fun t (v : F) => cell (1 / 2) (2 * tTri / aTri) (ξ w.2) v t) ∧
        Tendsto (fun n (v : F) =>
          (A.birthHeight (T n w) v : ℝ≥0∞) / ENNReal.ofReal √(p n : ℝ))
          atTop (𝓝 (fun v => birthAge (1 / 2) (2 * tTri / aTri) (ξ w.2) v)) := by
  let _ (n : ℕ) : IsProbabilityMeasure (boltzmann (p n)) := boltzmannProbability (p n) (hp n)
  let _ (n : ℕ) : IsProbabilityMeasure (boltzmannRepMeasure (p n)) :=
    isProbabilityMeasure_boltzmannRepMeasure (hp n)
  have hm (n : ℕ) :
      MeasurePreserving BoltzmannRep.triangulation (boltzmannRepMeasure (p n))
        (boltzmann (p n)) :=
    ⟨measurable_of_countable _, map_boltzmannRepMeasure _⟩
  exact exists_coupledPaths_over_limit hm ((h18 A hA Ω μ ξ hξ F).comp_tendsto htop)

/-- Select the clock-error subsequence from the already coupled peeling-age paths of
Lemma 17. The same sampled map and holding times carry both the peeling limit and the
stopped error estimates. -/
theorem exists_coupledBoltzmann_age_and_clock_errors
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    (hApprox : Corollary18Node.TwigStoppedHeightApproximation)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop)
    {I : Type*} [Countable I]
    (v : I → Ulam) (ε δ b B : I → ℝ) (L : I → ℝ≥0)
    (hε : ∀ i, 0 < ε i) (hδ : ∀ i, 0 < δ i) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B i) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ (r : ℕ → ℕ) (_ : StrictMono r)
      (T : ℕ → unitInterval × Ω → Triangulation × (Ulam × ℕ → ℝ)),
      (∀ n, MeasurePreserving (T n) P (mapWithClocksLaw (p (r n)))) ∧
      ∀ᵐ w ∂P,
        J1Tendsto (fun n t (u : F) => mapAgeTwig A (p (r n)) (T n w) u t)
          (fun t (u : F) => cell (3 / 2) (2 * tTri) (ξ w.2) u t) ∧
        ∀ i, ∀ᶠ n in atTop, (T n w).1 ∉
          badStoppedClock A (p (r n)) (v i) (ε i) (L i) (δ i) (b i) (B i) := by
  let P := (volume : Measure unitInterval).prod μ
  obtain ⟨T, hT, hconv⟩ := exists_coupledBoltzmann_age hA hξ F p hp htop
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmap (n : ℕ) : MeasurePreserving (fun w => (T n w).1) P (boltzmann (p n)) := by
    exact (show MeasurePreserving Prod.fst (mapWithClocksLaw (p n)) (boltzmann (p n))
      from measurePreserving_fst).comp (hT n)
  obtain ⟨r, hr, herr⟩ := exists_subseq_ae_stoppedClock hA hApprox htop hmap
    v ε δ b B L hε hδ hb hB
  refine ⟨r, hr, fun n => T (r n), fun n => hT (r n), ?_⟩
  filter_upwards [hconv, herr] with w hw he
  exact ⟨hw.subseq hr, he⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
