/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Arrival
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19CareerTail
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19MatchedSplits
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Lamperti

/-!
# Matched births on the coupling with stopped peeling heights
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node K4InverseSampling

/-- On one extension of the driving space, deterministic peeling careers converge,
every fixed ranked split is matched to the actual ranked daughter, and the stopped
height errors vanish at the specified parameters. -/
theorem exists_coupledBoltzmann_floor_stopped_and_matched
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
    ∃ (r : ℕ → ℕ) (_ : StrictMono r) (T : ℕ → unitInterval × Ω → Triangulation),
      (∀ n, MeasurePreserving (T n) P (boltzmann (p (r n)))) ∧
      ∀ᵐ w ∂P,
        (∀ u ∈ F, J1Tendsto (fun n => meshPath (twigRate (p (r n)))
          (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p (r n)))
          (cell (3 / 2) (2 * tTri) (ξ w.2) u)) ∧
        (∀ i, ∀ᶠ n in atTop, T n w ∉
          badStoppedClock A (p (r n)) (v i) (ε i) (L i) (δ i) (b i) (B i)) ∧
        (∀ u ∈ F, ∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
          |meshPath (twigRate (p (r n)))
            (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p (r n)) t| ≤ δ) ∧
        ∀ u ∈ F, ∀ (j : ℕ) (s : ℝ≥0),
          IsRankedJump (cell (3 / 2) (2 * tTri) (ξ w.2) u) j s →
          ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, Twigs.BornAt A (T n w) u j (k n)) ∧
            Tendsto (fun n => (A.daughterSize (T n w) u (k n) : ℝ) / p (r n)) atTop
              (𝓝 (drop (cell (3 / 2) (2 * tTri) (ξ w.2) u) s)) ∧
            Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p (r n))) atTop (𝓝 s) := by
  let P := (volume : Measure unitInterval).prod μ
  obtain ⟨r, hr, T, hT, hconv⟩ :=
    exists_coupledBoltzmann_floor_and_clock_errors hA hApprox hξ F p hp htop v ε δ b B L hε hδ hb hB
  have ha : 0 < 2 * tTri := Proposition12Node.peelingSpeed_pos
  have hreg : ∀ᵐ w : unitInterval × Ω ∂P,
      CellLaw.Measurable.RegularCellDrivers (3 / 2 : ℝ) (ξ w.2) :=
    (show MeasurePreserving Prod.snd P μ from measurePreserving_snd).quasiMeasurePreserving.ae
      (CellLaw.Driving.ae_regularCellDrivers hξ (by norm_num))
  have hpath : ∀ᵐ w ∂P, ∀ u ∈ F,
      J1Tendsto (fun n => meshPath (twigRate (p (r n)))
        (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p (r n)))
        (cell (3 / 2) (2 * tTri) (ξ w.2) u) ∧
      ∃ V : ℝ≥0, ∀ t ≥ V, cell (3 / 2) (2 * tTri) (ξ w.2) u t = 0 := by
    filter_upwards [hconv, hreg] with w hw hreg u hu
    obtain ⟨V, _, _, h0, _⟩ := (cell_has_regular_path ha hreg u).2.2.2.1
    have he (n : ℕ) : twigRate (p (r n)) = (p (r n) : ℝ≥0) ^ (3 / 2 : ℝ) := by
      simp only [twigRate, max_eq_right (Nat.succ_le_of_lt (hp (r n)))]
    exact ⟨by simpa only [he, mapCareers] using hw.1 u hu, V, h0⟩
  obtain ⟨m, hm, htail⟩ :=
    exists_subseq_mapCareer_uniform_late_tail hA (fun n => hp (r n)) hT F hpath
  have hlegal : ∀ᵐ w ∂P, ∀ n u k, LegalMark (mapCareers A (T (m n) w) u k).1
      (mapCareers A (T (m n) w) u (k + 1)).1 (mapCareers A (T (m n) w) u k).2 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun u => (hT (m n)).quasiMeasurePreserving.ae
      (ae_legal_mapCareer A hA (hp (r (m n))) u)
  have hends : ∀ᵐ w ∂P, ∀ n, Twigs.Ends A (T (m n) w) :=
    ae_all_iff.mpr fun n => (hT (m n)).quasiMeasurePreserving.ae (by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter (p (r (m n)))] with T hT
      let _ := hT.1
      exact Twigs.ends_of_finite PeelingD2.reachableRegions hA)
  refine ⟨r ∘ m, hr.comp hm, fun n => T (m n), fun n => hT (m n), ?_⟩
  filter_upwards [hpath, hconv, hreg, htail, hlegal, hends] with w hpath hconv hreg ht hl hE
  refine ⟨fun u hu => (hpath u hu).1.subseq hm,
    fun i => hm.tendsto_atTop.eventually (hconv.2 i), ht, ?_⟩
  intro u hu j s hs
  obtain ⟨k, hk, hsize, htime⟩ :=
    exists_ranked_split_of_mesh (fun n => hp (r (m n))) (htop.comp (hr.comp hm).tendsto_atTop)
      (fun n k => hl n u k) (cell_has_regular_path ha hreg u)
      ((hpath u hu).1.subseq hm) (ht u hu) hs
  exact ⟨k, hk.mono fun n hn => bornAt_of_unique_rankedMark (hE n) hn.1 hn.2, hsize, htime⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
