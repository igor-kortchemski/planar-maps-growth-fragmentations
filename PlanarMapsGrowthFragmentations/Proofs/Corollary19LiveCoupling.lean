/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19MatchedCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19LiveClock
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Ranks
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Cutoff

/-!
# The coupling with local height clocks and actual ranked splits
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node K4InverseSampling Corollary18Node Proposition12Node

/-- The scaled peeling cell has a positive lower bound on each compact live interval. -/
theorem scaled_posLowerBound {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {V : ℝ≥0} (hV : V ∈ beforeAbsorption (twigLifetime z y)) :
    ∃ d > 0, ∀ t ≤ V, d ≤ LampertiPath.scaled (3 / 2) y z (2 * tTri) t := by
  let a := z ^ (3 / 2 : ℝ)
  have ha : 0 < a := NNReal.rpow_pos hz
  have hpre : V / a ∈ beforeAbsorption (rootLifetime y) := by
    change ((V / a : ℝ≥0) : ℝ≥0∞) < _
    rw [ENNReal.coe_div ha.ne',
      ENNReal.div_lt_iff (Or.inl (by exact_mod_cast ha.ne')) (Or.inl ENNReal.coe_ne_top)]
    exact hV
  obtain ⟨d, hd, hl⟩ := cellXTilde_posLowerBound hy hpre
  refine ⟨(z : ℝ) * d, mul_pos (NNReal.coe_pos.mpr hz) hd, fun t ht => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hl (t / a)
    (div_le_div_of_nonneg_right ht zero_le)) z.2
  have he : z ^ (-(3 / 2 : ℝ)) * (2 * tTri) * t = (2 * tTri) * (t / a) := by
    simp only [a, NNReal.rpow_neg, div_eq_mul_inv]
    ac_rfl
  rw [LampertiPath.scaled, he]
  exact h

/-- Under the stopped approximation estimate, one Boltzmann subsequence has locally
convergent height clocks and identifies every actual ranked split of a finite family. -/
theorem exists_coupledBoltzmann_live_clocks_and_matched
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    (hApprox : TwigStoppedHeightApproximation)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ (r : ℕ → ℕ) (_ : StrictMono r) (T : ℕ → unitInterval × Ω → Triangulation),
      (∀ n, MeasurePreserving (T n) P (boltzmann (p (r n)))) ∧
      ∀ᵐ w ∂P, ∀ u ∈ F,
        let x := cell (3 / 2) (2 * tTri) (ξ w.2) u
        J1Tendsto (fun n => meshPath (twigRate (p (r n)))
          (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p (r n))) x ∧
        (∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
          |meshPath (twigRate (p (r n)))
            (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p (r n)) t| ≤ δ) ∧
        ∃ z : ℝ≥0, 0 < z ∧ x = LampertiPath.scaled (3 / 2) (ξ w.2 u) z (2 * tTri) ∧
          (∀ R ∈ beforeAbsorption (twigLifetime z (ξ w.2 u)),
            TendstoUniformlyOn (fun n (t : ℝ≥0) =>
              ((absoluteHeight A (T n w) u ⌊(p (r n) : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) -
                absoluteHeight A (T n w) u 0) / √(p (r n) : ℝ))
              (fun t => (twigLimitHeight z (ξ w.2 u) t : ℝ)) atTop (Set.Iic R)) ∧
          ∀ j s, IsRankedJump x j s →
            ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, Twigs.BornAt A (T n w) u j (k n)) ∧
              Tendsto (fun n => (A.daughterSize (T n w) u (k n) : ℝ) / p (r n)) atTop
                (𝓝 (drop x s)) ∧
              Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p (r n))) atTop (𝓝 s) := by
  let I := {i : Ulam × ℚ × ℚ × ℚ × ℚ × ℕ //
    0 < i.2.1 ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2.1 ∧ i.2.2.2.1 ≤ i.2.2.2.2.1}
  obtain ⟨r, hr, T, hT, hc⟩ :=
    exists_coupledBoltzmann_floor_stopped_and_matched hA hApprox hξ F p hp htop
      (fun i : I => i.1.1) (fun i => i.1.2.1) (fun i => i.1.2.2.1)
      (fun i => i.1.2.2.2.1) (fun i => i.1.2.2.2.2.1) (fun i => i.1.2.2.2.2.2)
      (fun i => by exact_mod_cast i.2.1) (fun i => by exact_mod_cast i.2.2.1)
      (fun i => by exact_mod_cast i.2.2.2.1) (fun i => by exact_mod_cast i.2.2.2.2)
  let P := (volume : Measure unitInterval).prod μ
  have hW : MeasurePreserving Prod.snd P μ := measurePreserving_snd
  have hreg := hW.quasiMeasurePreserving.ae
    (CellLaw.Driving.ae_regularCellDrivers hξ (show (0 : ℝ) < 3 / 2 by norm_num))
  have hreg' := hW.quasiMeasurePreserving.ae
    (CellLaw.Driving.ae_regularCellDrivers hξ (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨r, hr, T, hT, ?_⟩
  filter_upwards [hc, hreg, hreg'] with w hw hg hg' u hu
  obtain ⟨z, hz, hx, _, _⟩ := cell_heightClock_matches hg hg' u
  refine ⟨hw.1 u hu, hw.2.2.1 u hu, z, hz, hx, ?_, hw.2.2.2 u hu⟩
  let x := cell (3 / 2) (2 * tTri) (ξ w.2) u
  have hpos V (hV : V ∈ beforeAbsorption (twigLifetime z (ξ w.2 u))) :
      ∃ d > 0, ∀ t ≤ V, d ≤ x t := by
    dsimp only [x]
    rw [hx]
    exact scaled_posLowerBound hz (hg.cadlag u) hV
  have hrate (n : ℕ) : twigRate (p (r n)) = (p (r n) : ℝ≥0) ^ (3 / 2 : ℝ) := by
    simp only [twigRate, max_eq_right (Nat.succ_le_of_lt (hp (r n)))]
  have he := tendstoUniformlyOn_centered_twig_height hA (fun n => hp (r n))
    (htop.comp hr.tendsto_atTop) (cell_has_regular_path peelingSpeed_pos hg u).2.1 hpos
    (by simpa only [hrate, mapCareers] using hw.1 u hu)
    (fun ε δ b B L hε hδ hb hB => hw.2.1 ⟨(u, ε, δ, b, B, L), hε, hδ, hb, hB⟩)
  intro R hR
  apply (he R hR).congr_right
  intro t ht
  have ht' := (ENNReal.coe_le_coe.mpr (show t ≤ R from ht)).trans_lt hR
  dsimp only
  rw [coe_twigLimitHeight_eq_integral hz (hg.cadlag u) (hg.decay u) ht', ← hx]

end PlanarMapsGrowthFragmentations.Corollary19Node
