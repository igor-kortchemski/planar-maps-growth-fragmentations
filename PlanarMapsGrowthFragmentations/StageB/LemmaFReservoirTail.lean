/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaF
public import PlanarMapsGrowthFragmentations.StageB.LemmaFIteration

/-!
# Combining the trial and barrier bounds for the reservoir estimate
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling WithHoles PeelingD2

/-- At bounded radius-to-scale ratio, the whole initial disk can serve as the
unexplored reservoir. -/
noncomputable def immediateReservoir (L i R s : ℕ) {c : ℝ}
    (hc : c * (s : ℝ) ^ 2 ≤ L) : ReservoirExploration L i R s c where
  Memory := Unit
  policy := ⟨fun _ => (), fun _ _ => none, fun _ _ _ _ => ()⟩
  terminalTime := fun _ => 0
  reservoir := fun _ _ => some 0
  failureMeasurable := by
    convert (MeasurableSet.univ : MeasurableSet (Set.univ : Set Triangulation)) using 1
    ext T; simp
  stopped := by simp [Policy.selected]
  certifies := by
    intro T _ hT d hd
    refine ⟨T.boundary, rfl, ?_⟩
    rwa [length_boundary, hT]

private theorem geometric_floor_le_power {a ε D : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t →
      (1 - ε) ^ ⌊a * t⌋₊ ≤ C * t ^ (-D) := by
  let k := ⌈D⌉₊
  let C := Real.exp ε * (k.factorial : ℝ) / (ε * a) ^ k
  refine ⟨C, by dsimp [C]; positivity, fun {t} ht => ?_⟩
  have ht' : 0 < t := by linarith
  let n := ⌊a * t⌋₊
  have hn : a * t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (1 - ε) ^ n ≤ Real.exp (ε - ε * a * t) := by
    calc
      _ ≤ Real.exp (-ε) ^ n := pow_le_pow_left₀ (by linarith)
        (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε)) _
      _ = Real.exp ((n : ℝ) * -ε) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hn.le hε.le])
  have hk : t ^ D ≤ t ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil _)
  have hfac := Real.pow_div_factorial_le_exp (ε * a * t)
    (by positivity : 0 ≤ ε * a * t) k
  have hpos : 0 < (ε * a) ^ k := by positivity
  have hmain : Real.exp (ε - ε * a * t) * t ^ k ≤ C := by
    apply (le_div_iff₀ hpos).mpr
    rw [Real.exp_sub]
    have hden : 0 < Real.exp (ε * a * t) := Real.exp_pos _
    apply (le_of_mul_le_mul_right ?_ hden)
    calc
      _ = Real.exp ε * (ε * a * t) ^ k := by simp only [mul_pow]; field_simp
      _ ≤ Real.exp ε * ((k.factorial : ℝ) * Real.exp (ε * a * t)) :=
        mul_le_mul_of_nonneg_left
          (by
            have hh := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp hfac
            simpa only [mul_comm] using hh)
          (Real.exp_nonneg _)
      _ = Real.exp ε * (k.factorial : ℝ) * Real.exp (ε * a * t) := by ring
  rw [Real.rpow_neg ht'.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul he hk (by positivity) (Real.exp_nonneg _)).trans hmain)

/-- For an actual terminal failure event, a uniform survival contraction and the
stopped-chain barrier comparison give the polynomial estimate. -/
theorem reservoir_failure_bound_of_barrier {a ε K D : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 ≤ K) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R s L i : ℕ} {c : ℝ}, 1 ≤ s → s ≤ R → R * s ≤ L →
      ∀ (E : ReservoirExploration L i R s c),
      let t := (R : ℝ) / s
      let m := ⌊t ^ (3 / 4 : ℝ) * (s : ℝ) ^ 2⌋₊
      let rounds := ⌊a * t⌋₊
      2 ≤ m →
      ∀ (N : ℕ) (barrier : Set Triangulation) (survive : ℕ → Set Triangulation),
        (N : ℝ) ≤ K * t * (s : ℝ) ^ 3 →
        boltzmann L barrier ≤ ENNReal.ofReal (largestBarrierHit m N L) →
        (∀ j, boltzmann L (survive (j + 1)) ≤
          ENNReal.ofReal (1 - ε) * boltzmann L (survive j)) →
        E.failure ⊆ barrier ∪ survive rounds →
        boltzmann L E.failure ≤ ENNReal.ofReal (C * ((s : ℝ) / R) ^ D) := by
  obtain ⟨B, hB, hbar⟩ := largestBarrierHit_scaled (b := 4 * D) (by positivity) hK
  obtain ⟨G, hG, hgeo⟩ := geometric_floor_le_power (D := D) ha hε hε'
  refine ⟨B + G, by positivity, ?_⟩
  intro R s L i c hs hRs hL E t m rounds hm N barrier survive hN hhit hstep hfail
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hR : 0 < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have ht : 1 ≤ t := (one_le_div hs').mpr (by exact_mod_cast hRs)
  have hL' : t * (s : ℝ) ^ 2 ≤ L := by
    have he : t * (s : ℝ) ^ 2 = (R : ℝ) * s := by dsimp [t]; field_simp
    rw [he]
    exact_mod_cast hL
  have hLp : 0 < L := (Nat.mul_pos hR (by omega)).trans_le hL
  let := boltzmannProbability L hLp
  have hpow : t ^ (-D) = ((s : ℝ) / R) ^ D := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    simp [t, inv_div]
  have hhit' := (hbar ht hs' hL' hN hm)
  rw [show -(4 * D) / 4 = -D by ring] at hhit'
  have hg := hgeo ht
  change (1 - ε) ^ rounds ≤ G * t ^ (-D) at hg
  have hf := trial_failure_le_barrier_add_geometric (boltzmann L) survive hstep hfail
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hε')] at hf
  calc
    _ ≤ ENNReal.ofReal (largestBarrierHit m N L) + ENNReal.ofReal ((1 - ε) ^ rounds) :=
      hf.trans (add_le_add hhit le_rfl)
    _ ≤ ENNReal.ofReal (B * t ^ (-D)) + ENNReal.ofReal (G * t ^ (-D)) :=
      add_le_add (ENNReal.ofReal_le_ofReal hhit') (ENNReal.ofReal_le_ofReal hg)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hpow]

/-- A restarted exploration with the stated radius certificate, a continuing-chain
time budget and the two failure bounds implies the reservoir small-ball estimate.
The bounded ratio regime uses the disk itself as the reservoir. -/
theorem boundarySmallBallWithReservoir_of_restarted_trials
    {C₀ c a ε K t₀ : ℝ} (hC : 1 ≤ C₀) (hc : 0 < c) (hc₀ : c ≤ C₀)
    (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 ≤ K) (_ht₀ : 1 ≤ t₀)
    (htrials : ∀ (R s L : ℕ), 1 ≤ R → 1 ≤ s → C₀ * s ≤ R → R * s ≤ L →
      ∀ i : Fin L, let t := (R : ℝ) / s
        t₀ ≤ t →
        let m := ⌊t ^ (3 / 4 : ℝ) * (s : ℝ) ^ 2⌋₊
        ∃ (E : ReservoirExploration L i R s c) (N : ℕ)
          (barrier : Set Triangulation) (survive : ℕ → Set Triangulation),
          2 ≤ m ∧ (N : ℝ) ≤ K * t * (s : ℝ) ^ 3 ∧
          boltzmann L barrier ≤ ENNReal.ofReal (largestBarrierHit m N L) ∧
          (∀ j, boltzmann L (survive (j + 1)) ≤
            ENNReal.ofReal (1 - ε) * boltzmann L (survive j)) ∧
          E.failure ⊆ barrier ∪ survive ⌊a * t⌋₊) :
    BoundarySmallBallWithReservoir := by
  refine ⟨C₀, c, by linarith, hc, fun D hD => ?_⟩
  obtain ⟨C, hCpos, hbound⟩ := reservoir_failure_bound_of_barrier ha hε hε' hK hD
  let C' := max C (t₀ ^ D)
  refine ⟨C', hCpos.trans_le (le_max_left _ _), fun R s L hR hs hR' hL i => ?_⟩
  let t := (R : ℝ) / s
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsR : s ≤ R := by
    exact_mod_cast ((le_mul_of_one_le_left hspos.le hC).trans hR')
  by_cases ht : t₀ ≤ t
  · obtain ⟨E, N, barrier, survive, hm, hn, hb, hstep, hf⟩ :=
      htrials R s L hR hs hR' hL i ht
    refine ⟨E, (hbound hs hsR hL E hm N barrier survive hn hb hstep hf).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hLp : 0 < L := (Nat.mul_pos hR hs).trans_le hL
    let := boltzmannProbability L hLp
    have hcL : c * (s : ℝ) ^ 2 ≤ L := by
      calc
        _ = (c * s) * s := by ring
        _ ≤ (R : ℝ) * s :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc₀ hspos.le).trans hR') hspos.le
        _ ≤ _ := by exact_mod_cast hL
    refine ⟨immediateReservoir L i R s hcL, ?_⟩
    have hpow : t ^ D ≤ C' :=
      (Real.rpow_le_rpow (by positivity) (le_of_not_ge ht) hD.le).trans (le_max_right _ _)
    have hreq : 1 ≤ C' * ((s : ℝ) / R) ^ D := by
      have he : ((s : ℝ) / R) ^ D = (t ^ D)⁻¹ := by
        rw [← Real.inv_rpow (by positivity)]
        simp [t, inv_div]
      rw [he, ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr hpow
    have hμ : boltzmann L (immediateReservoir L i R s hcL).failure ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    exact hμ.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hreq)

end LemmaF
end PlanarMapsGrowthFragmentations
