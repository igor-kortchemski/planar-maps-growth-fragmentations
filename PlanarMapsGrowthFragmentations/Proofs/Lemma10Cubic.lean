/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Drift
public import PlanarMapsGrowthFragmentations.Proofs.Lemma10Tests

/-!
# The first ratio moment from the cubic peeling identity
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.Lemma10Proof

open Filter MeasureTheory Topology K1Weights
open scoped Real

private noncomputable def eventMean (p : ℕ) : (ℕ → ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := bNew p * f (p + 1) 0 +
    ∑ k ∈ Finset.range p, bSplit p k * f (max (k + 1) (p - k)) (min (k + 1) (p - k))
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add a, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring

private lemma eventMean_congr (p : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ l s : ℕ, l + s = p + 1 → f l s = g l s) : eventMean p f = eventMean p g := by
  change bNew p * f (p + 1) 0 + _ = bNew p * g (p + 1) 0 + _
  rw [h _ _ (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hsum : max (k + 1) (p - k) + min (k + 1) (p - k) = p + 1 := by
    rw [add_comm, min_add_max]
    omega
  rw [h _ _ hsum]

private lemma eventMean_mono (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p)
    {f g : ℕ → ℕ → ℝ} (h : ∀ l s, f l s ≤ g l s) : eventMean p f ≤ eventMean p g := by
  change bNew p * f (p + 1) 0 + _ ≤ bNew p * g (p + 1) 0 + _
  apply add_le_add (mul_le_mul_of_nonneg_left (h _ _) (bNew_nonneg hZ hp))
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (h _ _) (bSplit_nonneg hZ hp (Finset.mem_range.mp hk))

private lemma eventMean_const (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p) (a : ℝ) :
    eventMean p (fun _ _ => a) = a := by
  have h := peeling_probabilities hZ (show 1 ≤ p by omega)
  simp only [show p ≠ 2 by omega, ite_false, add_zero] at h
  change bNew p * a + ∑ k ∈ Finset.range p, bSplit p k * a = a
  rw [← Finset.sum_mul, ← add_mul, h, one_mul]

private noncomputable def U (p : ℕ) : ℝ := p * volumeWeight p

private lemma eventMean_U (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) :
    eventMean p (fun l s => U l + U s) = U p := by
  have heq : offspringMean p U = U p := offspringMean_mul_volume hZ hp
  rw [← heq]
  change bNew p * (U (p + 1) + U 0) +
    ∑ k ∈ Finset.range p, bSplit p k * (U (max (k + 1) (p - k)) + U (min (k + 1) (p - k))) = _
  rw [show U 0 = 0 by simp [U], add_zero]
  unfold offspringMean
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rcases le_total (k + 1) (p - k) with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

private noncomputable def exceptionSize : ℝ := 4 / 3 + 2 / √3

private noncomputable def cubicException (l : ℕ) : ℝ := if l = 1 then exceptionSize else 0

private lemma U_formula (n : ℕ) :
    U n = 4 / 3 * (n : ℝ) ^ 3 - 8 / 3 * (n : ℝ) ^ 2 + n + cubicException n := by
  by_cases h : n = 1
  · subst n
    simp [U, volumeWeight, cubicException, exceptionSize]
    ring
  · simp [U, volumeWeight, cubicException, h]
    ring

private noncomputable def cubicFactor (p : ℕ) : ℝ := (4 * p - 4 / 3) * (p : ℝ) ^ 2

private lemma cubic_pointwise {p : ℕ} (hp : 3 ≤ p) {l s : ℕ} (hls : l + s = p + 1) :
    U l + U s - U p =
      (-1 / 3 : ℝ) + (cubicException l + cubicException s) + cubicFactor p *
        ((1 - (p : ℝ)⁻¹) * ((l : ℝ) / p - 1) + (1 - (l : ℝ) / p) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h : (l : ℝ) + s = (p : ℝ) + 1 := by exact_mod_cast hls
  have hs : (s : ℝ) = (p : ℝ) + 1 - l := by linarith
  rw [U_formula l, U_formula s, U_formula p, show cubicException p = 0 by
    simp [cubicException, show p ≠ 1 by omega], cubicFactor]
  simp only [hs]
  field_simp
  ring

private lemma integral_eq_eventMean (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p)
    (F : ℝ → ℝ) :
    (∫ x, F x ∂logStepLaw p) = eventMean p (fun l _ => F (Real.log ((l : ℝ) / p))) := by
  rw [integral_logStepLaw hZ hp]
  simp [eventMean]

private lemma integral_ratio_eq (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p)
    (F : ℝ → ℝ) :
    (∫ x, F (Real.exp x) ∂logStepLaw p) =
      eventMean p (fun l _ => F ((l : ℝ) / p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [integral_eq_eventMean hZ hp]
  change bNew p * F (Real.exp _) + _ = bNew p * F _ + _
  rw [Real.exp_log (by positivity)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hn : (0 : ℝ) < (↑(max (k + 1) (p - k)) : ℝ) := by positivity
  dsimp only
  rw [Real.exp_log (div_pos hn hp0)]

private noncomputable def firstRatio (p : ℕ) : ℝ :=
  ∫ x, (Real.exp x - 1) ∂logStepLaw p

private noncomputable def secondRatio (p : ℕ) : ℝ :=
  ∫ x, (1 - Real.exp x) ^ 2 ∂logStepLaw p

private lemma cubic_drift_eq (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p) :
    cubicFactor p * ((1 - (p : ℝ)⁻¹) * firstRatio p + secondRatio p) =
      1 / 3 - eventMean p (fun l s => cubicException l + cubicException s) := by
  have hp₁ : 1 ≤ p := by omega
  unfold firstRatio secondRatio
  rw [integral_ratio_eq hZ hp (fun x => x - 1), integral_ratio_eq hZ hp (fun x => (1 - x) ^ 2)]
  have heq := eventMean_congr p fun l s hls => cubic_pointwise hp hls
  change eventMean p ((fun l s => U l + U s) - fun _ _ => U p) =
    eventMean p (((fun _ _ => (-1 / 3 : ℝ)) + fun l s => cubicException l + cubicException s) +
      cubicFactor p • ((1 - (p : ℝ)⁻¹) • (fun (l _ : ℕ) => (l : ℝ) / p - 1) +
        fun (l _ : ℕ) => (1 - (l : ℝ) / p) ^ 2)) at heq
  simp only [map_sub, map_add, map_smul, smul_eq_mul, eventMean_const hZ hp,
    eventMean_U hZ hp₁] at heq
  linarith

private lemma tendsto_ratio_combination (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) *
      ((1 - (p : ℝ)⁻¹) * firstRatio p + secondRatio p)) atTop (𝓝 0) := by
  let B : ℝ := 1 / 3 + 2 * exceptionSize
  have hE : 0 ≤ exceptionSize := by unfold exceptionSize; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlim : Tendsto (fun p : ℕ => B * (p : ℝ) ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul B
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 3] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have he : ∀ l : ℕ, 0 ≤ cubicException l ∧ cubicException l ≤ exceptionSize := by
    intro l
    unfold cubicException
    split_ifs
    · exact ⟨hE, le_rfl⟩
    · exact ⟨le_rfl, hE⟩
  have he₀ := eventMean_mono hZ (p := p) (by omega)
    (f := fun _ _ => 0) (g := fun l s => cubicException l + cubicException s)
    (fun l s => add_nonneg (he l).1 (he s).1)
  have he₁ := eventMean_mono hZ (p := p) (by omega)
    (f := fun l s => cubicException l + cubicException s) (g := fun _ _ => 2 * exceptionSize)
    (fun l s => by linarith [(he l).2, (he s).2])
  rw [eventMean_const hZ hp] at he₀ he₁
  have hnum : |1 / 3 - eventMean p (fun l s => cubicException l + cubicException s)| ≤ B :=
    abs_le.mpr ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
  have hden : (p : ℝ) ^ 3 ≤ cubicFactor p := by
    unfold cubicFactor
    rw [pow_succ, mul_comm ((p : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hden₀ := (show 0 < (p : ℝ) ^ 3 by positivity).trans_le hden
  have heq : (1 - (p : ℝ)⁻¹) * firstRatio p + secondRatio p =
      (1 / 3 - eventMean p (fun l s => cubicException l + cubicException s)) / cubicFactor p := by
    apply (eq_div_iff hden₀.ne').mpr
    rw [mul_comm]
    exact cubic_drift_eq hZ hp
  rw [heq, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hp0.le _),
    abs_of_pos hden₀]
  calc
    _ ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (B / (p : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right hnum hden₀.le).trans
        (div_le_div_of_nonneg_left hB (by positivity) hden)
    _ = _ := by
      rw [show -(3 / 2 : ℝ) = 3 / 2 + -3 by norm_num, Real.rpow_add hp0,
        Real.rpow_neg hp0.le, Real.rpow_ofNat]
      ring

/-- The rescaled first ratio moment converges by the cubic identity and the second moment. -/
theorem tendsto_first_ratio (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) *
      ∫ x, (Real.exp x - 1) ∂logStepLaw p) atTop (𝓝 (-(16 / 3) * tTri)) := by
  have hcomb := tendsto_ratio_combination hZ
  have hsq := tendsto_square_ratio hZ
  have h := hcomb.sub hsq
  have h₀ : Tendsto (fun p : ℕ => 1 - (p : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hdiv := h.div h₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_one, zero_sub, ← neg_mul] at hdiv
  apply hdiv.congr'
  filter_upwards [eventually_ge_atTop 3] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : 1 - (p : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr
    ((inv_lt_one₀ hp0).mpr (by linarith))).ne'
  change ((p : ℝ) ^ (3 / 2 : ℝ) * ((1 - (p : ℝ)⁻¹) * firstRatio p + secondRatio p) -
    (p : ℝ) ^ (3 / 2 : ℝ) * secondRatio p) / (1 - (p : ℝ)⁻¹) =
      (p : ℝ) ^ (3 / 2 : ℝ) * firstRatio p
  apply (div_eq_iff hn).2
  ring

/-- The rescaled truncated logarithmic first moment for Lemma 10. -/
theorem tendsto_truncated_log (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) *
      ∫ x in Set.Icc (-1 : ℝ) 1, x ∂logStepLaw p) atTop
      (𝓝 (-tTri * (32 * (3 * Real.pi - 7) / 9))) := by
  have h := (tendsto_first_ratio hZ).add (tendsto_log_compensation hZ)
  have hc : -(16 / 3 : ℝ) * tTri + 2 * tTri * (8 / 9 * (17 - 6 * Real.pi)) =
      -tTri * (32 * (3 * Real.pi - 7) / 9) := by ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with p hp
  rw [integral_logStepLaw_restrict hZ hp, ← mul_add]
  congr 1
  rw [integral_eq_eventMean hZ hp, integral_eq_eventMean hZ hp, integral_eq_eventMean hZ hp,
    ← map_add]
  congr 1
  funext l s
  simp only [Pi.add_apply]
  ring

end PlanarMapsGrowthFragmentations.Lemma10Proof
