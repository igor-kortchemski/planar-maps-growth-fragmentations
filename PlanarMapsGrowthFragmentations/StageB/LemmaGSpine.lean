/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Cost
public import PlanarMapsGrowthFragmentations.StageB.Lemma25WalkMoments
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The cumulative layer cost of the perimeter spine
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open Lemma25Node PeelingAlgorithm PeelingD2

/-- The expected cost at a spine peel is at most a constant times the reciprocal perimeter. -/
theorem spine_stepCost_mean : ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ, 1 ≤ z →
    spineStep (stepCost z) z ≤ B * (z : ℝ)⁻¹ := by
  obtain ⟨c, C, hc, hC, hweights⟩ := spineWeight_comparison
  let B := 2 * C / c
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * B, by positivity, fun z hz => ?_⟩
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hratio (y : ℕ) (hy : 1 ≤ y) (hyz : y ≤ z + 1) : spineWeight y / spineWeight z ≤ B := by
    have hle : (y : ℝ) ≤ 4 * (z : ℝ) := by exact_mod_cast (by omega : y ≤ 4 * z)
    have hs : √(y : ℝ) ≤ 2 * √(z : ℝ) := by
      calc
        _ ≤ √(4 * (z : ℝ)) := Real.sqrt_le_sqrt hle
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ C * √(y : ℝ) / (c * √(z : ℝ)) := by
        exact div_le_div₀ (by positivity) (hweights y hy).2 (by positivity) (hweights z hz).1
      _ ≤ C * (2 * √(z : ℝ)) / (c * √(z : ℝ)) := by gcongr
      _ = B := by
        dsimp [B]
        field_simp
  have hfirst : 2 * ∑ k ∈ Finset.range z, (k : ℝ) * spineDown k ≤ 1 / √(3 : ℝ) := by
    have h := walk_truncated_first hz
    have htail := (walkTail_pos z).le
    have hnon : 0 ≤ (3 * (z : ℝ) - 1) * walkTail z := by
      exact mul_nonneg (by linarith [show (1 : ℝ) ≤ z by exact_mod_cast hz]) htail
    linarith
  have hcost (k : ℕ) (hk : k < z) : stepCost z (z - k) = (k : ℝ) * (z : ℝ)⁻¹ := by
    rw [stepCost_of_le (Nat.sub_le ..), Nat.cast_sub hk.le, sub_sub_cancel, div_eq_mul_inv]
  have hnew : stepCost z (z + 1) ≤ (z : ℝ)⁻¹ := by
    rw [stepCost_succ, one_div]
    exact inv_anti₀ hz₀ (by linarith)
  have hsqrt : (1 / √(3 : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  have hnewTerm : (1 / √(3 : ℝ)) * (spineWeight (z + 1) / spineWeight z) *
      stepCost z (z + 1) ≤ (1 / √(3 : ℝ)) * B * (z : ℝ)⁻¹ := by
    have hstep := stepCost_nonneg z (z + 1)
    have hratio' := hratio (z + 1) (by omega) le_rfl
    gcongr
  have hsum : (∑ k ∈ Finset.range z, 2 *
      (spineDown k * (spineWeight (z - k) / spineWeight z) * stepCost z (z - k))) ≤
        (1 / √(3 : ℝ)) * B * (z : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ k ∈ Finset.range z, 2 * (spineDown k * B * ((k : ℝ) * (z : ℝ)⁻¹)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [hcost k hk']
        have hratio' := hratio (z - k) (by omega) (by omega)
        have hd := spineDown_nonneg k
        gcongr
      _ = (2 * ∑ k ∈ Finset.range z, (k : ℝ) * spineDown k) * B * (z : ℝ)⁻¹ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := by gcongr
  unfold spineStep
  calc
    _ ≤ (1 / √(3 : ℝ)) * B * (z : ℝ)⁻¹ + (1 / √(3 : ℝ)) * B * (z : ℝ)⁻¹ :=
      add_le_add hnewTerm hsum
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hB.le)
        (inv_nonneg.mpr hz₀.le)
      linear_combination 2 * h

/-- The reciprocal-perimeter reward accumulated while the spine is below its cutoff. -/
noncomputable def spineCostPotential (m z : ℕ) : ℝ :=
  ⨆ n, spineReward (fun j => if j ≤ m then (j : ℝ)⁻¹ else 0) n z

/-- The cumulative potential has the reciprocal-perimeter reward as its one-step drift. -/
theorem spineCostPotential_drift (m z : ℕ) (hz : 1 ≤ z) :
    spineCostPotential m z = (if z ≤ m then (z : ℝ)⁻¹ else 0) +
      spineStep (spineCostPotential m) z := by
  let R (j : ℕ) : ℝ := if j ≤ m then (j : ℝ)⁻¹ else 0
  have hR (j : ℕ) : 0 ≤ R j := by dsimp [R]; split <;> positivity
  have hmono (j : ℕ) (hj : 1 ≤ j) : Monotone (fun n => spineReward R n j) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing j with
    | zero =>
      simpa [spineReward, spineStep] using hR j
    | succ n ih =>
      change R j + spineStep (spineReward R n) j ≤ R j + spineStep (spineReward R (n + 1)) j
      exact add_le_add_right (spineStep_mono ih j) _
  obtain ⟨C, _, hC⟩ := spineReward_below_le
  have hlim (j : ℕ) (hj : 1 ≤ j) :
      Tendsto (fun n => spineReward R n j) atTop (𝓝 (spineCostPotential m j)) := by
    change Tendsto (fun n => spineReward R n j) atTop (𝓝 (⨆ n, spineReward R n j))
    refine tendsto_atTop_ciSup (hmono j hj) ⟨C * √(m : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hC m n j hj).2
  have hstep : Tendsto (fun n => spineStep (spineReward R n) z) atTop
      (𝓝 (spineStep (spineCostPotential m) z)) := by
    unfold spineStep
    apply Tendsto.add
    · exact tendsto_const_nhds.mul (hlim (z + 1) (by omega))
    · apply tendsto_finsetSum
      intro k hk
      apply Tendsto.const_mul
      exact tendsto_const_nhds.mul (hlim (z - k) (by have := Finset.mem_range.mp hk; omega))
  have hshift : Tendsto (fun n => spineReward R (n + 1) z) atTop
      (𝓝 (spineCostPotential m z)) :=
    (hlim z hz).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hshift (tendsto_const_nhds.add hstep)

/-- The potential is nonnegative and uniformly of order the square root of the cutoff. -/
theorem spineCostPotential_bounds : ∃ C : ℝ, 0 < C ∧ ∀ m z : ℕ, 1 ≤ z →
    0 ≤ spineCostPotential m z ∧ spineCostPotential m z ≤ C * √(m : ℝ) := by
  obtain ⟨C, hC, h⟩ := spineReward_below_le
  refine ⟨C, hC, fun m z hz => ⟨?_, ?_⟩⟩
  · have hb : BddAbove (range (fun n => spineReward (fun j => if j ≤ m then (j : ℝ)⁻¹ else 0)
        n z)) := ⟨C * √(m : ℝ), fun _ ⟨n, hn⟩ => hn ▸ (h m n z hz).2⟩
    exact le_ciSup hb 0
  · exact ciSup_le (fun n => (h m n z hz).2)

private theorem spineStep_linear (a b : ℝ) (f g : ℕ → ℝ) (z : ℕ) :
    spineStep (fun j => a * f j + b * g j) z = a * spineStep f z + b * spineStep g z := by
  simp only [spineStep, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [show (∑ k ∈ Finset.range z, 2 * (spineDown k *
      (spineWeight (z - k) / spineWeight z) * (a * f (z - k)))) =
      ∑ k ∈ Finset.range z, a * (2 * (spineDown k *
        (spineWeight (z - k) / spineWeight z) * f (z - k))) by
    apply Finset.sum_congr rfl
    intro k _
    ring]
  rw [show (∑ k ∈ Finset.range z, 2 * (spineDown k *
      (spineWeight (z - k) / spineWeight z) * (b * g (z - k)))) =
      ∑ k ∈ Finset.range z, b * (2 * (spineDown k *
        (spineWeight (z - k) / spineWeight z) * g (z - k))) by
    apply Finset.sum_congr rfl
    intro k _
    ring]
  ring

private theorem exp_le_one_add_twice {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval h₀ (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - 2 * x by linarith)]

/-- A bounded positive potential controls the exponential moment of the accumulated layer cost
on the spine until the perimeter cutoff is reached. -/
theorem spine_exponential_supersolution : ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ V : ℕ → ℝ, (∀ z : ℕ, 1 ≤ z → 1 ≤ V z ∧ V z ≤ 2) ∧
      ∀ z : ℕ, 1 ≤ z → z < m →
        spineStep (fun y => Real.exp (a / √(m : ℝ) * stepCost z y) * V y) z ≤ V z := by
  obtain ⟨B, hB, hcost⟩ := spine_stepCost_mean
  obtain ⟨C, hC, hpot⟩ := spineCostPotential_bounds
  let a := min (1 / 2 : ℝ) (1 / (4 * B * C))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  refine ⟨a, ha, fun m hm => ?_⟩
  let U := spineCostPotential m
  let L := C * √(m : ℝ)
  let rate := a / √(m : ℝ)
  let V (z : ℕ) := 1 + L⁻¹ * U z
  have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr hm₀
  have hL : 0 < L := by dsimp [L]; positivity
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hrateHalf : rate ≤ 1 / 2 := by
    calc
      rate ≤ a := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      _ ≤ _ := min_le_left ..
  have hrateL : 4 * rate * B ≤ L⁻¹ := by
    have hb : a ≤ 1 / (4 * B * C) := min_le_right ..
    have he := (le_div_iff₀ (by positivity : 0 < 4 * B * C)).mp hb
    rw [← mul_one L⁻¹, le_inv_mul_iff₀ hL]
    dsimp [rate, L]
    rw [show C * √(m : ℝ) * (4 * (a / √(m : ℝ)) * B) = a * (4 * B * C) by
      field_simp]
    simpa using he
  have hV (z : ℕ) (hz : 1 ≤ z) : 1 ≤ V z ∧ V z ≤ 2 := by
    obtain ⟨h0, h1⟩ := hpot m z hz
    have hnon : 0 ≤ L⁻¹ * U z := mul_nonneg (inv_nonneg.mpr hL.le) h0
    have hbound : L⁻¹ * U z ≤ 1 := by
      change U z ≤ L at h1
      simpa [hL.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
    exact ⟨by dsimp [V]; linarith, by dsimp [V]; linarith⟩
  refine ⟨V, hV, fun z hz hzm => ?_⟩
  have hpoint (y : ℕ) (hy : 1 ≤ y) :
      Real.exp (rate * stepCost z y) * V y ≤ V y + (4 * rate) * stepCost z y := by
    have hcost₀ := stepCost_nonneg z y
    have hcost₁ := stepCost_le_one z y
    have hx : rate * stepCost z y ≤ 1 / 2 :=
      (by simpa using mul_le_mul_of_nonneg_left hcost₁ hrate.le :
        rate * stepCost z y ≤ rate).trans hrateHalf
    obtain ⟨hV₀, hV₁⟩ := hV y hy
    have hm := mul_le_mul_of_nonneg_right (exp_le_one_add_twice (by positivity) hx)
      (zero_le_one.trans hV₀)
    have hab := mul_le_mul_of_nonneg_left hV₁ (by positivity : 0 ≤ 2 * (rate * stepCost z y))
    nlinarith only [hm, hab]
  have hbell := spineCostPotential_drift m z hz
  rw [ite_eq_left hzm.le] at hbell
  change U z = (z : ℝ)⁻¹ + spineStep U z at hbell
  have hdecomp : spineStep V z = 1 + L⁻¹ * spineStep U z := by
    simpa [V, spineStep_one hz] using spineStep_linear 1 L⁻¹ (fun _ => 1) U z
  calc
    _ ≤ spineStep (fun y => V y + (4 * rate) * stepCost z y) z := spineStep_mono hpoint z
    _ = spineStep V z + (4 * rate) * spineStep (stepCost z) z := by
      simpa only [one_mul] using spineStep_linear 1 (4 * rate) V (stepCost z) z
    _ ≤ 1 + L⁻¹ * spineStep U z + L⁻¹ * (z : ℝ)⁻¹ := by
      rw [hdecomp]
      have hz₀ : 0 ≤ (z : ℝ)⁻¹ := by positivity
      have h := mul_le_mul_of_nonneg_left (hcost z hz) (by positivity : 0 ≤ 4 * rate)
      rw [← mul_assoc] at h
      exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_right hrateL hz₀)) _
    _ = V z := by
      change _ = 1 + L⁻¹ * U z
      rw [hbell]
      ring

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
