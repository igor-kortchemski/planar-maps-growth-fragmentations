/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.SpineKernel
public import PlanarMapsGrowthFragmentations.Weights.Bounds

/-!
# The reciprocal drift and occupation of the perimeter spine

The killed walk mass has an exact finite-sum formula, obtained from the recurrence of the
partition coefficients. Capping the reciprocal spine weight gives a potential for occupation
of a perimeter band.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open K1Weights

private theorem spineDown_eq_qCoeff (k : ℕ) : spineDown k = 12 * qCoeff (k + 1) := by
  rw [spineDown, qCoeff, z_eq_zClosed partitionFunction (Nat.succ_pos k), pow_succ]
  ring

private theorem spineDown_eq_d {k : ℕ} (hk : 1 ≤ k) :
    spineDown k = d (k + 1) / (2 * √3) := by
  rw [spineDown_eq_qCoeff, qCoeff_eq_d (by omega : 2 ≤ k + 1)]
  ring

/-- The probability missing from the untransformed transitions that stay positive,
given by an exact telescoping formula for the downward step weights. -/
theorem spine_killed_mass {z : ℕ} (hz : 1 ≤ z) :
    1 - ((1 / √3) + 2 * ∑ k ∈ Finset.range z, spineDown k) =
      (4 / 3) * (z + 1 : ℝ) * spineDown z := by
  induction z, hz using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one, spineDown_eq_qCoeff 0, qCoeff_one,
      spineDown_eq_qCoeff 1, qCoeff_two]
    have hs : √(3 : ℝ) ≠ 0 := by positivity
    norm_num only [Nat.cast_one]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  | succ z hz ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := dsc (z + 1)
    rw [Nat.cast_succ] at h
    rw [spineDown_eq_d hz] at ih
    rw [spineDown_eq_d (by omega : 1 ≤ z + 1), spineDown_eq_d hz]
    have hs : 0 < √(3 : ℝ) := by positivity
    apply (mul_left_cancel₀ hs.ne' : ∀ {a b : ℝ}, √3 * a = √3 * b → a = b)
    have hscaled := congrArg (fun x : ℝ => √3 * x) ih
    field_simp at hscaled ⊢
    nlinarith

/-- The reciprocal drift is the killed walk mass divided by the spine weight. -/
theorem spine_invWeight_drift {z : ℕ} (hz : 1 ≤ z) :
    (spineWeight z)⁻¹ - spineStep (fun j => (spineWeight j)⁻¹) z =
      ((4 / 3) * (z + 1 : ℝ) * spineDown z) / spineWeight z := by
  rw [spineStep_invWeight hz, inv_eq_one_div, ← sub_div, spine_killed_mass hz]

private theorem spineWeight_eq_q_mul_f {z : ℕ} (hz : 1 ≤ z) :
    spineWeight z = qCoeff z * cycleWeight z := by
  rw [spineWeight, qCoeff, ← z_eq_zClosed partitionFunction hz, cycleWeight]
  have hZ := (Z_pos partitionFunction hz).ne'
  field_simp

private theorem spineWeight_eq_e {z : ℕ} (hz : 1 ≤ z) :
    spineWeight z = (√6 / (3 * √Real.pi)) * (z * e z / (24 * √3)) := by
  rw [spineWeight_eq_q_mul_f hz, cycleWeight_eq_sqrt partitionFunction hz, ← uCoeff_eq_e hz,
    uCoeff]
  ring

/-- The reciprocal drift is bounded below by a positive constant times the
inverse square of the perimeter. -/
theorem spine_invWeight_drift_ge :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℕ, 1 ≤ z →
      d / (z : ℝ) ^ 2 ≤
        (spineWeight z)⁻¹ - spineStep (fun j => (spineWeight j)⁻¹) z := by
  let κ : ℝ := √6 / (3 * √Real.pi)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨12 / κ, by positivity, fun z hz => ?_⟩
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have he := (e_pos z).ne'
  have hs : √(3 : ℝ) ≠ 0 := by positivity
  have hv := volumeWeight_pos (by omega : 1 ≤ z + 1)
  have hq := qCoeff_volume_eq_e (by omega : 1 ≤ z + 1)
  have heq : spineDown z = e (z + 1) / (2 * √3 * volumeWeight (z + 1)) := by
    rw [spineDown_eq_qCoeff, eq_div_iff (by positivity : 2 * √3 * volumeWeight (z + 1) ≠ 0)]
    calc
      _ = 24 * √3 * (qCoeff (z + 1) * volumeWeight (z + 1)) := by ring
      _ = _ := by rw [hq]; field_simp
  have hrec : e (z + 1) * (2 * ((z : ℝ) + 1)) = e z * (2 * z + 1) := by
    simpa only [Nat.cast_succ] using esc z
  have hvg : volumeWeight (z + 1) = ((2 * (z : ℝ) - 1) * (2 * z + 1)) / 3 := by
    rw [volumeWeight, ite_eq_right (by omega : z + 1 ≠ 1), Nat.cast_succ]
    ring
  have hd : (spineWeight z)⁻¹ - spineStep (fun j => (spineWeight j)⁻¹) z =
      24 / (κ * z * (2 * z - 1)) := by
    rw [spine_invWeight_drift hz, heq, spineWeight_eq_e hz]
    change _ / (κ * _) = _
    have hz0 : (z : ℝ) ≠ 0 := by positivity
    have hz1 : (2 * (z : ℝ) - 1) ≠ 0 := by linarith
    have hnext : e (z + 1) = e z * (2 * z + 1) / (2 * ((z : ℝ) + 1)) :=
      (eq_div_iff (by positivity)).mpr hrec
    have hz2 : (2 * (z : ℝ) + 1) ≠ 0 := by positivity
    rw [hnext, hvg]
    field_simp [hκ.ne', he, hs, hz0, hz1, hz2]
    norm_num
  have hz1 : 0 < 2 * (z : ℝ) - 1 := by linarith
  rw [hd, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hκ.le (show 0 ≤ (z : ℝ) by positivity)]

/-- The spine weight is uniformly comparable to the square root of the perimeter. -/
theorem spineWeight_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℕ, 1 ≤ z →
      c * √(z : ℝ) ≤ spineWeight z ∧ spineWeight z ≤ C * √(z : ℝ) := by
  obtain ⟨a, ha, A, hA, hZ⟩ := Z_bounds partitionFunction
  let b := √6 / (18 * √Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  let B := √6 / √Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨a * b, A * B, mul_pos ha hb, mul_pos hA hB, fun z hz => ?_⟩
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hq : a * (z : ℝ) ^ (-(5 / 2) : ℝ) ≤ qCoeff z := by
    rw [qCoeff, ← z_eq_zClosed partitionFunction hz, le_div_iff₀ (by positivity)]
    exact (by ring : a * (z : ℝ) ^ (-(5 / 2) : ℝ) * 12 ^ z =
      a * 12 ^ z * (z : ℝ) ^ (-(5 / 2) : ℝ)).le.trans (hZ z hz).1
  have hq' : qCoeff z ≤ A * (z : ℝ) ^ (-(5 / 2) : ℝ) := by
    rw [qCoeff, ← z_eq_zClosed partitionFunction hz, div_le_iff₀ (by positivity)]
    exact (hZ z hz).2.trans_eq (by ring)
  have he : √(z : ℝ) = (z : ℝ) ^ (-(5 / 2) : ℝ) * (z : ℝ) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (z : ℝ) 3, ← Real.rpow_add hz']
    norm_num
  have hq0 : 0 ≤ qCoeff z := by
    rw [qCoeff, ← z_eq_zClosed partitionFunction hz]
    exact div_nonneg (Z_pos partitionFunction hz).le (by positivity)
  have hf0 : 0 ≤ cycleWeight z := div_nonneg (C_pos hz).le (Z_pos partitionFunction hz).le
  rw [spineWeight_eq_q_mul_f hz, he]
  constructor
  · calc
      _ = (a * (z : ℝ) ^ (-(5 / 2) : ℝ)) * (b * (z : ℝ) ^ 3) := by ring
      _ ≤ _ := mul_le_mul hq (cycleWeight_comparison partitionFunction hz).1
        (by positivity) hq0
  · calc
      _ ≤ (A * (z : ℝ) ^ (-(5 / 2) : ℝ)) * (B * (z : ℝ) ^ 3) :=
        mul_le_mul hq' (cycleWeight_comparison partitionFunction hz).2 hf0 (by positivity)
      _ = _ := by ring

/-- The spine operator preserves pointwise inequalities on positive perimeters. -/
theorem spineStep_mono {f g : ℕ → ℝ} (h : ∀ z, 1 ≤ z → f z ≤ g z) (z : ℕ) :
    spineStep f z ≤ spineStep g z := by
  unfold spineStep
  have hz : 0 ≤ spineWeight z := by
    cases z with
    | zero => simp [spineWeight, C]
    | succ z => exact (spineWeight_pos (Nat.succ_pos z)).le
  apply add_le_add
  · have hs := (spineWeight_pos (Nat.succ_pos z)).le
    exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_pos z)) (by positivity)
  · apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hj : 1 ≤ z - k := by omega
    have hs := (spineWeight_pos hj).le
    have hd := spineDown_nonneg k
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h _ hj) (by positivity)) (by norm_num)

private theorem spineStep_const {z : ℕ} (hz : 1 ≤ z) (b : ℝ) :
    spineStep (fun _ => b) z = b := by
  have h : spineStep (fun _ => b) z = spineStep (fun _ => 1) z * b := by
    simp only [spineStep, mul_one, add_mul, Finset.sum_mul, mul_assoc]
  rw [h, spineStep_one hz, one_mul]

/-- A capped reciprocal is a superharmonic potential. On states where the cap does
not bind, its drift is at least the full reciprocal drift. -/
theorem spine_capped_drift {z : ℕ} (hz : 1 ≤ z) (b : ℝ) :
    let V := fun j => min b (spineWeight j)⁻¹
    0 ≤ V z - spineStep V z ∧ ((spineWeight z)⁻¹ ≤ b →
      ((4 / 3) * (z + 1 : ℝ) * spineDown z) / spineWeight z ≤ V z - spineStep V z) := by
  let V := fun j => min b (spineWeight j)⁻¹
  have hb : spineStep V z ≤ b :=
    (spineStep_mono (fun j _ => min_le_left b (spineWeight j)⁻¹) z).trans_eq
      (spineStep_const hz b)
  have hv : spineStep V z ≤ spineStep (fun j => (spineWeight j)⁻¹) z :=
    spineStep_mono (fun j _ => min_le_right b (spineWeight j)⁻¹) z
  have hnon : 0 ≤ ((4 / 3) * (z + 1 : ℝ) * spineDown z) / spineWeight z := by
    have := spineDown_nonneg z
    have := (spineWeight_pos hz).le
    positivity
  have h := spine_invWeight_drift hz
  change 0 ≤ min b (spineWeight z)⁻¹ - spineStep V z ∧ _
  refine ⟨sub_nonneg.mpr (le_min hb (hv.trans (by linarith))), fun hc => ?_⟩
  change _ ≤ min b (spineWeight z)⁻¹ - spineStep V z
  rw [min_eq_right hc]
  linarith

/-- Expected cumulative reward over the first `n` steps of the perimeter spine,
defined by iteration of its one-step transition operator. -/
noncomputable def spineReward (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun z => r z + spineStep (spineReward r n) z

/-- A nonnegative potential with drift at least the reward bounds cumulative reward
at each finite horizon. -/
theorem spineReward_le_of_drift (r V : ℕ → ℝ)
    (hV : ∀ z, 1 ≤ z → 0 ≤ V z)
    (hdrift : ∀ z, 1 ≤ z → r z ≤ V z - spineStep V z) (n z : ℕ) (hz : 1 ≤ z) :
    spineReward r n z ≤ V z := by
  induction n generalizing z with
  | zero => exact hV z hz
  | succ n ih =>
    calc
      spineReward r (n + 1) z = r z + spineStep (spineReward r n) z := rfl
      _ ≤ r z + spineStep V z := add_le_add_right (spineStep_mono ih z) _
      _ ≤ V z := by linarith [hdrift z hz]

private theorem spineStep_smul (c : ℝ) (r : ℕ → ℝ) (z : ℕ) :
    spineStep (fun j => c * r j) z = c * spineStep r z := by
  simp only [spineStep, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

private theorem spineReward_smul (c : ℝ) (r : ℕ → ℝ) (n z : ℕ) :
    spineReward (fun j => c * r j) n z = c * spineReward r n z := by
  induction n generalizing z with
  | zero => simp [spineReward]
  | succ n ih =>
    simp only [spineReward, funext ih, spineStep_smul, mul_add]

/-- At every finite horizon the expected number of visits to a perimeter band
`[a, 2a)` is at most a constant times `a * √a`, uniformly over the starting perimeter. -/
theorem spineReward_band_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a n z : ℕ, 1 ≤ a → 1 ≤ z →
      spineReward (fun j => if a ≤ j ∧ j < 2 * a then 1 else 0) n z ≤
        C * a * √(a : ℝ) := by
  obtain ⟨d, hd, hdrift⟩ := spine_invWeight_drift_ge
  obtain ⟨c, _, hc, _, hweight⟩ := spineWeight_comparison
  refine ⟨4 / (c * d), by positivity, fun a n z ha hz => ?_⟩
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let I : ℕ → ℝ := fun j => if a ≤ j ∧ j < 2 * a then 1 else 0
  let b := 1 / (c * √(a : ℝ))
  let s := 4 * (a : ℝ) ^ 2 / d
  let V := fun j => min b (spineWeight j)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hV (j : ℕ) (hj : 1 ≤ j) : 0 ≤ V j :=
    le_min hb.le (inv_nonneg.mpr (spineWeight_pos hj).le)
  have hdr (j : ℕ) (hj : 1 ≤ j) : s⁻¹ * I j ≤ V j - spineStep V j := by
    obtain ⟨h0, h1⟩ := spine_capped_drift hj b
    change 0 ≤ V j - spineStep V j at h0
    by_cases hband : a ≤ j ∧ j < 2 * a
    · have hja : (a : ℝ) ≤ j := by exact_mod_cast hband.1
      have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
      have hj2 : (j : ℝ) ≤ 2 * a := by
        exact_mod_cast hband.2.le
      have hbnd : (spineWeight j)⁻¹ ≤ b := by
        change _ ≤ 1 / (c * √(a : ℝ))
        rw [one_div]
        apply inv_anti₀ (by positivity)
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hja) hc.le).trans (hweight j hj).1
      have h := h1 hbnd
      rw [← spine_invWeight_drift hj] at h
      calc
        s⁻¹ * I j = d / (4 * (a : ℝ) ^ 2) := by simp [I, hband, s, inv_div]
        _ ≤ d / (j : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_left hd.le (by positivity)
          nlinarith [sq_nonneg ((j : ℝ) - 2 * a),
            mul_nonneg (sub_nonneg.mpr hj2) (show 0 ≤ (j : ℝ) + 2 * a by positivity)]
        _ ≤ _ := (hdrift j hj).trans h
    · simpa only [I, ite_eq_right hband, mul_zero] using h0
  have h := spineReward_le_of_drift (fun j => s⁻¹ * I j) V hV hdr n z hz
  rw [spineReward_smul, ← div_eq_inv_mul, div_le_iff₀ hs] at h
  change spineReward I n z ≤ _
  calc
    _ ≤ V z * s := h
    _ ≤ b * s := by gcongr; exact min_le_left _ _
    _ = _ := by
      have hsq := Real.sq_sqrt ha'.le
      have hsqrt : √(a : ℝ) ≠ 0 := by positivity
      dsimp [b, s]
      field_simp
      nlinarith

private theorem spineStep_add (r s : ℕ → ℝ) (z : ℕ) :
    spineStep (fun j => r j + s j) z = spineStep r z + spineStep s z := by
  simp only [spineStep, mul_add, Finset.sum_add_distrib]
  abel

theorem spineReward_add (r s : ℕ → ℝ) (n z : ℕ) :
    spineReward (fun j => r j + s j) n z = spineReward r n z + spineReward s n z := by
  induction n generalizing z with
  | zero => simp [spineReward]
  | succ n ih =>
    simp only [spineReward, funext ih, spineStep_add]
    abel

theorem spineReward_mono {r s : ℕ → ℝ} (h : ∀ j, 1 ≤ j → r j ≤ s j)
    (n z : ℕ) (hz : 1 ≤ z) : spineReward r n z ≤ spineReward s n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_le_add (h z hz) (spineStep_mono ih z)

/-- Uniform finite-horizon bounds on the number of visits below a perimeter cutoff and
the sum of reciprocal perimeters on those visits. These also bound the corresponding
rewards up to the first hit of the cutoff. -/
theorem spineReward_below_le :
    ∃ C : ℝ, 0 < C ∧ ∀ m n z : ℕ, 1 ≤ z →
      spineReward (fun j => if j ≤ m then 1 else 0) n z ≤ C * m * √(m : ℝ) ∧
      spineReward (fun j => if j ≤ m then (j : ℝ)⁻¹ else 0) n z ≤ C * √(m : ℝ) := by
  obtain ⟨B, hB, hband⟩ := spineReward_band_le
  refine ⟨4 * B, by positivity, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n z hz
    by_cases hm : m = 0
    · subst m
      have hzero : spineReward (fun _ => 0) n z = 0 := by
        simpa using spineReward_smul 0 (fun _ => 1) n z
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      constructor <;>
        exact (spineReward_mono (s := fun _ => 0)
          (fun j hj => by simp [show ¬ j ≤ 0 by omega]) n z hz).trans_eq hzero
    let a := m / 2 + 1
    have ha : 1 ≤ a := by dsimp [a]; omega
    have ham : a ≤ m := by dsimp [a]; omega
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hm' : 0 ≤ (m : ℝ) := by positivity
    have hhalf : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by
      exact_mod_cast (show m / 2 * 2 ≤ m by omega)
    have hsmall : √((m / 2 : ℕ) : ℝ) ≤ (3 / 4) * √(m : ℝ) := by
      have hs := Real.sq_sqrt hm'
      have hs' := Real.sq_sqrt (Nat.cast_nonneg (m / 2) : (0 : ℝ) ≤ (m / 2 : ℕ))
      have ht : 0 ≤ (3 / 4 : ℝ) * √(m : ℝ) := by positivity
      by_contra! h
      have hpos := mul_pos (sub_pos.mpr h) (show 0 <
        √((m / 2 : ℕ) : ℝ) + 3 / 4 * √(m : ℝ) by linarith)
      nlinarith
    have haM : (a : ℝ) ≤ m := by exact_mod_cast ham
    have hsqrt := Real.sqrt_le_sqrt haM
    let I : ℕ → ℝ := fun j => if a ≤ j ∧ j < 2 * a then 1 else 0
    have hI : spineReward I n z ≤ B * a * √(a : ℝ) := hband a n z ha hz
    obtain ⟨hl, hv⟩ := ih (m / 2) (by omega) n z hz
    constructor
    · calc
        _ ≤ spineReward (fun j => (if j ≤ m / 2 then 1 else 0) + I j) n z := by
          apply spineReward_mono _ n z hz
          intro j _
          by_cases h : j ≤ m / 2
          · have hnot : ¬(a ≤ j ∧ j < 2 * a) := by dsimp [a]; omega
            simp [I, h, hnot, show j ≤ m by omega]
          · by_cases h' : j ≤ m
            · have hyes : a ≤ j ∧ j < 2 * a := by dsimp [a]; omega
              simp [I, h, h', hyes]
            · simp [I, h, h']; split <;> norm_num
        _ ≤ 4 * B * ((m / 2 : ℕ) : ℝ) * √((m / 2 : ℕ) : ℝ) +
            B * a * √(a : ℝ) := by
          rw [spineReward_add]
          exact add_le_add hl hI
        _ ≤ _ := by
          have hh := Real.sqrt_le_sqrt (show ((m / 2 : ℕ) : ℝ) ≤ m by linarith)
          have h₁ : 4 * B * ((m / 2 : ℕ) : ℝ) * √((m / 2 : ℕ) : ℝ) ≤
              2 * B * m * √(m : ℝ) := by
            rw [show 4 * B * ((m / 2 : ℕ) : ℝ) =
              (2 * B) * (((m / 2 : ℕ) : ℝ) * 2) by ring]
            gcongr
          have h₂ : B * a * √(a : ℝ) ≤ B * m * √(m : ℝ) := by gcongr
          linarith [show 0 ≤ B * (m : ℝ) * √(m : ℝ) by positivity]
    · calc
        _ ≤ spineReward (fun j =>
            (if j ≤ m / 2 then (j : ℝ)⁻¹ else 0) + (a : ℝ)⁻¹ * I j) n z := by
          apply spineReward_mono _ n z hz
          intro j hj
          by_cases h : j ≤ m / 2
          · have hnot : ¬(a ≤ j ∧ j < 2 * a) := by dsimp [a]; omega
            simp [I, h, hnot, show j ≤ m by omega]
          · by_cases h' : j ≤ m
            · have hyes : a ≤ j ∧ j < 2 * a := by dsimp [a]; omega
              simp only [I, ite_eq_right h, ite_eq_left h', ite_eq_left hyes, mul_one, zero_add]
              exact inv_anti₀ ha' (by exact_mod_cast hyes.1)
            · simp [I, h, h']; split <;> positivity
        _ ≤ 4 * B * √((m / 2 : ℕ) : ℝ) + (a : ℝ)⁻¹ * (B * a * √(a : ℝ)) := by
          rw [spineReward_add, spineReward_smul]
          exact add_le_add hv (mul_le_mul_of_nonneg_left hI (by positivity))
        _ ≤ _ := by
          rw [show (a : ℝ)⁻¹ * (B * a * √(a : ℝ)) = B * √(a : ℝ) by field_simp]
          nlinarith [mul_le_mul_of_nonneg_left hsmall hB.le,
            mul_le_mul_of_nonneg_left hsqrt hB.le]

/-- The expected cycle weight of the finite side hole from one spine step. -/
noncomputable def spineSideMean (z : ℕ) : ℝ :=
  ∑ k ∈ Finset.range z,
    2 * spineDown k * (spineWeight (z - k) / spineWeight z) * cycleWeight (k + 1)

private theorem spineWeight_succ_ge {z : ℕ} (hz : 1 ≤ z) :
    spineWeight z ≤ spineWeight (z + 1) := by
  let κ : ℝ := √6 / (3 * √Real.pi)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have he := esc z
  rw [spineWeight_eq_e hz, spineWeight_eq_e (Nat.succ_pos z)]
  apply mul_le_mul_of_nonneg_left _ hκ
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := (e_pos z).le
  push_cast at he ⊢
  nlinarith

private theorem spineWeight_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    spineWeight a ≤ spineWeight b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact ih.trans (spineWeight_succ_ge (ha.trans hb))

/-- The conditional mean of the side weight is at most a constant times `z * √z`
when the marked perimeter is `z`. -/
theorem spineSideMean_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 1 ≤ z → spineSideMean z ≤ C * z * √(z : ℝ) := by
  obtain ⟨_, C, _, hC, hbound⟩ := spineWeight_comparison
  refine ⟨24 * C, by positivity, fun z hz => ?_⟩
  have hw := spineWeight_pos hz
  calc
    spineSideMean z ≤ ∑ _k ∈ Finset.range z, 24 * spineWeight z := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hleft : 1 ≤ k + 1 := Nat.succ_pos k
      have hright : 1 ≤ z - k := by omega
      have hratio : spineWeight (z - k) / spineWeight z ≤ 1 :=
        (div_le_one hw).mpr (spineWeight_le_of_le hright (by omega))
      have hratio0 : 0 ≤ spineWeight (z - k) / spineWeight z :=
        div_nonneg (spineWeight_pos hright).le hw.le
      calc
        _ = 24 * spineWeight (k + 1) * (spineWeight (z - k) / spineWeight z) := by
          rw [spineDown_eq_qCoeff, spineWeight_eq_q_mul_f hleft]
          ring
        _ ≤ 24 * spineWeight z * 1 := by
          apply mul_le_mul _ hratio hratio0 (by positivity)
          exact mul_le_mul_of_nonneg_left (spineWeight_le_of_le hleft (by omega)) (by norm_num)
        _ = _ := mul_one _
    _ = 24 * z * spineWeight z := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by
      calc
        _ ≤ 24 * z * (C * √(z : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbound z hz).2 (by positivity)
        _ = _ := by ring

/-- The cumulative side weight below the cutoff is bounded by a constant times its cube
at any finite horizon, uniformly over positive starting perimeters. -/
theorem spineReward_side_le :
    ∃ C : ℝ, 0 < C ∧ ∀ m n z : ℕ, 1 ≤ z →
      spineReward (fun j => if j ≤ m then spineSideMean j else 0) n z ≤ C * (m : ℝ) ^ 3 := by
  obtain ⟨A, hA, hside⟩ := spineSideMean_le
  obtain ⟨B, hB, hbelow⟩ := spineReward_below_le
  refine ⟨A * B, by positivity, fun m n z hz => ?_⟩
  let I : ℕ → ℝ := fun j => if j ≤ m then 1 else 0
  calc
    _ ≤ spineReward (fun j => (A * (m : ℝ) * √(m : ℝ)) * I j) n z := by
      apply spineReward_mono _ n z hz
      intro j hj
      by_cases h : j ≤ m
      · simp only [I, ite_eq_left h, mul_one]
        exact (hside j hj).trans (by
          have hr : (j : ℝ) ≤ m := by exact_mod_cast h
          gcongr)
      · simp [I, h]
    _ ≤ (A * (m : ℝ) * √(m : ℝ)) * (B * (m : ℝ) * √(m : ℝ)) := by
      rw [spineReward_smul]
      exact mul_le_mul_of_nonneg_left (hbelow m n z hz).1 (by positivity)
    _ = A * B * (m : ℝ) ^ 2 * (√(m : ℝ)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]; ring

end Lemma25Node
end PlanarMapsGrowthFragmentations
