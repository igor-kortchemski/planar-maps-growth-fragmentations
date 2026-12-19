/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTailBarrier
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Increments in the small-perimeter peeling kernel

The one-step Lyapunov increment is controlled by the parent perimeter times the smaller
child perimeter. This gives a truncated second moment of order the square root of the parent
perimeter after factoring out the scale of the increment.
-/

@[expose] public section

open scoped Real
open Finset

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open K1Weights HeightTail

/-- The nonnegative contribution of one hole to the Lyapunov function. -/
noncomputable def potential (m z : ℕ) : ℝ :=
  volumeWeight z / (m : ℝ) ^ 2 + driftWeight z / ((m : ℝ) ^ 2 * √(m : ℝ))

/-- The change in the additive potential at an ordered peeling outcome. -/
noncomputable def increment (m z : ℕ) (l : List ℕ) : ℝ :=
  (l.map (potential m)).sum - potential m z

/-- The smaller perimeter in a split, and one for the creation and closing outcomes. -/
def smallerChild : List ℕ → ℕ
  | [p, q] => min p q
  | _ => 1

/-- The list of outcomes of positive weight in the perimeter kernel. -/
def Possible (z : ℕ) (l : List ℕ) : Prop :=
  l = [z + 1] ∨ (∃ k < z, l = [k + 1, z - k]) ∨ (z = 2 ∧ l = [])

theorem smallerChild_bounds {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l) :
    1 ≤ smallerChild l ∧ smallerChild l ≤ z := by
  rcases hl with rfl | ⟨k, hk, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨le_rfl, hz⟩
  · simp only [smallerChild, le_min_iff]
    exact ⟨⟨by omega, by omega⟩, (min_le_left _ _).trans (by omega)⟩
  · simp [smallerChild]

theorem potential_nonneg {m z : ℕ} (hz : 1 ≤ z) : 0 ≤ potential m z := by
  have hg := (volumeWeight_pos hz).le
  unfold potential driftWeight
  positivity

private noncomputable def volumePolynomial (x : ℝ) : ℝ := (2 * x - 3) * (2 * x - 1) / 3

private lemma abs_volumeWeight_sub_polynomial {z : ℕ} (hz : 1 ≤ z) :
    |volumeWeight z - volumePolynomial z| ≤ 4 := by
  by_cases h : z = 1
  · subst z
    have hs : 1 ≤ √(3 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
    have hdiv : 2 / √(3 : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hdiv₀ : 0 ≤ 2 / √(3 : ℝ) := by positivity
    norm_num [volumeWeight, volumePolynomial]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [volumeWeight, volumePolynomial, h]

private lemma volume_difference {q z : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (hqz : q ≤ z + 1) :
    |volumeWeight q - volumeWeight z| ≤ 24 * z * (1 + |(q : ℝ) - z|) := by
  have hqz' : (q : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast hqz
  have hz' : 1 ≤ (z : ℝ) := by exact_mod_cast hz
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hp : |volumePolynomial q - volumePolynomial z| ≤
      12 * (z : ℝ) * |(q : ℝ) - z| := by
    rw [show volumePolynomial q - volumePolynomial z =
        (4 * ((q : ℝ) + z) - 8) / 3 * ((q : ℝ) - z) by unfold volumePolynomial; ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ (4 * ((q : ℝ) + z) - 8) / 3)]
    gcongr
    linarith
  calc
    _ = |(volumeWeight q - volumePolynomial q) +
        ((volumePolynomial q - volumePolynomial z) - (volumeWeight z - volumePolynomial z))| :=
      by congr 1; ring
    _ ≤ |volumeWeight q - volumePolynomial q| +
        (|volumePolynomial q - volumePolynomial z| + |volumeWeight z - volumePolynomial z|) := by
      apply (abs_add_le ..).trans
      gcongr
      simpa [abs_sub_comm] using abs_sub_le (volumePolynomial q - volumePolynomial z) 0
        (volumeWeight z - volumePolynomial z)
    _ ≤ 4 + (12 * (z : ℝ) * |(q : ℝ) - z| + 4) :=
      add_le_add (abs_volumeWeight_sub_polynomial hq)
        (add_le_add hp (abs_volumeWeight_sub_polynomial hz))
    _ ≤ _ := by nlinarith [abs_nonneg ((q : ℝ) - z)]

private lemma sqrt_difference {q z : ℕ} (hz : 1 ≤ z) :
    |√(q : ℝ) - √(z : ℝ)| ≤ |(q : ℝ) - z| / √(z : ℝ) := by
  have hs : 0 < √(z : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hz)
  have he : (√(q : ℝ) - √(z : ℝ)) * (√(q : ℝ) + √(z : ℝ)) = (q : ℝ) - z := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      Real.sq_sqrt (Nat.cast_nonneg z : (0 : ℝ) ≤ z)]
  apply (le_div_iff₀ hs).mpr
  calc
    _ ≤ |√(q : ℝ) - √(z : ℝ)| * (√(q : ℝ) + √(z : ℝ)) := by
      gcongr
      linarith [Real.sqrt_nonneg (q : ℝ)]
    _ = _ := by rw [← abs_of_nonneg (show 0 ≤ √(q : ℝ) + √(z : ℝ) by positivity),
      ← abs_mul, he]

private lemma product_difference {z q : ℕ} {a b L M : ℝ}
    (hq : 1 ≤ q) (hz : 1 ≤ z) (hqz : q ≤ z + 1)
    (hL : 0 ≤ L) (ha : |a - b| ≤ L * |(q : ℝ) - z|) (hb : |b| ≤ M) :
    |a * volumeWeight q - b * volumeWeight z| ≤
      (12 * z * L + 24 * M) * z * (1 + |(q : ℝ) - z|) := by
  have hz₀ : 0 ≤ (z : ℝ) := by positivity
  have hq₀ : (q : ℝ) ≤ 2 * z := by
    have h1 : (q : ℝ) ≤ z + 1 := by exact_mod_cast hqz
    have h2 : (1 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hg := volumeWeight_comparison hq
  have hgq : |volumeWeight q| ≤ 12 * (z : ℝ) ^ 2 := by
    rw [abs_of_nonneg (volumeWeight_pos hq).le]
    exact hg.2.trans (by nlinarith [sq_nonneg ((q : ℝ) - 2 * z)])
  calc
    _ = |(a - b) * volumeWeight q + b * (volumeWeight q - volumeWeight z)| := by
      congr 1
      ring
    _ ≤ |a - b| * |volumeWeight q| + |b| * |volumeWeight q - volumeWeight z| := by
      simpa only [abs_mul] using abs_add_le ((a - b) * volumeWeight q)
        (b * (volumeWeight q - volumeWeight z))
    _ ≤ (L * |(q : ℝ) - z|) * (12 * (z : ℝ) ^ 2) +
        M * (24 * z * (1 + |(q : ℝ) - z|)) :=
      add_le_add (mul_le_mul ha hgq (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hb (volume_difference hq hz hqz) (abs_nonneg _) ((abs_nonneg _).trans hb))
    _ ≤ _ := by
      nlinarith only [mul_nonneg (show 0 ≤ (12 * (z : ℝ) ^ 2) by positivity) hL]

private lemma drift_difference {q z : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (hqz : q ≤ z + 1) :
    |driftWeight q - driftWeight z| ≤ 36 * z * √(z : ℝ) * (1 + |(q : ℝ) - z|) := by
  have hs : 0 < √(z : ℝ) := by positivity
  have hh := product_difference hq hz hqz (a := √(q : ℝ)) (b := √(z : ℝ))
    (L := (√(z : ℝ))⁻¹) (M := √(z : ℝ)) (by positivity)
    (by simpa only [div_eq_mul_inv, mul_comm] using sqrt_difference (q := q) hz)
    (abs_of_nonneg hs.le).le
  have hZ : (z : ℝ) * (√(z : ℝ))⁻¹ = √(z : ℝ) := by
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hs.ne').mpr (by simp [← pow_two])
  change |√(q : ℝ) * volumeWeight q - √(z : ℝ) * volumeWeight z| ≤ _
  refine hh.trans_eq ?_
  rw [mul_assoc (12 : ℝ), hZ]
  ring

private noncomputable def κ : ℝ := √6 / (3 * √Real.pi)

private lemma κ_pos : 0 < κ := by unfold κ; positivity

private lemma cycle_difference {q z : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (hqz : q ≤ z + 1) :
    |cycleWeight q - cycleWeight z| ≤ 36 * κ * (z : ℝ) ^ 2 * (1 + |(q : ℝ) - z|) := by
  rw [cycleWeight_eq_sqrt partitionFunction hq, cycleWeight_eq_sqrt partitionFunction hz]
  change |κ * (q * volumeWeight q) - κ * (z * volumeWeight z)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg κ_pos.le]
  have hh := product_difference hq hz hqz (a := (q : ℝ)) (b := (z : ℝ)) (L := 1) (M := z)
    (by norm_num) (by simp) (abs_of_nonneg (Nat.cast_nonneg z)).le
  calc
    _ ≤ κ * ((12 * (z : ℝ) * 1 + 24 * z) * z * (1 + |(q : ℝ) - z|)) :=
      mul_le_mul_of_nonneg_left hh κ_pos.le
    _ = _ := by ring

private lemma list_difference {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l)
    (w : ℕ → ℝ) {H : ℝ}
    (hlocal : ∀ q : ℕ, 1 ≤ q → q ≤ z + 1 →
      |w q - w z| ≤ H * (1 + |(q : ℝ) - z|))
    (hsmall : ∀ q : ℕ, 1 ≤ q → q ≤ z → |w q| ≤ H * q) :
    |(l.map w).sum - w z| ≤ 2 * H * smallerChild l := by
  rcases hl with rfl | ⟨k, hk, rfl⟩ | ⟨rfl, rfl⟩
  · have hh := hlocal (z + 1) (by omega) le_rfl
    simp only [smallerChild, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_one, mul_one]
    rw [Nat.cast_succ, show (z : ℝ) + 1 - z = 1 by ring, abs_one] at hh
    linarith
  · let a := min (k + 1) (z - k)
    let b := max (k + 1) (z - k)
    have ha : 1 ≤ a := le_min (by omega) (by omega)
    have ha' : a ≤ z := (min_le_left _ _).trans (by omega)
    have hb : 1 ≤ b := (by omega : 1 ≤ k + 1).trans (le_max_left _ _)
    have hb' : b ≤ z := max_le (by omega) (by omega)
    have hab : a + b = z + 1 := (min_add_max _ _).trans (by omega)
    have hbz : (b : ℝ) - z ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hb')
    have hab' : (a : ℝ) + b = z + 1 := by exact_mod_cast hab
    have hs : w (k + 1) + w (z - k) = w b + w a := by
      by_cases h : k + 1 ≤ z - k
      · simp [a, b, min_eq_left h, max_eq_right h, add_comm]
      · have h' : z - k ≤ k + 1 := by omega
        simp [a, b, min_eq_right h', max_eq_left h']
    change |w (k + 1) + (w (z - k) + 0) - w z| ≤ 2 * H * a
    rw [add_zero, hs, show w b + w a - w z = w b - w z + w a by ring]
    have h₁ := hlocal b hb (by omega)
    rw [abs_of_nonpos hbz] at h₁
    have hh : (1 : ℝ) + -((b : ℝ) - z) = a := by linarith
    rw [hh] at h₁
    linarith [abs_add_le (w b - w z) (w a), hsmall a ha ha']
  · simpa [smallerChild, abs_neg, mul_comm] using hsmall 2 hz le_rfl

private lemma volume_list_difference {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l) :
    |(l.map volumeWeight).sum - volumeWeight z| ≤ 48 * z * smallerChild l := by
  refine (list_difference hz hl volumeWeight (H := 24 * z) (fun _ hq hqz =>
    volume_difference hq hz hqz) ?_).trans_eq (by ring)
  intro q hq hqz
  rw [abs_of_nonneg (volumeWeight_pos hq).le]
  have hqz' : (q : ℝ) ≤ z := by exact_mod_cast hqz
  have hh := mul_le_mul_of_nonneg_right hqz' (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hh' : 0 ≤ (z : ℝ) * q := by positivity
  exact (volumeWeight_comparison hq).2.trans (by nlinarith only [hh, hh'])

private lemma drift_list_difference {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l) :
    |(l.map driftWeight).sum - driftWeight z| ≤ 72 * z * √(z : ℝ) * smallerChild l := by
  refine (list_difference hz hl driftWeight (H := 36 * z * √(z : ℝ)) (fun _ hq hqz =>
    drift_difference hq hz hqz) ?_).trans_eq (by ring)
  intro q hq hqz
  have hqz' : (q : ℝ) ≤ z := by exact_mod_cast hqz
  have hqg := (volumeWeight_pos hq).le
  unfold driftWeight
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ √(z : ℝ) * (3 * ((z : ℝ) * q)) := by
      gcongr
      exact (volumeWeight_comparison hq).2.trans (by
        nlinarith [mul_le_mul_of_nonneg_right hqz' (show 0 ≤ (q : ℝ) by positivity)])
    _ ≤ _ := by
      have hh : 0 ≤ (z : ℝ) * √(z : ℝ) * q := by positivity
      nlinarith only [hh]

/-- A bound for the relative change of the cubic weight in the ordinary peeling kernel. -/
theorem relativeCycle_abs_le {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l) :
    |(l.map cycleWeight).sum / cycleWeight z - 1| ≤ 432 * smallerChild l / (z : ℝ) := by
  have hf : 0 < cycleWeight z := div_pos (C_pos hz) (Z_pos partitionFunction hz)
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have h := list_difference hz hl cycleWeight (H := 36 * κ * (z : ℝ) ^ 2)
    (fun _ hq hqz => cycle_difference hq hz hqz)
  have hbound : |(l.map cycleWeight).sum - cycleWeight z| ≤
      72 * κ * (z : ℝ) ^ 2 * smallerChild l := by
    refine (h ?_).trans_eq (by ring)
    intro q hq hqz
    have hg := (volumeWeight_pos hq).le
    have hqz' : (q : ℝ) ≤ z := by exact_mod_cast hqz
    rw [cycleWeight_eq_sqrt partitionFunction hq]
    change |κ * (q * volumeWeight q)| ≤ _
    rw [abs_of_nonneg (by have := κ_pos; positivity)]
    calc
      _ ≤ κ * (q * (3 * (z : ℝ) ^ 2)) := by
        have := κ_pos
        gcongr
        exact (volumeWeight_comparison hq).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqz' 2) (by norm_num))
      _ ≤ _ := by
        have := κ_pos
        have hn : 0 ≤ κ * q * (z : ℝ) ^ 2 := by positivity
        nlinarith only [hn]
  rw [show (l.map cycleWeight).sum / cycleWeight z - 1 =
      ((l.map cycleWeight).sum - cycleWeight z) / cycleWeight z by field_simp,
    abs_div, abs_of_nonneg hf.le]
  have hlo : κ / 6 * (z : ℝ) ^ 3 ≤ cycleWeight z := by
    have h := (cycleWeight_comparison partitionFunction hz).1
    unfold κ
    convert h using 1
    ring
  calc
    _ ≤ (72 * κ * (z : ℝ) ^ 2 * smallerChild l) / (κ / 6 * (z : ℝ) ^ 3) :=
      div_le_div₀ (by have := κ_pos; positivity) hbound (by have := κ_pos; positivity) hlo
    _ = _ := by field_simp [κ_pos.ne']; ring

/-- The potential increment is bounded by the parent perimeter times the smaller child
perimeter, in units of the square of the cutoff. -/
theorem increment_abs_le {m z : ℕ} (hz : 1 ≤ z) (hzm : z ≤ m) {l : List ℕ}
    (hl : Possible z l) : |increment m z l| ≤ 120 * z / (m : ℝ) ^ 2 * smallerChild l := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast hz.trans hzm
  have hs : 0 < √(m : ℝ) := by positivity
  have hsplit :
      increment m z l = ((l.map volumeWeight).sum - volumeWeight z) / (m : ℝ) ^ 2 +
        ((l.map driftWeight).sum - driftWeight z) / ((m : ℝ) ^ 2 * √(m : ℝ)) := by
    have he (L : List ℕ) : (L.map (potential m)).sum = (L.map volumeWeight).sum / (m : ℝ) ^ 2 +
        (L.map driftWeight).sum / ((m : ℝ) ^ 2 * √(m : ℝ)) := by
      induction L with
      | nil => simp
      | cons q L ih => simp only [List.map_cons, List.sum_cons, ih, potential]; ring
    rw [increment, he, potential, sub_div, sub_div]
    ring
  rw [hsplit]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 * √(m : ℝ))]
  have hsm := Real.sqrt_le_sqrt (show (z : ℝ) ≤ m by exact_mod_cast hzm)
  calc
    _ ≤ 48 * z * smallerChild l / (m : ℝ) ^ 2 +
        72 * z * √(z : ℝ) * smallerChild l / ((m : ℝ) ^ 2 * √(m : ℝ)) := by
      gcongr
      · exact volume_list_difference hz hl
      · exact drift_list_difference hz hl
    _ ≤ 48 * z * smallerChild l / (m : ℝ) ^ 2 +
        72 * z * √(m : ℝ) * smallerChild l / ((m : ℝ) ^ 2 * √(m : ℝ)) := by gcongr
    _ = _ := by field_simp; ring

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
