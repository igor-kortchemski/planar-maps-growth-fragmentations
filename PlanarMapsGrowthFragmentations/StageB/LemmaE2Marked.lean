/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Spine
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# One-step moments under the cycle-size bias

Weighting each possible marked child by its cycle weight recovers the UIPT spine marginal.
It also controls the mixed moment of the unmarked potential increment with the marked
perimeter displacement.
-/

@[expose] public section

open scoped Real
open Finset

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open Lemma25Node HeightTail

theorem possible_child_bounds {z q : ℕ} {l : List ℕ} (hl : Possible z l) (hq : q ∈ l) :
    1 ≤ q ∧ q ≤ z + 1 := by
  rcases hl with rfl | ⟨k, hk, rfl⟩ | ⟨_, rfl⟩
  · have he := List.mem_singleton.mp hq
    omega
  · rcases List.mem_cons.mp hq with rfl | h
    · omega
    · have he := List.mem_singleton.mp h
      omega
  · simp at hq

/-- Expectation with the UIPT child mark and the ordered list of offspring. -/
noncomputable def markedMean (z : ℕ) (F : List ℕ → ℕ → ℝ) : ℝ :=
  stepMean z fun l => (l.map fun q => (cycleWeight q / cycleWeight z) * F l q).sum

private lemma markSum_smul (z : ℕ) (l : List ℕ) (c : ℝ) (F : ℕ → ℝ) :
    (l.map fun q => (cycleWeight q / cycleWeight z) * (c * F q)).sum =
      c * (l.map fun q => (cycleWeight q / cycleWeight z) * F q).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma markSum_add (z : ℕ) (l : List ℕ) (F G : ℕ → ℝ) :
    (l.map fun q => (cycleWeight q / cycleWeight z) * (F q + G q)).sum =
      (l.map fun q => (cycleWeight q / cycleWeight z) * F q).sum +
        (l.map fun q => (cycleWeight q / cycleWeight z) * G q).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem markedMean_smul (z : ℕ) (c : ℝ) (F : List ℕ → ℕ → ℝ) :
    markedMean z (fun l q => c * F l q) = c * markedMean z F := by
  simp only [markedMean, markSum_smul, stepMean_smul]

theorem markedMean_add (z : ℕ) (F G : List ℕ → ℕ → ℝ) :
    markedMean z (fun l q => F l q + G l q) = markedMean z F + markedMean z G := by
  simp only [markedMean, markSum_add, stepMean_add]

theorem markedMean_sub (z : ℕ) (F G : List ℕ → ℕ → ℝ) :
    markedMean z (fun l q => F l q - G l q) = markedMean z F - markedMean z G := by
  rw [show (fun l q => F l q - G l q) = (fun l q => F l q + -1 * G l q) by funext l q; ring,
    markedMean_add, markedMean_smul]
  ring

theorem markedMean_mono {z : ℕ} (hz : 1 ≤ z) {F G : List ℕ → ℕ → ℝ}
    (h : ∀ l, Possible z l → ∀ q ∈ l, F l q ≤ G l q) :
    markedMean z F ≤ markedMean z G := by
  apply stepMean_mono_possible hz
  intro l hl
  have hh (q : ℕ) (hq : q ∈ l) :
      cycleWeight q / cycleWeight z * F l q ≤ cycleWeight q / cycleWeight z * G l q :=
    mul_le_mul_of_nonneg_left (h l hl q hq)
      (div_nonneg (MartingaleNode.cycleWeight_pos (possible_child_bounds hl hq).1).le
        (MartingaleNode.cycleWeight_pos hz).le)
  have hh' (L : List ℕ) (hL : ∀ q ∈ L,
      cycleWeight q / cycleWeight z * F l q ≤ cycleWeight q / cycleWeight z * G l q) :
      (L.map fun q => cycleWeight q / cycleWeight z * F l q).sum ≤
        (L.map fun q => cycleWeight q / cycleWeight z * G l q).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simpa only [List.map_cons, List.sum_cons] using
        add_le_add (hL q List.mem_cons_self) (ih fun j hj => hL j (List.mem_cons_of_mem _ hj))
  exact hh' l hh

theorem markedMean_marginal {z : ℕ} (hz : 1 ≤ z) (F : ℕ → ℝ) :
    markedMean z (fun _ q => F q) = spineStep F z := by
  simp only [markedMean, spineStep_eq_marked hz, stepMean, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_zero, div_eq_mul_inv]
  ring_nf
  congr 2
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem markedMean_const {z : ℕ} (hz : 1 ≤ z) (a : ℝ) : markedMean z (fun _ _ => a) = a := by
  rw [show (fun (_ : List ℕ) (_ : ℕ) => a) = (fun _ _ => a * 1) by simp,
    markedMean_smul, markedMean_marginal hz, spineStep_one hz, mul_one]

/-- The ratio of the total child cycle weight to the parent cycle weight. -/
noncomputable def relativeCycle (z : ℕ) (l : List ℕ) : ℝ :=
  (l.map cycleWeight).sum / cycleWeight z

theorem markedMean_of_list (z : ℕ) (F : List ℕ → ℝ) :
    markedMean z (fun l _ => F l) = stepMean z (fun l => relativeCycle z l * F l) := by
  apply congrArg (stepMean z)
  funext l
  unfold relativeCycle
  have he (L : List ℕ) (c : ℝ) : (L.map fun j => cycleWeight j / cycleWeight z * c).sum =
      (L.map cycleWeight).sum / cycleWeight z * c := by
    induction L with
    | nil => simp
    | cons j L ih => simp only [List.map_cons, List.sum_cons, ih, add_div, add_mul]
  exact he _ _

private lemma relativeCycle_le {z : ℕ} (hz : 1 ≤ z) {l : List ℕ} (hl : Possible z l) :
    relativeCycle z l ≤ 433 := by
  have hd : (smallerChild l : ℝ) ≤ z := by exact_mod_cast (smallerChild_bounds hz hl).2
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hh := (abs_le.mp (relativeCycle_abs_le hz hl)).2
  change relativeCycle z l - 1 ≤ _ at hh
  have hf : 432 * (smallerChild l : ℝ) / z ≤ 432 :=
    (div_le_iff₀ hz₀).mpr (by gcongr)
  linarith

/-- The drift and second moment estimates on either kind of peeled hole. -/
theorem potential_moments :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ m z : ℕ, 1 ≤ z → z ≤ m →
      stepMean z (increment m z) ≤ -a * z / ((m : ℝ) ^ 2 * √(m : ℝ)) ∧
      stepMean z (fun l => increment m z l ^ 2) ≤ B * z / ((m : ℝ) ^ 2 * √(m : ℝ)) ∧
      markedMean z (fun l _ => increment m z l) ≤ B * √(z : ℝ) / (m : ℝ) ^ 2 ∧
      markedMean z (fun l _ => increment m z l ^ 2) ≤ B * √(z : ℝ) / (m : ℝ) ^ 2 := by
  obtain ⟨a, ha, hmean⟩ := increment_mean
  obtain ⟨B, hB, hsq⟩ := smallerChild_sq_mean
  let B' := 433 * 120 ^ 2 * B
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨a, B', ha, hB', fun m z hz hzm => ?_⟩
  have hm := hz.trans hzm
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hzm' : (z : ℝ) ≤ m := by exact_mod_cast hzm
  have h₀ := hmean m z hm hz
  have h₀' : stepMean z (increment m z) ≤ 0 := h₀.trans (by
    have hh : 0 ≤ a * (z : ℝ) / ((m : ℝ) ^ 2 * √(m : ℝ)) := by positivity
    simpa [neg_div] using neg_nonpos.mpr hh)
  have hpt (l : List ℕ) (hl : Possible z l) :
      increment m z l ^ 2 ≤ (120 * z / (m : ℝ) ^ 2) ^ 2 * (smallerChild l : ℝ) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (increment_abs_le hz hzm hl) 2
  have hsec : stepMean z (fun l => increment m z l ^ 2) ≤
      (120 * z / (m : ℝ) ^ 2) ^ 2 * (B * √(z : ℝ)) := by
    refine (stepMean_mono_possible hz hpt).trans ?_
    rw [stepMean_smul]
    gcongr
    exact hsq z hz
  have hratio : (z : ℝ) * √(z : ℝ) ≤ m * √(m : ℝ) := by gcongr
  have hsec' :
      (120 * z / (m : ℝ) ^ 2) ^ 2 * (B * √(z : ℝ)) ≤
        (120 ^ 2 * B) * z / ((m : ℝ) ^ 2 * √(m : ℝ)) := by
    have hs : 0 < √(m : ℝ) := by positivity
    have hb : (z : ℝ) * √(z : ℝ) * √(m : ℝ) ≤ (m : ℝ) ^ 2 := by
      calc
        _ ≤ (m * √(m : ℝ)) * √(m : ℝ) := mul_le_mul_of_nonneg_right hratio hs.le
        _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hm₀.le, pow_two]
    calc
      _ = (120 ^ 2 * B * z / (m : ℝ) ^ 4) * ((z : ℝ) * √(z : ℝ)) := by ring
      _ ≤ (120 ^ 2 * B * z / (m : ℝ) ^ 4) * ((m : ℝ) ^ 2 / √(m : ℝ)) := by
        gcongr
        exact (le_div_iff₀ hs).mpr hb
      _ = _ := by field_simp
  have hmark : markedMean z (fun l _ => increment m z l) ≤
      120 * 432 * B * √(z : ℝ) / (m : ℝ) ^ 2 := by
    rw [markedMean_of_list]
    have hpt' (l : List ℕ) (hl : Possible z l) :
        relativeCycle z l * increment m z l ≤ increment m z l +
          (120 * 432 / (m : ℝ) ^ 2) * (smallerChild l : ℝ) ^ 2 := by
      have hb₁ := relativeCycle_abs_le hz hl
      have hb₂ := increment_abs_le hz hzm hl
      calc
        _ = increment m z l + (relativeCycle z l - 1) * increment m z l := by ring
        _ ≤ increment m z l + |relativeCycle z l - 1| * |increment m z l| := by
          rw [← abs_mul]
          gcongr
          exact le_abs_self _
        _ ≤ increment m z l + (432 * smallerChild l / (z : ℝ)) *
            (120 * z / (m : ℝ) ^ 2 * smallerChild l) := by
          gcongr
          exact hb₁
        _ = _ := by field_simp
    refine (stepMean_mono_possible hz hpt').trans ?_
    rw [stepMean_add, stepMean_smul]
    have hh := mul_le_mul_of_nonneg_left (hsq z hz)
      (show 0 ≤ 120 * 432 / (m : ℝ) ^ 2 by positivity)
    exact (add_le_add h₀' hh).trans_eq (by ring)
  have hmark₂ : markedMean z (fun l _ => increment m z l ^ 2) ≤
      B' * √(z : ℝ) / (m : ℝ) ^ 2 := by
    rw [markedMean_of_list]
    calc
      _ ≤ stepMean z (fun l => 433 * increment m z l ^ 2) := by
        exact stepMean_mono_possible hz fun l hl =>
          mul_le_mul_of_nonneg_right (relativeCycle_le hz hl) (sq_nonneg _)
      _ ≤ 433 * ((120 * (m : ℝ) / (m : ℝ) ^ 2) ^ 2 * (B * √(z : ℝ))) := by
        rw [stepMean_smul]
        refine mul_le_mul_of_nonneg_left (hsec.trans ?_) (by norm_num)
        gcongr
      _ = _ := by unfold B'; field_simp
  refine ⟨h₀, hsec.trans (hsec'.trans ?_), hmark.trans ?_, hmark₂⟩
  · have hh : 120 ^ 2 * B ≤ B' := by dsimp [B']; linarith
    gcongr
  · have hh : 120 * 432 * B ≤ B' := by dsimp [B']; linarith
    gcongr

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
