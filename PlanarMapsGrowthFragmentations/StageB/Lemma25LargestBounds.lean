/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialWeights

/-!
# Uniform success weights for the marked locally largest chain
-/

@[expose] public section

open scoped BigOperators Classical Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The locally largest upcrossing trial. -/
noncomputable def hitLargest (p : ℕ) : LargestTrial where
  live := (hitTrial p).live
  cutoff := (hitTrial p).cutoff
  target z := z = p
  winning _ := ∅

/-- The locally largest trial for producing a daughter of the required size. -/
noncomputable def daughterLargest (p : ℕ) : LargestTrial where
  live := (daughterTrial p).live
  cutoff := (daughterTrial p).cutoff
  target _ := False
  winning _ := Finset.Ico p (2 * p + 1)

private theorem hitLargest_walk (p : ℕ) : (hitLargest p).walk = hitTrial p := by
  simp [hitLargest, hitTrial, LargestTrial.walk]
  funext z
  by_cases h : z = p <;> simp [h]

private theorem daughterLargest_walk (p : ℕ) :
    (daughterLargest p).walk = daughterTrial p := by
  simp [daughterLargest, daughterTrial, LargestTrial.walk]

/-- From each perimeter between half the target and the target, a finite marked
chain trial reaches the target with a uniform lower bound on its success weight. -/
theorem hitLargest_success :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 16 ≤ p →
      ∃ n : ℕ, ∀ b : ℕ, p ≤ 2 * b → b ≤ p → ε ≤ (hitLargest p).success n b := by
  obtain ⟨c, C, hc, hC, hW⟩ := largestPathWeight_bounds
  let e : ℝ := -(5 / 2)
  let d : ℝ := (2 : ℝ) ^ e
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨c * d / (8 * C), by positivity, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := hitTrial_success hp
  refine ⟨n, fun b hb₁ hb₂ => ?_⟩
  have hb : 1 ≤ b := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let A := c * (p : ℝ) ^ e
  have hA : 0 < A := by dsimp [A]; positivity
  have ht := (hitLargest p).success_weight_ge (A := A)
    (fun z hz _ h => by
      change z = p at h
      subst z
      exact (hW p hz).1)
    (fun z _ hl k hk => by
      change k < z / 2 at hk
      omega)
    (fun _ _ _ k hk => by simp [hitLargest] at hk) n b hb
  rw [hitLargest_walk] at ht
  have hbp : (p : ℝ) ≤ 2 * b := by exact_mod_cast hb₁
  have hw : d * largestPathWeight b ≤ C * (p : ℝ) ^ e := by
    calc
      _ ≤ d * (C * (b : ℝ) ^ e) := mul_le_mul_of_nonneg_left (hW b hb).2 hd.le
      _ = C * (2 * (b : ℝ)) ^ e := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        dsimp [d]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp' hbp (by
        dsimp [e]; norm_num)) hC.le
  have h := (mul_le_mul_of_nonneg_left (hn b hb₁ hb₂) hA.le).trans ht
  have hS := (hitLargest p).success_nonneg n b
  have hmul := (mul_le_mul_of_nonneg_left h hd.le).trans
    (by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hw hS)
  apply (div_le_iff₀ (by positivity : 0 < 8 * C)).mpr
  have hx : 0 < (p : ℝ) ^ e := by positivity
  apply (mul_le_mul_iff_right₀ hx).mp
  dsimp only [A] at hmul
  nlinarith

/-- From 32p, a finite marked trial produces a daughter of the prescribed size
with a uniform lower bound on its success weight. -/
theorem daughterLargest_success :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 1 ≤ p →
      ∃ n : ℕ, ε ≤ (daughterLargest p).success n (32 * p) := by
  obtain ⟨c, C, hc, hC, hW⟩ := largestPathWeight_bounds
  let e : ℝ := -(5 / 2)
  let d : ℝ := (48 : ℝ) ^ e
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨c * d / (8 * C), by positivity, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := daughterTrial_success hp
  refine ⟨n, ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let A := c * d * (p : ℝ) ^ e
  have hA : 0 < A := by dsimp [A]; positivity
  have ht := (daughterLargest p).success_weight_ge (A := A)
    (fun _ _ _ h => False.elim h)
    (fun z _ hl k hk => by
      change 18 * p < z ∧ z < 46 * p at hl
      change k < p at hk
      omega)
    (fun z _ hl k hk => by
      change 18 * p < z ∧ z < 46 * p at hl
      change k ∈ Finset.Ico p (2 * p + 1) at hk
      obtain ⟨_, hk⟩ := Finset.mem_Ico.mp hk
      have hz : 1 ≤ z - k := by omega
      refine ⟨by omega, ?_⟩
      have hcap : ((z - k : ℕ) : ℝ) ≤ 48 * p := by
        exact_mod_cast (show z - k ≤ 48 * p by omega)
      have hz0 : (0 : ℝ) < (z - k : ℕ) := by exact_mod_cast hz
      have hpow := Real.rpow_le_rpow_of_nonpos hz0 hcap (show e ≤ 0 by dsimp [e]; norm_num)
      calc
        _ = c * (48 * (p : ℝ)) ^ e := by
          rw [Real.mul_rpow (by norm_num) hp'.le]
          dsimp [A, d]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpow hc.le).trans (hW _ hz).1)
    n (32 * p) (by omega)
  rw [daughterLargest_walk] at ht
  have hw : largestPathWeight (32 * p) ≤ C * (p : ℝ) ^ e := by
    refine (hW _ (show 1 ≤ 32 * p by omega)).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_nonpos hp' _ (show e ≤ 0 by dsimp [e]; norm_num)
    exact_mod_cast (show p ≤ 32 * p by omega)
  have h := (mul_le_mul_of_nonneg_left hn hA.le).trans ht
  have hmul := h.trans (mul_le_mul_of_nonneg_right hw ((daughterLargest p).success_nonneg _ _))
  apply (div_le_iff₀ (by positivity : 0 < 8 * C)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < (p : ℝ) ^ e by positivity)).mp
  dsimp only [A] at hmul
  nlinarith

end Lemma25Node
end PlanarMapsGrowthFragmentations
