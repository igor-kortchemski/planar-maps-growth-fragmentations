/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutRanks
public import PlanarMapsGrowthFragmentations.Limit.CellLawFirstGeneration

/-!
# Scaling of the cells in a post-cut forest
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellLaw.FirstGeneration CellLaw.Measurable

variable {γ : ℝ} {c : ℝ≥0} {y z : Ulam → ℝ≥0 → ℝ}

@[simp] theorem relabelWord_append_singleton (r : ℕ → ℕ) (v : Ulam) (j : ℕ) :
    relabelWord r (v ++ [j]) = v ++ [r j] := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [List.cons_append, List.cons_append, relabelWord_cons_of_ne_nil r i (by simp), ih]

/-- At the translated and dilated time, each cell in a surviving daughter family has its
restarted size multiplied by the size of the original root at the cut. -/
theorem cellAt_cut_append_singleton (hc : 0 < c)
    (hy : RegularCellDrivers γ y) (hz : RegularCellDrivers γ z)
    {i j : ℕ} {a b b' x : ℝ≥0} (hx : 0 < x)
    (hyj : jumpTime (cell γ c y []) i = (b : ℝ≥0∞))
    (hzj : jumpTime (cell γ c z []) j = (b' : ℝ≥0∞))
    (htime : b = a + x ^ γ * b')
    (hsize : jumpSize (cell γ c y []) i = (x : ℝ) * jumpSize (cell γ c z []) j)
    (hpaths : ∀ w : Ulam, y (w ++ [i]) = z (w ++ [j])) (v : Ulam) (t : ℝ≥0) :
    cellAt γ c y (v ++ [i]) (a + x ^ γ * t) = x * cellAt γ c z (v ++ [j]) t := by
  have hd : 0 < x ^ γ := NNReal.rpow_pos hx
  have hsub : a + x ^ γ * t - b = x ^ γ * (t - b') := by
    rw [htime, add_tsub_add_eq_tsub_left, mul_tsub]
  have hclock : ((x : ℝ) * jumpSize (cell γ c z []) j).toNNReal ^ (-γ) *
      (x ^ γ * (t - b')) = (jumpSize (cell γ c z []) j).toNNReal ^ (-γ) * (t - b') := by
    rw [Real.toNNReal_mul (show 0 ≤ (x : ℝ) from x.2), Real.toNNReal_coe, NNReal.mul_rpow,
      NNReal.rpow_neg x γ]
    calc
      _ = ((x ^ γ)⁻¹ * x ^ γ) *
          ((jumpSize (cell γ c z []) j).toNNReal ^ (-γ) * (t - b')) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hd.ne', one_mul]
  have hshift : (fun w : Ulam => y (w ++ [i])) = fun w => z (w ++ [j]) := funext hpaths
  rw [cellAt_append_singleton hc hy, cellAt_append_singleton hc hz,
    hyj, hzj, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, hsub, hsize, hclock, hshift]
  have hgate : (b : ℝ≥0∞) ≤ ((a + x ^ γ * t : ℝ≥0) : ℝ≥0∞) ↔
      (b' : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
    rw [ENNReal.coe_le_coe, ENNReal.coe_le_coe, htime, add_le_add_iff_left]
    exact (strictMono_mul_left_of_pos hd).le_iff_le
  by_cases h : (b' : ℝ≥0∞) ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left (hgate.mpr h), ite_eq_left h, mul_assoc]
  · rw [ite_eq_right (hgate.not.mpr h), ite_eq_right h, mul_zero]

/-- The cut tail in the original time coordinate, indexed in the order of the surviving
daughters. -/
noncomputable def cutTailSup (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ)
    (k : ℕ) (r : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ t, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (cellAt γ c y (relabelWord r u) t ^ 3)

/-- The affine change of time and the common scaling of each cell give the cubic tail
restart identity. -/
theorem cutTailSup_eq {k : ℕ} (hc : 0 < c)
    (hy : RegularCellDrivers γ y) (hz : RegularCellDrivers γ z)
    (r : ℕ → ℕ) {a x : ℝ≥0} (hx : 0 < x)
    (hb : ∀ j, jumpTime (cell γ c y []) (r j) ≠ ⊤ ∧ jumpTime (cell γ c z []) j ≠ ⊤)
    (htime : ∀ j, (jumpTime (cell γ c y []) (r j)).toNNReal =
      a + x ^ γ * (jumpTime (cell γ c z []) j).toNNReal)
    (hsize : ∀ j, jumpSize (cell γ c y []) (r j) = (x : ℝ) * jumpSize (cell γ c z []) j)
    (hpaths : ∀ (j : ℕ) (w : Ulam), y (w ++ [r j]) = z (w ++ [j])) :
    cutTailSup γ c y k r = ENNReal.ofReal ((x : ℝ) ^ 3) * tailSup γ c (fun _ : Unit => z) k () := by
  let F (t : ℝ≥0) := ∑' u : ↥(ulamBlock k)ᶜ,
    ENNReal.ofReal (cellAt γ c y (relabelWord r u) t ^ 3)
  have hdecomp (u : ↥(ulamBlock k)ᶜ) : ∃ v j, u.1 = v ++ [j] := by
    have hu : u.1 ≠ [] := by
      intro he
      apply u.2
      simp [he, ulamBlock]
    revert hu
    generalize u.1 = w
    induction w using List.reverseRecOn with
    | nil => exact fun h => (h rfl).elim
    | append_singleton v j _ => exact fun _ => ⟨v, j, rfl⟩
  have hzero (t : ℝ≥0) (ht : t < a) : F t = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro u
    obtain ⟨v, j, huv⟩ := hdecomp u
    have hj : (t : ℝ≥0∞) < jumpTime (cell γ c y []) (r j) := by
      rw [← ENNReal.coe_toNNReal (hb j).1, ENNReal.coe_lt_coe, htime]
      exact ht.trans_le (le_add_of_nonneg_right bot_le)
    simp [huv, cellAt_append_singleton hc hy, hj.not_ge]
  have hcell (t : ℝ≥0) (u : ↥(ulamBlock k)ᶜ) :
      cellAt γ c y (relabelWord r u) (a + x ^ γ * t) = x * cellAt γ c z u t := by
    obtain ⟨v, j, huv⟩ := hdecomp u
    rw [huv, relabelWord_append_singleton]
    exact cellAt_cut_append_singleton hc hy hz hx (ENNReal.coe_toNNReal (hb j).1).symm
      (ENNReal.coe_toNNReal (hb j).2).symm (htime j) (hsize j) (hpaths j) v t
  change (⨆ t, F t) = _
  rw [show (⨆ t, F t) = ⨆ t, F (a + x ^ γ * t) from ?_]
  · rw [tailSup, ENNReal.mul_iSup]
    apply iSup_congr
    intro t
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    rw [hcell, mul_pow, ENNReal.ofReal_mul (by positivity)]
  · apply le_antisymm _ (iSup_le fun t => le_iSup F (a + x ^ γ * t))
    apply iSup_le
    intro t
    by_cases ht : a ≤ t
    · have hdt : a + x ^ γ * ((t - a) / x ^ γ) = t := by
        rw [mul_div_cancel₀ _ (NNReal.rpow_pos hx).ne', add_tsub_cancel_of_le ht]
      exact hdt ▸ le_iSup (fun s => F (a + x ^ γ * s)) ((t - a) / x ^ γ)
    · rw [hzero t (lt_of_not_ge ht)]
      exact bot_le

end PlanarMapsGrowthFragmentations.TailAtomless
