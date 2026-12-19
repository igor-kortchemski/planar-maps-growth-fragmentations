/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells

/-!
# Deterministic scaling of one cell

Positive initial sizes scale suprema and jump moments, while the linear time change divides the
first-zero absorption time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellScale

open PlanarMapsGrowthFragmentations.LampertiPath

/-- The first time at which a path vanishes. -/
noncomputable def absorptionTime (f : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | f t = 0}

private theorem iSup_timeChange {d : ℝ≥0} (hd : 0 < d) (F : ℝ≥0 → ℝ) :
    (⨆ t, F (d * t)) = ⨆ s, F s :=
  (Equiv.mulLeft₀ d hd.ne').iSup_comp

private theorem lamperti_nonneg (γ : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ lamperti γ y t := by
  classical
  rw [lamperti]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The zero set of a Lamperti path of finite lifetime is the final interval from its lifetime. -/
private theorem zeroSet_lamperti {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hlife : lifetime γ y ≠ ⊤) :
    {t | lamperti γ y t = 0} = Set.Ici (lifetime γ y).toNNReal := by
  ext t
  constructor
  · intro ht
    apply le_of_not_gt
    intro hlt
    have ht' : (t : ℝ≥0∞) < lifetime γ y := by
      rw [← ENNReal.coe_toNNReal hlife]
      exact_mod_cast hlt
    exact (lamperti_pos hy ht').ne' ht
  · intro ht
    apply lamperti_eq_zero
    rw [← ENNReal.coe_toNNReal hlife]
    exact_mod_cast ht

/-- The first zero of a Lamperti path is the real representative of its lifetime. -/
theorem absorptionTime_lamperti {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hlife : lifetime γ y ≠ ⊤) :
    absorptionTime (lamperti γ y) = (lifetime γ y).toNNReal := by
  rw [absorptionTime, zeroSet_lamperti hy hlife, csInf_Ici]

/-- Self-similarity of the supremum of a scaled Lamperti path. -/
theorem iSup_scaled {γ : ℝ} {y : ℝ≥0 → ℝ} {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) :
    (⨆ t, scaled γ y x c t) = (x : ℝ) * ⨆ s, lamperti γ y s := by
  simp_rw [scaled]
  symm
  exact (Real.mul_iSup_of_nonneg hx.le (fun s => lamperti γ y s)).trans
    (iSup_timeChange (mul_pos (NNReal.rpow_pos hx) hc)
      (fun s => (x : ℝ) * lamperti γ y s)).symm

/-- Self-similarity of any nonnegative real power of the supremum. -/
theorem iSup_scaled_rpow {γ : ℝ} {y : ℝ≥0 → ℝ} {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    {q : ℝ} (_hq : 0 ≤ q) :
    (⨆ t, (scaled γ y x c t) ^ q) = (x : ℝ) ^ q * ⨆ s, (lamperti γ y s) ^ q := by
  simp_rw [scaled]
  calc
    _ = ⨆ t, (x : ℝ) ^ q * (lamperti γ y (x ^ (-γ) * c * t)) ^ q :=
      iSup_congr fun t => Real.mul_rpow hx.le (lamperti_nonneg γ y _)
    _ = (x : ℝ) ^ q * ⨆ t, (lamperti γ y (x ^ (-γ) * c * t)) ^ q :=
      (Real.mul_iSup_of_nonneg (Real.rpow_nonneg hx.le q) _).symm
    _ = _ := congrArg ((x : ℝ) ^ q * ·)
      (iSup_timeChange (mul_pos (NNReal.rpow_pos hx) hc) (fun s => (lamperti γ y s) ^ q))

/-- Positive linear time changes preserve the total of a function of the Lamperti drops. -/
private theorem tsum_drop_timeChange {γ : ℝ} {y : ℝ≥0 → ℝ} {d : ℝ≥0} (hd : 0 < d) (F : ℝ → ℝ) :
    (∑' t, F (drop (lamperti γ y) (d * t))) = ∑' s, F (drop (lamperti γ y) s) :=
  (Equiv.mulLeft₀ d hd.ne').tsum_eq (fun s => F (drop (lamperti γ y) s))

/-- Self-similarity of the sum of real powers of all downward jumps. -/
theorem tsum_drop_scaled_rpow {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    (hnonneg : ∀ t, 0 ≤ drop (lamperti γ y) t) {q : ℝ} :
    (∑' t, (drop (scaled γ y x c) t) ^ q) =
      (x : ℝ) ^ q * ∑' s, (drop (lamperti γ y) s) ^ q := by
  calc
    _ = ∑' t, (x : ℝ) ^ q * (drop (lamperti γ y) (x ^ (-γ) * c * t)) ^ q := by
      apply tsum_congr
      intro t
      rw [drop_scaled hy hdecay hx hc]
      exact Real.mul_rpow hx.le (hnonneg _)
    _ = (x : ℝ) ^ q * ∑' t, (drop (lamperti γ y) (x ^ (-γ) * c * t)) ^ q := tsum_mul_left
    _ = _ := congrArg ((x : ℝ) ^ q * ·)
      (tsum_drop_timeChange (mul_pos (NNReal.rpow_pos hx) hc)
        (fun z => z ^ q))

/-- The zero set of a positively scaled cell is the correspondingly dilated final interval. -/
private theorem zeroSet_scaled {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hlife : lifetime γ y ≠ ⊤) {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) :
    {t | scaled γ y x c t = 0} =
      Set.Ici ((lifetime γ y).toNNReal / (x ^ (-γ) * c)) := by
  let d : ℝ≥0 := x ^ (-γ) * c
  let T : ℝ≥0 := (lifetime γ y).toNNReal
  have hd : 0 < d := mul_pos (NNReal.rpow_pos hx) hc
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  ext t
  change (x : ℝ) * lamperti γ y (d * t) = 0 ↔ t ∈ Set.Ici (T / d)
  simp only [mul_eq_zero, hx0, false_or, Set.mem_Ici]
  rw [show lamperti γ y (d * t) = 0 ↔ T ≤ d * t by
    simpa only [Set.mem_ofPred_eq, Set.mem_Ici] using
      Set.ext_iff.mp (zeroSet_lamperti hy hlife) (d * t)]
  constructor
  · intro ht
    exact (div_le_iff₀ hd).2 (by simpa only [mul_comm] using ht)
  · intro ht
    simpa only [mul_comm] using (div_le_iff₀ hd).1 ht

/-- The first zero scales by `(x ^ (-γ) * c)⁻¹`. -/
theorem absorptionTime_scaled {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hlife : lifetime γ y ≠ ⊤) {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) :
    absorptionTime (scaled γ y x c) = (lifetime γ y).toNNReal / (x ^ (-γ) * c) := by
  rw [absorptionTime, zeroSet_scaled hy hlife hx hc, csInf_Ici]

/-- In multiplicative form, the first-zero time is multiplied by `x ^ γ / c`. -/
theorem absorptionTime_scaled' {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hlife : lifetime γ y ≠ ⊤) {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) :
    absorptionTime (scaled γ y x c) = (x ^ γ / c) * (lifetime γ y).toNNReal := by
  rw [absorptionTime_scaled hy hlife hx hc]
  apply NNReal.eq
  push_cast
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ x)]
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

/-- The ancestor cell is the unit scaling of its driver. -/
theorem cell_nil_eq_scaled {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ} (t : ℝ≥0) :
    cell γ c y [] t = scaled γ (y []) 1 c t := by
  simp [cell, scaled]

/-- A daughter cell with positive initial size is the corresponding scaling of its driver. -/
theorem cell_cons_eq_scaled {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    {j : ℕ} {u : Ulam} (hx : 0 < jumpSize (cell γ c y u) j) (t : ℝ≥0) :
    cell γ c y (j :: u) t =
      scaled γ (y (j :: u)) (jumpSize (cell γ c y u) j).toNNReal c t := by
  simp only [cell, scaled, Real.coe_toNNReal _ hx.le, mul_assoc]

/-- The scaling initial size can equally be read from the daughter cell at age zero. -/
theorem cell_cons_eq_scaled_at_zero {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    {j : ℕ} {u : Ulam} (hy : IsCadlag (y (j :: u))) (hy0 : y (j :: u) 0 = 0)
    (hx : 0 < jumpSize (cell γ c y u) j) :
    cell γ c y (j :: u) = scaled γ (y (j :: u)) (cell γ c y (j :: u) 0).toNNReal c := by
  have hzero : cell γ c y (j :: u) 0 = jumpSize (cell γ c y u) j := by
    simp [cell, lamperti_zero hy hy0]
  rw [hzero]
  exact funext (cell_cons_eq_scaled hx)

end PlanarMapsGrowthFragmentations.CellScale
