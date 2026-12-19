/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import PlanarMapsGrowthFragmentations.Layers.HeightDriftMoments
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Weights

/-!
# The internal height drift converges to the height constant

Reflection pairs the ordered split events with the same omitted size. The dependence on the
current high fraction cancels against the contribution from creation.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open K1Weights

/-- The oriented split deleting `k` high vertices has the negative mean change in Lemma 13. -/
theorem splitIncrement_high {m j k : ℕ} (hm : 2 * k + 1 < m) (hj : k ≤ j) :
    splitIncrement m j k = -((k : ℝ) * (1 - (j : ℝ) / m)) / ((m - k : ℕ) : ℝ) := by
  rw [splitIncrement, ite_eq_right (by omega), Nat.cast_sub hj, Nat.cast_sub (by omega : k ≤ m)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (k : ℝ) < m := by exact_mod_cast (show k < m by omega)
  field_simp
  ring

/-- The reflected orientation deleting `k` low vertices has the positive mean change in
Lemma 13. -/
theorem splitIncrement_low {m j k : ℕ} (hm : 2 * k + 1 < m) (hj : j ≤ m - k) :
    splitIncrement m j (m - 1 - k) = (k : ℝ) * ((j : ℝ) / m) / ((m - k : ℕ) : ℝ) := by
  have he : m - 1 - k + 1 = m - k := by omega
  rw [splitIncrement, ite_eq_left (by omega), ← Nat.cast_add_one, he]
  rw [min_eq_left (by exact_mod_cast hj), Nat.cast_sub (by omega : k ≤ m)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (k : ℝ) < m := by exact_mod_cast (show k < m by omega)
  field_simp
  ring

private noncomputable def orderedTerm (m j k : ℕ) : ℝ :=
  (m : ℝ) * bSplit m k * splitIncrement m j k

/-- Pair a split index and its reflection, counting the middle index only once. -/
noncomputable def pairedSplit (D : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k < m ∧ k ≤ m - 1 - k then
    D k + (if k < m - 1 - k then D (m - 1 - k) else 0)
  else 0

/-- Pairing the ordered split indices preserves their sum. -/
theorem tsum_pairedSplit (D : ℕ → ℝ) (m : ℕ) :
    ∑' k, pairedSplit D m k = ∑ k ∈ Finset.range m, D k := by
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk => by
    simp [pairedSplit, show ¬k < m from fun h => hk (Finset.mem_range.mpr h)])]
  have hpair (k : ℕ) (hk : k ∈ Finset.range m) :
      pairedSplit D m k = (if k ≤ m - 1 - k then D k else 0) +
        (if k < m - 1 - k then D (m - 1 - k) else 0) := by
    by_cases h : k ≤ m - 1 - k
    · simp [pairedSplit, Finset.mem_range.mp hk, h]
    · simp [pairedSplit, h, show ¬k < m - 1 - k by omega]
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib,
    ← Finset.sum_range_reflect (fun k => if k < m - 1 - k then D (m - 1 - k)
      else 0) m, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [show m - 1 - (m - 1 - k) = k by omega]
  by_cases he : k ≤ m - 1 - k
  · simp [he, show ¬m - 1 - k < k by omega]
  · simp [he, show m - 1 - k < k by omega]

private noncomputable abbrev pairedTerm (m j : ℕ) := pairedSplit (orderedTerm m j) m

/-- The two split orientations have the same weight. -/
theorem bSplit_reflect {m k : ℕ} (hk : k < m) :
    bSplit m (m - 1 - k) = bSplit m k := by
  unfold bSplit
  rw [show m - 1 - k + 1 = m - k by omega, show m - (m - 1 - k) = k + 1 by omega, mul_comm]

private theorem pairedTerm_bound (hZ : PartitionFunction) {C : ℝ}
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k < m,
      bSplit m k ≤ C * ((min (k + 1) (m - k) : ℕ) : ℝ) ^ (-(5 / 2) : ℝ))
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) (hC : 0 < C) (k : ℕ) :
    |pairedTerm m j k| ≤ (2 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
  unfold pairedTerm pairedSplit
  split
  · rename_i h
    obtain ⟨hk, hkl⟩ := h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hsplit := bSplit_nonneg hZ hm hk
    have hs (l : ℕ) (hl : l < m) (he : min l (m - l - 1) = k) (hb' : bSplit m l = bSplit m k) :
        |orderedTerm m j l| ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
      have ha := abs_splitIncrement_le hl hj
      rw [he] at ha
      have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
      have hkk : (k : ℝ) ≤ (↑(k + 1) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hh := hb m hm k hk
      rw [min_eq_left (by omega : k + 1 ≤ m - k)] at hh
      unfold orderedTerm
      rw [hb', abs_mul, abs_of_nonneg (mul_nonneg hm'.le hsplit)]
      calc
        _ ≤ ((m : ℝ) * bSplit m k) * ((↑(k + 1) : ℝ) / m) :=
          mul_le_mul_of_nonneg_left (ha.trans (div_le_div_of_nonneg_right hkk hm'.le))
            (by positivity)
        _ = bSplit m k * (↑(k + 1) : ℝ) := by field_simp
        _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) * (↑(k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hh hp.le
        _ = _ := by
          calc
            _ = C * (((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) *
                ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
            _ = _ := by rw [← Real.rpow_add hp]; norm_num
    have h₁ := hs k hk (by omega) rfl
    have h₂ := hs (m - 1 - k) (by omega) (by omega) (bSplit_reflect hk)
    have hnon : 0 ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
    rw [two_mul C, add_mul]
    apply (abs_add_le ..).trans
    apply add_le_add h₁
    split
    · exact h₂
    · simpa using hnon
  · simpa only [abs_zero] using (show
      0 ≤ (2 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) by positivity)

private theorem pairedTerm_eq {m j k : ℕ} (hm : 2 * k + 1 < m)
    (hj : k ≤ j) (hr : k ≤ m - j) (hj' : j ≤ m) :
    pairedTerm m j k = (bSplit m k * ((m : ℝ) / ((m - k : ℕ) : ℝ)) * k) *
      (2 * ((j : ℝ) / m) - 1) := by
  unfold pairedTerm pairedSplit orderedTerm
  rw [ite_eq_left (by omega : k < m ∧ k ≤ m - 1 - k), ite_eq_left (by omega : k < m - 1 - k),
    bSplit_reflect (by omega), splitIncrement_high hm hj, splitIncrement_low hm (by omega)]
  ring

private theorem normalized_ratio (k : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) / ((m - k : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat k) :
    Tendsto (fun m : ℕ => ((m - k : ℕ) : ℝ)) atTop atTop)
  have ht := ((tendsto_const_nhds (x := (k : ℝ))).div_atTop h).const_add 1
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with m hm
  have hp : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - k by omega)
  simp only [Function.comp_apply]
  nth_rw 1 [← div_self hp.ne']
  rw [← add_div]
  congr 1
  exact_mod_cast (show m - k + k = m by omega)

private theorem bounded_fraction {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    |2 * ((j : ℝ) / m) - 1| ≤ 1 ∧ |1 - ((j : ℝ) / m)| ≤ 1 := by
  have hlo : 0 ≤ (j : ℝ) / m := by positivity
  have hhi : (j : ℝ) / m ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hm)).mpr
    exact_mod_cast hj
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem vanish_mul {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, |g n| ≤ 1) :
    Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hf
  filter_upwards [hg] with n hn
  rw [norm_mul, Real.norm_eq_abs (g n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (norm_nonneg (f n))

private theorem drift_limit_seq (hZ : PartitionFunction) {m j : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hj : Tendsto j atTop atTop)
    (hr : Tendsto (fun n => m n - j n) atTop atTop) (hle : ∀ n, j n ≤ m n) :
    Tendsto (fun n => (m n : ℝ) * drift (m n) (j n)) atTop (𝓝 (aTri : ℝ)) := by
  let x (n : ℕ) := (j n : ℝ) / m n
  let Q (k : ℕ) := (k : ℝ) * smallWeight k
  let f (n k : ℕ) := pairedTerm (m n) (j n) k - (2 * x n - 1) * Q k
  have hQ : HasSum Q (aTri : ℝ) := hasSum_smallWeight_first hZ
  obtain ⟨C, hC, hCb⟩ := split_bound hZ
  have hsmall : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
      Nat.succ_injective
  have hm_pos := hm.eventually (eventually_ge_atTop (1 : ℕ))
  have hb (n : ℕ) (hn : 0 < m n) := bounded_fraction hn (hle n)
  have hsum : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 0) := by
    have hdom := (hsmall.mul_left (2 * C)).add hQ.summable.norm
    have ht (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
      have hcoef := (((tendsto_bSplit_fixed hZ k).mul (normalized_ratio k)).comp hm).mul_const
        (k : ℝ)
      have hd : Tendsto
          (fun n => bSplit (m n) k * ((m n : ℝ) / ((m n - k : ℕ) : ℝ)) * k - Q k)
          atTop (𝓝 0) := by
        simpa [Q, mul_comm] using hcoef.sub_const (Q k)
      apply (vanish_mul hd (hm_pos.mono fun n hn => (hb n hn).1)).congr'
      filter_upwards [hm.eventually (eventually_gt_atTop (2 * k + 1)),
        hj.eventually (eventually_ge_atTop k), hr.eventually (eventually_ge_atTop k)] with
          n hmn hjn hrn
      dsimp only [f]
      rw [pairedTerm_eq hmn hjn hrn (hle n)]
      ring
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hdom ht
      (hm_pos.mono fun n hn k => by
        simp only [Real.norm_eq_abs, f]
        apply (abs_sub _ _).trans
        apply add_le_add (pairedTerm_bound hZ hCb hn (hle n) hC k)
        rw [abs_mul]
        simpa only [Real.norm_eq_abs, one_mul] using
          mul_le_mul_of_nonneg_right (hb n hn).1 (abs_nonneg (Q k)))
  have hbcoef : Tendsto (fun n => bNew (m n) * ((m n : ℝ) / ((m n : ℝ) + 1)) -
      1 / √(3 : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hu := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht).const_sub 1
    have hv : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simp only [sub_zero] at hu
      apply hu.congr'
      filter_upwards [] with m
      have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      nth_rw 1 [← div_self hp.ne']
      rw [← sub_div, add_sub_cancel_right]
    simpa only [Function.comp_apply, mul_one, sub_self] using
      (((tendsto_bNew hZ).mul hv).comp hm).sub_const (1 / √(3 : ℝ))
  have hcreate := vanish_mul hbcoef (hm_pos.mono fun n hn => (hb n hn).2)
  have hconst : 1 / √(3 : ℝ) = 2 * (aTri : ℝ) := by
    unfold aTri
    push_cast
    change 1 / √(3 : ℝ) = 2 * (1 / (2 * √(3 : ℝ)))
    have hp : √(3 : ℝ) ≠ 0 := by positivity
    field_simp
  have ht := (hcreate.add hsum).const_add (aTri : ℝ)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [] with n
  have hfin : Summable (pairedTerm (m n) (j n)) :=
    summable_of_ne_finset_zero (s := Finset.range (m n)) fun k hk => by
      simp [pairedTerm, pairedSplit, show ¬k < m n from fun h => hk (Finset.mem_range.mpr h)]
  have hterm : ∑' k, f n k =
      (∑ k ∈ Finset.range (m n), orderedTerm (m n) (j n) k) -
        (2 * x n - 1) * (aTri : ℝ) := by
    rw [show f n = _ from rfl, hfin.tsum_sub (hQ.summable.mul_left _),
      tsum_pairedSplit, tsum_mul_left, hQ.tsum_eq]
  rw [hterm, drift, mul_add, Finset.mul_sum, growIncrement, hconst]
  simp only [orderedTerm, x]
  ring_nf

/-- Deep inside the layer, the perimeter times the signed height drift tends uniformly to the
constant in Lemma 13. -/
theorem drift_uniform_internal (hZ : PartitionFunction) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ m j : ℕ, j ≤ m → K ≤ j → K ≤ m - j →
      |(m : ℝ) * drift m j - (aTri : ℝ)| < η := by
  intro η hη
  by_contra! h
  choose m j hle hj hr hbad using h
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (hj n).trans (hle n)) tendsto_id
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hr' : Tendsto (fun n => m n - j n) atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hev := (Metric.tendsto_nhds.mp (drift_limit_seq hZ hm hj' hr' hle)) η hη
  obtain ⟨n, hn⟩ := hev.exists
  exact (not_lt_of_ge (hbad n)) (by simpa only [Real.dist_eq] using hn)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
