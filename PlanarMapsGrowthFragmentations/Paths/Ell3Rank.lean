/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Basic
public import BGW.Probability.MassPartition

/-!
# Decreasing rearrangement in `ℓ³`

We rank the cubes with `BGW.Probability.rankedMasses`, and then take cube roots.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

open BGW.Probability

private def cubes {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (j : J) : ℝ≥0 :=
  ⟨x j ^ 3, pow_nonneg (hx j) 3⟩

private noncomputable def rootRanked {J : Type*} (m : J → ℝ≥0) (k : ℕ) : ℝ :=
  ((rankedMasses m k ^ (3⁻¹ : ℝ) : ℝ≥0) : ℝ)

private theorem rootRanked_nonneg {J : Type*} (m : J → ℝ≥0) (k : ℕ) : 0 ≤ rootRanked m k :=
  NNReal.coe_nonneg _

private theorem rootRanked_cube {J : Type*} (m : J → ℝ≥0) (k : ℕ) :
    rootRanked m k ^ 3 = (rankedMasses m k : ℝ) := by
  change (((rankedMasses m k ^ (3⁻¹ : ℝ) : ℝ≥0) : ℝ) ^ 3) = (rankedMasses m k : ℝ)
  rw [← NNReal.coe_pow]
  exact congrArg Subtype.val (NNReal.rpow_inv_natCast_pow _ (by norm_num : 3 ≠ 0))

private theorem summable_rootRanked_cube {J : Type*} {m : J → ℝ≥0} (hm : Summable m) :
    Summable fun k => rootRanked m k ^ 3 := by
  have h : Summable fun k => (rankedMasses m k : ℝ) :=
    NNReal.summable_coe.2 (summable_rankedMasses hm)
  exact h.congr fun k => (rootRanked_cube m k).symm

private theorem antitone_rootRanked {J : Type*} (m : J → ℝ≥0) : Antitone (rootRanked m) := by
  intro i j hij
  exact Real.rpow_le_rpow (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.2 (antitone_rankedMasses hij)) (by positivity)

/-- The explicit decreasing rearrangement obtained by ranking the cubes. -/
private noncomputable def rankedOfCubes {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) : Ell3Dec := by
  have hm : Summable (cubes x hx) := by
    apply NNReal.summable_coe.1
    change Summable fun j => x j ^ 3
    exact hsum
  have hmem : Memℓp (rootRanked (cubes x hx)) 3 := by
    apply memℓp_gen
    have hs := summable_rootRanked_cube hm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (rootRanked_nonneg _ _), cubes] using hs
  exact ⟨⟨rootRanked (cubes x hx), hmem⟩, antitone_rootRanked _, rootRanked_nonneg _⟩

private theorem rankedOfCubes_apply {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) (k : ℕ) :
    rankedOfCubes x hx hsum k = rootRanked (cubes x hx) k := by
  rfl

private theorem rankedOfCubes_spec {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) (a : ℝ) (ha : 0 < a) :
    {i | a < rankedOfCubes x hx hsum i}.encard = {j | a < x j}.encard := by
  have hm : Summable (cubes x hx) := by
    apply NNReal.summable_coe.1
    change Summable fun j => x j ^ 3
    exact hsum
  let r : ℝ≥0 := ⟨a ^ 3, pow_nonneg ha.le 3⟩
  have hr : 0 < r := by
    exact pow_pos ha 3
  have hcount := exceedance_rankedMasses hm hr
  rw [show {i | a < rankedOfCubes x hx hsum i} =
      {i | r < rankedMasses (cubes x hx) i} by
    ext i
    change a < rootRanked (cubes x hx) i ↔ r < rankedMasses (cubes x hx) i
    change a < rootRanked (cubes x hx) i ↔ a ^ 3 < (rankedMasses (cubes x hx) i : ℝ)
    rw [← rootRanked_cube]
    exact (pow_lt_pow_iff_left₀ ha.le (rootRanked_nonneg _ _) (by norm_num : 3 ≠ 0)).symm]
  unfold exceedance at hcount
  rw [hcount]
  congr 1
  ext j
  change (r < cubes x hx j) ↔ (a < x j)
  change (a ^ 3 < x j ^ 3) ↔ (a < x j)
  exact pow_lt_pow_iff_left₀ ha.le (hx j) (by norm_num : 3 ≠ 0)

/-- Existence of the representative characterized by strict threshold counts. -/
theorem exists_ranked_spec {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) :
    ∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard :=
  ⟨rankedOfCubes x hx hsum, rankedOfCubes_spec x hx hsum⟩

/-- `ranked` has the threshold-count specification for cube-summable nonnegative families. -/
theorem ranked_spec {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) (a : ℝ) (ha : 0 < a) :
    {i | a < ranked x i}.encard = {j | a < x j}.encard := by
  classical
  unfold ranked
  split_ifs with h
  · exact h.choose_spec a ha
  · exact (h (exists_ranked_spec x hx hsum)).elim

/-- An antitone nonnegative sequence is determined by its strict positive-threshold counts. -/
theorem Ell3Dec.ext_of_threshold_counts {y z : Ell3Dec}
    (h : ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {i | a < z i}.encard) : y = z := by
  apply DFunLike.ext
  intro i
  apply le_antisymm
  · by_contra hyz
    have hyz' : z i < y i := lt_of_not_ge hyz
    obtain ⟨a, hza, hay⟩ := exists_between hyz'
    have ha : 0 < a := (z.2.2 i).trans_lt hza
    have hlo : (i + 1 : ℕ∞) ≤ {k | a < y k}.encard := by
      calc
        (i + 1 : ℕ∞) = {k | k < i + 1}.encard := by rw [Nat.encard_range]; norm_num
        _ ≤ {k | a < y k}.encard := by
          apply encard_mono
          intro k hk
          change k < i + 1 at hk
          exact hay.trans_le (y.2.1 (Nat.le_of_lt_succ hk))
    have hhi : {k | a < z k}.encard ≤ (i : ℕ∞) := by
      calc
        {k | a < z k}.encard ≤ {k | k < i}.encard := by
          apply encard_mono
          intro k hk
          change a < z k at hk
          change k < i
          by_contra hik
          have hzk : z k ≤ z i := z.2.1 (Nat.le_of_not_gt hik)
          linarith
        _ = (i : ℕ∞) := by rw [Nat.encard_range]
    have hbad : (i + 1 : ℕ∞) ≤ (i : ℕ∞) := by
      rw [h a ha] at hlo
      exact hlo.trans hhi
    have hbad' : i + 1 ≤ i := by exact_mod_cast hbad
    exact Nat.not_succ_le_self i hbad'
  · by_contra hzy
    have hzy' : y i < z i := lt_of_not_ge hzy
    obtain ⟨a, hya, haz⟩ := exists_between hzy'
    have ha : 0 < a := (y.2.2 i).trans_lt hya
    have hlo : (i + 1 : ℕ∞) ≤ {k | a < z k}.encard := by
      calc
        (i + 1 : ℕ∞) = {k | k < i + 1}.encard := by rw [Nat.encard_range]; norm_num
        _ ≤ {k | a < z k}.encard := by
          apply encard_mono
          intro k hk
          change k < i + 1 at hk
          exact haz.trans_le (z.2.1 (Nat.le_of_lt_succ hk))
    have hhi : {k | a < y k}.encard ≤ (i : ℕ∞) := by
      calc
        {k | a < y k}.encard ≤ {k | k < i}.encard := by
          apply encard_mono
          intro k hk
          change a < y k at hk
          change k < i
          by_contra hik
          have hyk : y k ≤ y i := y.2.1 (Nat.le_of_not_gt hik)
          linarith
        _ = (i : ℕ∞) := by rw [Nat.encard_range]
    have hbad : (i + 1 : ℕ∞) ≤ (i : ℕ∞) := by
      rw [← h a ha] at hlo
      exact hlo.trans hhi
    have hbad' : i + 1 ≤ i := by exact_mod_cast hbad
    exact Nat.not_succ_le_self i hbad'

/-- The representative having the threshold-count specification is unique. -/
theorem ranked_eq_of_spec {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) {y : Ell3Dec}
    (hy : ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard) : ranked x = y := by
  apply Ell3Dec.ext_of_threshold_counts
  intro a ha
  exact (ranked_spec x hx hsum a ha).trans (hy a ha).symm

/-- Ranking preserves the sum of cubes. -/
theorem tsum_ranked_cube {J : Type*} (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) :
    (∑' i, ranked x i ^ 3) = ∑' j, x j ^ 3 := by
  rw [ranked_eq_of_spec x hx hsum (rankedOfCubes_spec x hx hsum)]
  have hm : Summable (cubes x hx) := by
    apply NNReal.summable_coe.1
    change Summable fun j => x j ^ 3
    exact hsum
  calc
    (∑' i, rankedOfCubes x hx hsum i ^ 3) = ∑' i, rootRanked (cubes x hx) i ^ 3 := rfl
    _ = ∑' i, (rankedMasses (cubes x hx) i : ℝ) := tsum_congr fun i => rootRanked_cube _ _
    _ = ∑' j, (cubes x hx j : ℝ) := tsum_coe_rankedMasses hm
    _ = ∑' j, x j ^ 3 := rfl

/-- Ranking is invariant under a bijection of the index type. -/
theorem ranked_comp_equiv {I J : Type*} (e : I ≃ J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) : ranked (x ∘ e) = ranked x := by
  have hsum' : Summable fun i => x (e i) ^ 3 := e.summable_iff.2 hsum
  apply ranked_eq_of_spec _ (fun i => hx (e i)) hsum'
  intro a ha
  rw [ranked_spec x hx hsum a ha]
  rw [show {j : I | a < x (e j)} = e ⁻¹' {j : J | a < x j} from rfl]
  exact (encard_preimage_of_bijective e.bijective {j | a < x j}).symm

/-- Ranking is unchanged by extending the family by zeros along an injection. -/
theorem ranked_extend {I J : Type*} (e : I → J) (he : Function.Injective e) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : Summable fun i => x i ^ 3) :
    ranked (Function.extend e x 0) = ranked x := by
  classical
  let z : J → ℝ := Function.extend e x 0
  have hz (j : J) : 0 ≤ z j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simpa only [z, he.extend_apply] using hx i
    · simp only [z, Function.extend_apply' _ _ _ hj, Pi.zero_apply]
      exact le_rfl
  have hz' (j : J) (hj : j ∉ Set.range e) : z j = 0 := by
    exact Function.extend_apply' _ _ _ hj
  have hsumz : Summable fun j => z j ^ 3 := by
    apply (he.summable_iff (fun j hj => by rw [hz' j hj]; norm_num)).1
    convert hsum using 1
    ext i
    simp only [Function.comp_apply, z, he.extend_apply]
  apply ranked_eq_of_spec z hz hsumz
  intro a ha
  rw [ranked_spec x hx hsum a ha]
  have hset : {j | a < z j} = e '' {i | a < x i} := by
    ext j
    constructor
    · intro hj
      change a < z j at hj
      have hj' : j ∈ Set.range e := by
        by_contra hj'
        rw [hz' j hj'] at hj
        linarith
      obtain ⟨i, rfl⟩ := hj'
      exact ⟨i, by change a < x i; simpa only [z, he.extend_apply] using hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      change a < x i at hi
      change a < z (e i)
      simpa only [z, he.extend_apply] using hi
  rw [hset, he.encard_image]

/-- If no representative has the threshold-count specification, `ranked` takes its default value. -/
theorem ranked_eq_zero_of_not_exists {J : Type*} (x : J → ℝ)
    (h : ¬∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard) :
    ranked x = 0 := by
  classical
  simp only [ranked, h, ↓reduceDIte]

private theorem tupleSort_cubes {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Tuple.sort (cubes x hx) = Tuple.sort x := by
  symm
  apply Tuple.eq_sort_iff.2
  constructor
  · intro i j hij
    exact pow_le_pow_left₀ (hx _) (Tuple.monotone_sort x hij) 3
  · intro i j hij heq
    apply ((Tuple.eq_sort_iff.1 (rfl : Tuple.sort x = Tuple.sort x)).2 i j hij)
    exact (pow_left_inj₀ (hx _) (hx _) (by norm_num : 3 ≠ 0)).1
      (congrArg (fun r : ℝ≥0 => (r : ℝ)) heq)

/-- On a finite family, `ranked` agrees with descending tuple sorting, padded by zero. -/
theorem ranked_fin_apply {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : Summable fun i => x i ^ 3) (k : ℕ) :
    ranked x k = if hk : k < n then x (Tuple.sort x (Fin.rev ⟨k, hk⟩)) else 0 := by
  rw [ranked_eq_of_spec x hx hsum (rankedOfCubes_spec x hx hsum)]
  rw [rankedOfCubes_apply, rootRanked, rankedMasses_fin]
  simp only [tupleSort_cubes x hx]
  split_ifs with hk
  · exact congrArg Subtype.val
      (NNReal.pow_rpow_inv_natCast ⟨x (Tuple.sort x (Fin.rev ⟨k, hk⟩)), hx _⟩ (by norm_num))
  · simp

end NodeB2

end PlanarMapsGrowthFragmentations
