/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3FiniteDistance
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Ranking is a contraction

We show that `ranked x = 0` when the cubes of the nonnegative family `x` are not summable, and that
`dist (ranked x) (ranked y) ^ 3 ≤ ∑' j, |x j - y j| ^ 3` for nonnegative cube-summable families over
any index type. The infinite case follows from the finite one by truncation to finite sets.

The tail `cubeTail F x = ∑_{j ∉ F} x_j³` takes its values in `[0, ∞]`, so that a finite bound on it
contains the summability of the cubes. The main quantitative estimate is
`dist_ranked_cube_le_of_cubeTail_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

variable {J : Type*}

/-! ## Threshold counts -/

/-- The `i`-th term of an element of `ℓ³↓` exceeds `a` if and only if at least `i + 1` terms do. -/
theorem Ell3Dec.lt_apply_iff (y : Ell3Dec) (a : ℝ) (i : ℕ) :
    a < y i ↔ ((i + 1 : ℕ) : ℕ∞) ≤ {k | a < y k}.encard := by
  constructor
  · intro h
    rw [← Nat.encard_range (i + 1)]
    apply encard_mono
    intro k hk
    exact h.trans_le (y.2.1 (Nat.le_of_lt_succ hk))
  · intro h
    by_contra hi
    have hle : {k | a < y k}.encard ≤ (i : ℕ∞) := by
      rw [← Nat.encard_range i]
      apply encard_mono
      intro k hk
      by_contra hik
      exact hi (lt_of_lt_of_le hk (y.2.1 (Nat.le_of_not_gt hik)))
    have hbad : i + 1 ≤ i := by exact_mod_cast h.trans hle
    exact Nat.not_succ_le_self i hbad

/-- Comparison of threshold counts gives comparison of all coordinates. -/
theorem Ell3Dec.le_of_threshold_counts {y z : Ell3Dec}
    (h : ∀ a : ℝ, 0 < a → {i | a < y i}.encard ≤ {i | a < z i}.encard) (i : ℕ) : y i ≤ z i := by
  by_contra hlt
  obtain ⟨a, hza, hay⟩ := exists_between (lt_of_not_ge hlt)
  have ha : 0 < a := (z.2.2 i).trans_lt hza
  exact lt_asymm hza ((Ell3Dec.lt_apply_iff z a i).2
    (((Ell3Dec.lt_apply_iff y a i).1 hay).trans (h a ha)))

/-- Coordinates of the ranking in terms of the threshold counts of the family. -/
theorem lt_ranked_apply_iff (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hsum : Summable fun j => x j ^ 3)
    {a : ℝ} (ha : 0 < a) (i : ℕ) :
    a < ranked x i ↔ ((i + 1 : ℕ) : ℕ∞) ≤ {j | a < x j}.encard := by
  rw [Ell3Dec.lt_apply_iff, ranked_spec x hx hsum a ha]

private theorem dite_choose_congr (P Q : Ell3Dec → Prop) (h : P = Q) :
    (open Classical in if h : ∃ y, P y then h.choose else (0 : Ell3Dec)) =
      (open Classical in if h : ∃ y, Q y then h.choose else (0 : Ell3Dec)) := by
  subst h
  rfl

/-- Two families with the same counts above positive thresholds have the same ranking. -/
theorem ranked_congr {I : Type*} (x : I → ℝ) (y : J → ℝ)
    (h : ∀ a : ℝ, 0 < a → {i | a < x i}.encard = {j | a < y j}.encard) : ranked x = ranked y := by
  unfold ranked
  apply dite_choose_congr
  funext z
  apply propext
  exact forall₂_congr fun a ha => by rw [h a ha]

/-- Negative terms play no role in the ranking. -/
theorem ranked_max_zero (x : J → ℝ) : ranked (fun j => max (x j) 0) = ranked x := by
  apply ranked_congr
  intro a ha
  congr 1
  ext j
  simp only [mem_ofPred_eq, lt_max_iff, not_lt_of_gt ha, or_false]

/-! ## Truncation to a finite set -/

private theorem indicator_nonneg' (F : Finset J) {x : J → ℝ} (hx : ∀ j, 0 ≤ x j) (j : J) :
    0 ≤ (F : Set J).indicator x j :=
  indicator_nonneg (fun j _ => hx j) j

private theorem indicator_cube (F : Finset J) (x : J → ℝ) (j : J) :
    (F : Set J).indicator x j ^ 3 = (F : Set J).indicator (fun j => x j ^ 3) j := by
  classical
  by_cases hj : j ∈ (F : Set J)
  · simp only [indicator_of_mem hj]
  · simp only [indicator_of_notMem hj]
    norm_num

/-- The cubes of a family with finite support are summable. -/
theorem summable_indicator_cube (F : Finset J) (x : J → ℝ) :
    Summable fun j => (F : Set J).indicator x j ^ 3 := by
  apply summable_of_ne_finset_zero (s := F)
  intro j hj
  rw [indicator_of_notMem (by simpa using hj)]
  norm_num

/-- The sum of the cubes of the truncated family. -/
theorem tsum_indicator_cube (F : Finset J) (x : J → ℝ) :
    ∑' j, (F : Set J).indicator x j ^ 3 = ∑ j ∈ F, x j ^ 3 := by
  simp only [indicator_cube]
  exact (Finset.tsum_subtype' F fun j => x j ^ 3).symm ▸ (tsum_subtype (F : Set J) _).symm

/-- Ranking the truncation to `F` is ranking the restriction to `F`. -/
theorem ranked_indicator (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ranked ((F : Set J).indicator x) = ranked fun j : F => x j := by
  rw [← ranked_extend (Subtype.val : F → J) Subtype.val_injective (fun j : F => x j)
    (fun j => hx j) (summable_of_ne_finset_zero (s := Finset.univ) (by simp))]
  congr 1
  funext j
  by_cases hj : j ∈ F
  · rw [indicator_of_mem (by simpa using hj)]
    exact (Subtype.val_injective.extend_apply (fun j : F => x j) 0 (⟨j, hj⟩ : F)).symm
  · rw [indicator_of_notMem (by simpa using hj), Function.extend_apply' _ _ _ (by simpa using hj)]
    rfl

/-- The contraction property for the truncations to a finite set. -/
theorem dist_ranked_indicator_cube_le (F : Finset J) (x y : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    dist (ranked ((F : Set J).indicator x)) (ranked ((F : Set J).indicator y)) ^ 3 ≤
      ∑ j ∈ F, |x j - y j| ^ 3 := by
  rw [ranked_indicator F x hx, ranked_indicator F y hy,
    ← Finset.sum_coe_sort F fun j => |x j - y j| ^ 3]
  exact dist_ranked_cube_le_fintype _ _ (fun j => hx j) fun j => hy j

/-- If `0 ≤ y ≤ x`, the cubed distance of the rankings is at most `∑ x_j³ - ∑ y_j³`. -/
theorem dist_ranked_cube_le_of_le (x y : J → ℝ) (hy : ∀ j, 0 ≤ y j) (hyx : ∀ j, y j ≤ x j)
    (hsum : Summable fun j => x j ^ 3) :
    dist (ranked x) (ranked y) ^ 3 ≤ ∑' j, x j ^ 3 - ∑' j, y j ^ 3 := by
  have hx (j : J) : 0 ≤ x j := (hy j).trans (hyx j)
  have hsumy : Summable fun j => y j ^ 3 :=
    hsum.of_nonneg_of_le (fun j => pow_nonneg (hy j) 3) fun j => pow_le_pow_left₀ (hy j) (hyx j) 3
  have hle (i : ℕ) : ranked y i ≤ ranked x i := by
    apply Ell3Dec.le_of_threshold_counts
    intro a ha
    rw [ranked_spec x hx hsum a ha, ranked_spec y hy hsumy a ha]
    exact encard_mono fun j hj => lt_of_lt_of_le hj (hyx j)
  have hterm (i : ℕ) : |ranked x i - ranked y i| ^ 3 ≤ ranked x i ^ 3 - ranked y i ^ 3 := by
    have hv : 0 ≤ ranked y i := (ranked y).2.2 i
    have hu : 0 ≤ ranked x i := (ranked x).2.2 i
    have huv : 0 ≤ ranked x i - ranked y i := sub_nonneg.2 (hle i)
    rw [abs_of_nonneg huv]
    nlinarith [mul_nonneg (mul_nonneg hu hv) huv]
  have hs := (summable_cube (ranked x)).sub (summable_cube (ranked y))
  rw [dist_cube, ← tsum_ranked_cube x hx hsum, ← tsum_ranked_cube y hy hsumy,
    ← (summable_cube (ranked x)).tsum_sub (summable_cube (ranked y))]
  exact (hs.of_nonneg_of_le (fun i => by positivity) hterm).tsum_le_tsum hterm hs

/-- The rankings of the finite truncations converge to the ranking of the family. -/
theorem tendsto_ranked_indicator (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) :
    Tendsto (fun F : Finset J => ranked ((F : Set J).indicator x)) atTop (𝓝 (ranked x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun F : Finset J => ∑ j ∈ F, x j ^ 3) atTop (𝓝 (∑' j, x j ^ 3)) :=
    hsum.hasSum
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self (∑' j, x j ^ 3) (pow_pos hε 3)))]
    with F hF
  rw [dist_comm]
  have h := dist_ranked_cube_le_of_le x ((F : Set J).indicator x) (indicator_nonneg' F hx)
    (fun j => indicator_le_self' (fun j _ => hx j) j) hsum
  rw [tsum_indicator_cube] at h
  exact lt_of_pow_lt_pow_left₀ 3 hε.le (by linarith)

/-! ## Families whose cubes are not summable -/

/-- If some element of `ℓ³↓` has the threshold counts of `x`, the cubes of `x` are summable. -/
theorem summable_of_threshold_counts (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (y : Ell3Dec)
    (h : ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard) :
    Summable fun j => x j ^ 3 := by
  refine summable_of_sum_le (c := ∑' i, y i ^ 3) (fun j => pow_nonneg (hx j) 3) fun F => ?_
  have hF := summable_indicator_cube F x
  rw [← tsum_indicator_cube, ← tsum_ranked_cube _ (indicator_nonneg' F hx) hF]
  refine (summable_cube _).tsum_le_tsum (fun i => ?_) (summable_cube y)
  refine pow_le_pow_left₀ ((ranked _).2.2 i) (Ell3Dec.le_of_threshold_counts (fun a ha => ?_) i) 3
  rw [ranked_spec _ (indicator_nonneg' F hx) hF a ha, h a ha]
  exact encard_mono fun j hj => lt_of_lt_of_le hj (indicator_le_self' (fun j _ => hx j) j)

/-- A nonnegative family has a ranking in `ℓ³↓` if and only if its cubes are summable. -/
theorem exists_ranked_spec_iff (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard) ↔
      Summable fun j => x j ^ 3 :=
  ⟨fun ⟨y, hy⟩ => summable_of_threshold_counts x hx y hy, exists_ranked_spec x hx⟩

/-- If the cubes of the nonnegative family `x` are not summable, `ranked x = 0`. -/
theorem ranked_eq_zero_of_not_summable (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (h : ¬Summable fun j => x j ^ 3) : ranked x = 0 :=
  ranked_eq_zero_of_not_exists x (mt (exists_ranked_spec_iff x hx).1 h)

/-! ## The contraction property -/

private theorem abs_sub_cube_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u - v| ^ 3 ≤ u ^ 3 + v ^ 3 := by
  have hu3 := pow_nonneg hu 3
  have hv3 := pow_nonneg hv 3
  rcases le_total u v with h | h
  · have : |u - v| ≤ v := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith [pow_le_pow_left₀ (abs_nonneg _) this 3]
  · have : |u - v| ≤ u := by rw [abs_of_nonneg (by linarith)]; linarith
    linarith [pow_le_pow_left₀ (abs_nonneg _) this 3]

/-- The cubes of the differences of two nonnegative cube-summable families are summable. -/
theorem summable_abs_sub_cube (x y : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hsumx : Summable fun j => x j ^ 3) (hsumy : Summable fun j => y j ^ 3) :
    Summable fun j => |x j - y j| ^ 3 :=
  (hsumx.add hsumy).of_nonneg_of_le (fun _ => by positivity)
    fun j => abs_sub_cube_le (hx j) (hy j)

/-- **Ranking is a contraction** for the `ℓ³` distance. -/
theorem dist_ranked_cube_le (x y : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hsumx : Summable fun j => x j ^ 3) (hsumy : Summable fun j => y j ^ 3) :
    dist (ranked x) (ranked y) ^ 3 ≤ ∑' j, |x j - y j| ^ 3 := by
  refine le_of_tendsto (((tendsto_ranked_indicator x hx hsumx).dist
    (tendsto_ranked_indicator y hy hsumy)).pow 3) (Eventually.of_forall fun F => ?_)
  exact (dist_ranked_indicator_cube_le F x y hx hy).trans
    ((summable_abs_sub_cube x y hx hy hsumx hsumy).sum_le_tsum F fun _ _ => by positivity)

/-! ## Tails -/

/-- The tail `∑_{j ∉ F} x_j³`, with values in `[0, ∞]`. -/
noncomputable def cubeTail (F : Finset J) (x : J → ℝ) : ℝ≥0∞ :=
  ∑' j : {j // j ∉ F}, ENNReal.ofReal (x j ^ 3)

/-- The tail decreases when the finite set grows. -/
theorem cubeTail_anti (x : J → ℝ) : Antitone fun F : Finset J => cubeTail F x := by
  intro F G hFG
  let e : {j // j ∉ G} → {j // j ∉ F} := fun j => ⟨j, fun hj => j.2 (hFG hj)⟩
  have he : Function.Injective e := fun i j hij => Subtype.ext (congrArg (fun k => k.1) hij)
  exact ENNReal.tsum_comp_le_tsum_of_injective he fun j => ENNReal.ofReal (x j ^ 3)

/-- A family with a finite tail has summable cubes. -/
theorem summable_of_cubeTail_ne_top (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (h : cubeTail F x ≠ ∞) : Summable fun j => x j ^ 3 := by
  rw [← Finset.summable_compl_iff F]
  refine (ENNReal.summable_toReal h).congr fun j => ?_
  exact ENNReal.toReal_ofReal (pow_nonneg (hx j) 3)

/-- For cube-summable families the tail is the real tail sum. -/
theorem cubeTail_eq_ofReal (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) :
    cubeTail F x = ENNReal.ofReal (∑' j : {j // j ∉ F}, x j ^ 3) :=
  (ENNReal.ofReal_tsum_of_nonneg (f := fun j : {j // j ∉ F} => x j ^ 3)
    (fun j => pow_nonneg (hx j) 3) ((Finset.summable_compl_iff F).2 hsum)).symm

/-- If the cubes of all the families `x i` are dominated by one summable family, their tails are
uniformly small. -/
theorem exists_forall_cubeTail_le_of_dominated {ι : Type*} (x : ι → J → ℝ) (b : J → ℝ)
    (hb : Summable b) (hxb : ∀ i j, x i j ^ 3 ≤ b j) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset J, ∀ i, cubeTail F (x i) ≤ ENNReal.ofReal ε := by
  have h := ENNReal.tendsto_tsum_compl_atTop_zero hb.tsum_ofReal_ne_top
  obtain ⟨F, hF⟩ := (h.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨F, fun i => le_trans ?_ hF⟩
  exact ENNReal.tsum_le_tsum fun j : {j // j ∉ F} => ENNReal.ofReal_le_ofReal (hxb i j)

/-- **Quantitative truncation.** The cubed distance of the rankings is at most the cubed distance on
the finite set `F` plus the two tails outside `F`. -/
theorem dist_ranked_cube_le_of_cubeTail_le (F : Finset J) (x y : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (htx : cubeTail F x ≤ ENNReal.ofReal ε) (hty : cubeTail F y ≤ ENNReal.ofReal δ) :
    dist (ranked x) (ranked y) ^ 3 ≤ ∑ j ∈ F, |x j - y j| ^ 3 + ε + δ := by
  have hsumx := summable_of_cubeTail_ne_top F x hx (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htx)
  have hsumy := summable_of_cubeTail_ne_top F y hy (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hty)
  rw [cubeTail_eq_ofReal F x hx hsumx, ENNReal.ofReal_le_ofReal_iff hε] at htx
  rw [cubeTail_eq_ofReal F y hy hsumy, ENNReal.ofReal_le_ofReal_iff hδ] at hty
  have hd := summable_abs_sub_cube x y hx hy hsumx hsumy
  have hsx := (Finset.summable_compl_iff F).2 hsumx
  have hsy := (Finset.summable_compl_iff F).2 hsumy
  have htail : ∑' j : {j // j ∉ F}, |x j - y j| ^ 3 ≤
      ∑' j : {j // j ∉ F}, x j ^ 3 + ∑' j : {j // j ∉ F}, y j ^ 3 := by
    rw [← hsx.tsum_add hsy]
    exact ((Finset.summable_compl_iff F).2 hd).tsum_le_tsum
      (fun j => abs_sub_cube_le (hx j) (hy j)) (hsx.add hsy)
  have h := dist_ranked_cube_le x y hx hy hsumx hsumy
  rw [← hd.sum_add_tsum_subtype_compl F] at h
  linarith

/-- The distance between the ranking and the ranking of the truncation to `F`. -/
theorem dist_ranked_indicator_cube_le_of_cubeTail_le (F : Finset J) (x : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) {ε : ℝ} (hε : 0 ≤ ε) (htx : cubeTail F x ≤ ENNReal.ofReal ε) :
    dist (ranked x) (ranked ((F : Set J).indicator x)) ^ 3 ≤ ε := by
  have hz : cubeTail F ((F : Set J).indicator x) ≤ ENNReal.ofReal 0 := by
    refine (ENNReal.tsum_eq_zero.2 fun j => ?_).le.trans zero_le
    rw [indicator_of_notMem (by simpa using j.2)]
    norm_num
  have h := dist_ranked_cube_le_of_cubeTail_le F x _ hx (indicator_nonneg' F hx) hε le_rfl htx hz
  rw [Finset.sum_eq_zero fun j hj => by rw [indicator_of_mem (by simpa using hj)]; norm_num] at h
  linarith

end NodeB2

end PlanarMapsGrowthFragmentations
