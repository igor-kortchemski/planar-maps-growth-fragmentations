/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.PoissonCharacterizationMultiple
public import BGW.Skorokhod.StepApprox
public import PlanarMapsGrowthFragmentations.Limit.JumpsBasic

/-!
# Sampling càdlàg jumps on uniform grids
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations.Xi

/-- The grid interval containing a time (s) in ((0,T]). -/
noncomputable def jumpGridCell {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) (n : ℕ) : Fin (n + 1) :=
  (exists_grid_box (Nat.succ_ne_zero n) hs).choose

theorem jumpGridCell_mem {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) (n : ℕ) :
    s ∈ Ioc (pointGridTime T (n + 1) (jumpGridCell hs n))
      (pointGridTime T (n + 1) ((jumpGridCell hs n).val + 1)) :=
  (exists_grid_box (Nat.succ_ne_zero n) hs).choose_spec

/-- The left and right grid endpoints converge to the enclosed time from the appropriate sides. -/
theorem tendsto_jumpGridCell {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
    Tendsto (fun n => pointGridTime T (n + 1) (jumpGridCell hs n)) atTop (𝓝[<] s) ∧
    Tendsto (fun n => pointGridTime T (n + 1) ((jumpGridCell hs n).val + 1))
      atTop (𝓝[≥] s) := by
  let L (n : ℕ) := pointGridTime T (n + 1) (jumpGridCell hs n)
  let R (n : ℕ) := pointGridTime T (n + 1) ((jumpGridCell hs n).val + 1)
  have hL (n : ℕ) : L n < s := (jumpGridCell_mem hs n).1
  have hR (n : ℕ) : s ≤ R n := (jumpGridCell_mem hs n).2
  have hd (n : ℕ) : dist (L n) s ≤ (T : ℝ) / (n + 1) ∧
      dist (R n) s ≤ (T : ℝ) / (n + 1) := by
    have hwidth : (R n : ℝ) - L n = (T : ℝ) / (n + 1) := by
      rw [← NNReal.coe_sub ((hL n).le.trans (hR n))]
      change ((pointGridTime T (n + 1) ((jumpGridCell hs n).val + 1) -
        pointGridTime T (n + 1) (jumpGridCell hs n) : ℝ≥0) : ℝ) = _
      rw [pointGridTime_width T (Nat.succ_ne_zero n)]
      push_cast
      rfl
    change dist (L n : ℝ) (s : ℝ) ≤ _ ∧ dist (R n : ℝ) (s : ℝ) ≤ _
    have hl : (L n : ℝ) ≤ s := (hL n).le
    have hr : (s : ℝ) ≤ R n := hR n
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr hr), ← hwidth]
    constructor <;> linarith
  have he : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hL⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hR⟩⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).1) he)
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).2) he)

/-- Increments across the grid cell enclosing a time converge to its signed jump. -/
theorem tendsto_increment_jumpGridCell {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
    Tendsto (fun n => f (pointGridTime T (n + 1) ((jumpGridCell hs n).val + 1)) -
      f (pointGridTime T (n + 1) (jumpGridCell hs n))) atTop (𝓝 (signedJump f s)) :=
  ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous s)).tendsto.comp
    (tendsto_jumpGridCell hs).2).sub
      ((hf.tendsto_nhdsLT_leftLim s).comp (tendsto_jumpGridCell hs).1)

private theorem eventually_cells_injective {T : ℝ≥0} (S : Finset (Ioc 0 T)) :
    ∀ᶠ n in atTop, Set.InjOn (fun s : Ioc 0 T => jumpGridCell s.2 n) (↑S : Set (Ioc 0 T)) := by
  have hm : Tendsto (fun n : ℕ => T / (n + 1 : ℝ≥0)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul T
  apply S.finite_toSet.eventually_all.mpr
  intro s _
  apply S.finite_toSet.eventually_all.mpr
  intro t _
  by_cases h : s = t
  · exact Eventually.of_forall fun _ _ => h
  have hst : (s : ℝ≥0) ≠ t := fun e => h (Subtype.ext e)
  have hsep : 0 < max ((s : ℝ≥0) - t) ((t : ℝ≥0) - s) := by
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact (tsub_pos_of_lt hlt).trans_le (le_max_right _ _)
    · exact (tsub_pos_of_lt hlt).trans_le (le_max_left _ _)
  filter_upwards [hm.eventually_lt_const hsep] with n hn he
  have hs := jumpGridCell_mem s.2 n
  have ht := jumpGridCell_mem t.2 n
  rw [← he] at ht
  have hle : max ((s : ℝ≥0) - t) ((t : ℝ≥0) - s) ≤ T / (n + 1 : ℝ≥0) := by
    rw [← Nat.cast_succ, ← pointGridTime_width T (Nat.succ_ne_zero n)
      (i := (jumpGridCell s.2 n).val)]
    exact max_le (tsub_le_tsub hs.2 ht.1.le) (tsub_le_tsub ht.2 hs.1.le)
  exact (not_lt_of_ge hle hn).elim

private theorem exists_smallOscillation_nodes {T : ℝ≥0} (f : DLoc)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Ioc 0 T), ∀ a b : ℝ≥0, a < b → b ≤ T →
      (∀ s ∈ S, (s : ℝ≥0) ∉ Ioc a b) → dist (f.1 a) (f.1 b) < ε := by
  classical
  obtain ⟨p, hp0, _, ⟨m, hm⟩, hosc⟩ :=
    exists_small_oscillation_partition (DLoc.restrict T f) T.coe_nonneg hε
  let v (k : ℕ) : ℝ≥0 := ⟨p k, (p k).2.1⟩
  let S : Finset (Ioc 0 T) := (Finset.range (m + 1)).biUnion fun k =>
    if h : v k ∈ Ioc 0 T then {⟨v k, h⟩} else ∅
  refine ⟨S, fun a b hab hb hmiss => ?_⟩
  have hm' : v m = T := Subtype.ext (hm m le_rfl)
  let hex : ∃ k, a < v k := ⟨m, hm'.symm ▸ hab.trans_le hb⟩
  let k := Nat.find hex
  have hk : a < v k := Nat.find_spec hex
  have hkm : k ≤ m := Nat.find_min' hex (hm'.symm ▸ hab.trans_le hb)
  have hv0 : v 0 = 0 := Subtype.ext (congrArg (fun x : Icc (0 : ℝ) (T : ℝ) => (x : ℝ)) hp0)
  have hk₀ : k ≠ 0 := by
    intro he
    rw [he, hv0] at hk
    exact (not_lt_of_ge zero_le) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  have hja : v j ≤ a := le_of_not_gt (Nat.find_min hex (by omega))
  have hkS : v k ∈ Ioc 0 T := ⟨zero_le.trans_lt hk, (p k).2.2⟩
  have hkS' : (⟨v k, hkS⟩ : Ioc 0 T) ∈ S :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp [hkS]⟩
  have hbk : b < v k := lt_of_not_ge (fun h => hmiss _ hkS' ⟨hk, h⟩)
  let a' : Icc (0 : ℝ) (T : ℝ) := ⟨a, a.2, hab.le.trans hb⟩
  let b' : Icc (0 : ℝ) (T : ℝ) := ⟨b, b.2, hb⟩
  have hbk' : b < v (j + 1) := by simpa only [hj] using hbk
  exact hosc j a' b' hja (hab.trans hbk') (hja.trans hab.le) hbk'

/-- On any compact horizon, continuous tests vanishing near zero have grid sums converging
to the marked jump sum, including a possible jump at the right endpoint. -/
theorem tendsto_gridSum_jumpSum (f : DLoc) {T : ℝ≥0} (hT : 0 < T)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [T2Space M]
    {H : ℝ≥0 × ℝ × ℝ → M} (hH : Continuous H)
    {ε : ℝ} (hε : 0 < ε) (hzero : ∀ s x z, |z| < ε → H (s, x, z) = 0) :
    Tendsto (fun n : ℕ => ∑ i : Fin (n + 1),
      H (pointGridTime T (n + 1) i, f.1 (pointGridTime T (n + 1) i),
        f.1 (pointGridTime T (n + 1) (i.val + 1)) - f.1 (pointGridTime T (n + 1) i)))
      atTop (𝓝 (∑' s : Ioc 0 T, H (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1))) := by
  classical
  obtain ⟨S, hS⟩ := exists_smallOscillation_nodes (T := T) f hε
  let U (n : ℕ) (i : Fin (n + 1)) :=
    H (pointGridTime T (n + 1) i, f.1 (pointGridTime T (n + 1) i),
      f.1 (pointGridTime T (n + 1) (i.val + 1)) - f.1 (pointGridTime T (n + 1) i))
  let V (s : Ioc 0 T) := H (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1)
  have hlim (s : Ioc 0 T) : Tendsto (fun n => U n (jumpGridCell s.2 n)) atTop (𝓝 (V s)) := by
    have hl := (tendsto_jumpGridCell s.2).1
    exact hH.continuousAt.tendsto.comp
      ((hl.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (((f.2.tendsto_nhdsLT_leftLim s.1).comp hl).prodMk_nhds
          (tendsto_increment_jumpGridCell f.2 s.2)))
  have hmiss (n : ℕ) (i : Fin (n + 1))
      (hi : ∀ s ∈ S, jumpGridCell s.2 n ≠ i) : U n i = 0 := by
    let a := pointGridTime T (n + 1) i
    let b := pointGridTime T (n + 1) (i.val + 1)
    have hab : a < b := by
      dsimp [a, b, pointGridTime]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast i.val.lt_succ_self)
        hT) (by positivity)
    have hb : b ≤ T := (pointGridTime_monotone T (Nat.succ_ne_zero n) i.isLt).trans_eq
      (pointGridTime_end T (Nat.succ_ne_zero n))
    have hnode (s : Ioc 0 T) (hs : s ∈ S) : (s : ℝ≥0) ∉ Ioc a b := by
      intro hx
      have hy := jumpGridCell_mem s.2 n
      rcases lt_or_gt_of_ne (hi s hs) with hlt | hlt
      · exact (not_lt_of_ge (hy.2.trans
          (pointGridTime_monotone T (Nat.succ_ne_zero n) hlt))) hx.1
      · exact (not_lt_of_ge (hx.2.trans
          (pointGridTime_monotone T (Nat.succ_ne_zero n) hlt))) hy.1
    apply hzero
    simpa [Real.dist_eq, abs_sub_comm] using hS a b hab hb hnode
  have hv (s : Ioc 0 T) (hs : s ∉ S) : V s = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hlim s) tendsto_const_nhds
    filter_upwards [eventually_cells_injective (insert s S)] with n hn
    apply hmiss
    intro u hu he
    exact hs ((hn (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _) he) ▸ hu)
  change Tendsto (fun n => ∑ i, U n i) atTop (𝓝 (∑' s, V s))
  rw [tsum_eq_sum (s := S) hv]
  refine (tendsto_finsetSum _ (fun s _ => hlim s)).congr' ?_
  filter_upwards [eventually_cells_injective S] with n hn
  rw [← Finset.sum_image (f := U n) hn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact hmiss n i fun s hs he => hi (Finset.mem_image.mpr ⟨s, hs, he⟩)

end PlanarMapsGrowthFragmentations.Xi
