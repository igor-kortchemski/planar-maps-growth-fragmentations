/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19PathwiseData
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockTwig
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockJumps
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19MatchedSplits

/-!
# Sampling coupled twig paths and matching their birth jumps
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Corollary18Node Proposition12Node LampertiPath Lemma17Node Twigs

/-- At the root, inverse sampling yields the height-indexed limit. -/
theorem CoupledTwig.sample_root {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {y : Ulam → ℝ≥0 → ℝ} (D : CoupledTwig A T p y [])
    (B : CoupledBirth A T p y [])
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y) :
    J1Tendsto (fun n t => (A.sizeAtHeight (T n) [] ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
      (cellAt (1 / 2) (2 * tTri / aTri) y []) := by
  let b := twigLimitHeight D.size (y [])
  let ζ := twigLifetime D.size (y [])
  let C := sSup ((fun t => (b t : ℝ≥0∞)) '' beforeAbsorption ζ)
  have hc : IsClockEndpoint ζ C b := isLUB_sSup _
  have hhy := hy.cadlag []
  have hclock := D.absoluteClock B
  simp only [birthTime, ENNReal.toNNReal_zero, zero_add] at hclock
  have hb₀ : b 0 = 0 := by simp [b, twigLimitHeight, lampertiHeight_zero hhy]
  have hsmall : SmallBeforeAbsorption ζ (cell (3 / 2) (2 * tTri) y []) := by
    rw [D.scaled_eq]
    exact smallBeforeAbsorption_scaled_twig D.size_pos hhy (hy.decay [])
  obtain ⟨hj, _⟩ := j1Tendsto_inverseSampling_with_marks
    (tendsto_twigRate_comp htop) (tendsto_sqrt_nat_comp htop)
    (fun n => absoluteHeight_mono A (T n) []) (cell_has_regular_path peelingSpeed_pos hy []).2.1
    D.peeling hclock (continuousOn_twigLimitHeight D.size_pos hhy) hb₀
    (strictMonoOn_twigLimitHeight D.size_pos hhy) hc (D.smallAfterEntrance hy) (fun _ => hsmall)
    (J := Empty) (s := fun e => e.elim) (i := fun _ e => e.elim)
    (fun e => e.elim) (fun e => e.elim)
  rw [(inverseClockPath_cell_and_birthAge hy hy' D.scaled_eq).1] at hj
  rw [cellAt_eq_fromBirth height_speed_pos hy']
  have hf : fromBirth (birthTime (1 / 2) (2 * tTri / aTri) y []).toNNReal
      (cell (1 / 2) (2 * tTri / aTri) y []) = cell (1 / 2) (2 * tTri / aTri) y [] := by
    funext t
    simp [birthTime, fromBirth]
  rw [hf]
  convert hj using 1
  funext n t
  simpa only [floor_sqrt_mul] using
    sizeAtHeight_root_eq_sampled hA (T n) (p n) (NNReal.sqrt (p n)) t

/-- The height age of a ranked daughter is the mother's centered height clock
read at the matched peeling jump. -/
theorem CoupledTwig.height_birthAge {A : PeelingAlgorithm} {T : ℕ → Triangulation}
    {p : ℕ → ℕ} {y : Ulam → ℝ≥0 → ℝ} {u : Ulam} {j : ℕ} {s : ℝ≥0}
    (D : CoupledTwig A T p y u)
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y)
    (hs : IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s) :
    birthAge (1 / 2) (2 * tTri / aTri) y (j :: u) =
      (twigLimitHeight D.size (y u) s : ℝ≥0∞) := by
  have hreg := cell_has_regular_path peelingSpeed_pos hy u
  obtain ⟨V, _, _, h0, _⟩ := hreg.2.2.2.1
  rw [(inverseClockPath_cell_and_birthAge hy hy' D.scaled_eq).2 j]
  have he : birthAge (3 / 2) (2 * tTri) y (j :: u) = (s : ℝ≥0∞) :=
    jumpTime_of_isRankedJump hreg.2.1 h0 hs
  rw [he, ENNReal.toNNReal_coe]

/-- At the daughter's birth, the mother's absolute clock equals the daughter's
absolute birth time. -/
theorem CoupledTwig.height_birthTime {A : PeelingAlgorithm} {T : ℕ → Triangulation}
    {p : ℕ → ℕ} {y : Ulam → ℝ≥0 → ℝ} {u : Ulam} {j : ℕ} {s : ℝ≥0}
    (D : CoupledTwig A T p y u)
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y)
    (hs : IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s) :
    (birthTime (1 / 2) (2 * tTri / aTri) y (j :: u)).toNNReal =
      (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal + twigLimitHeight D.size (y u) s := by
  rw [birthTime, D.height_birthAge hy hy' hs,
    ENNReal.toNNReal_add (birthTime_ne_top height_speed_pos hy' u) ENNReal.coe_ne_top,
    ENNReal.toNNReal_coe]

/-- At a coupled split the daughter admits an inverse-sampling clock that places
her limiting birth jump at her actual discrete activation layer. -/
theorem CoupledTwig.sample_daughter {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {y : Ulam → ℝ≥0 → ℝ} {u : Ulam} {j : ℕ} {s : ℝ≥0}
    (D : CoupledTwig A T p y u) (B : CoupledBirth A T p y u)
    (D' : CoupledTwig A T p y (j :: u)) (B' : CoupledBirth A T p y (j :: u))
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y)
    (hs : IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s)
    {k : ℕ → ℕ} (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfinite : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    (htime : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n)) atTop (𝓝 s)) :
    ∃ e : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => e n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t =>
        (A.sizeAtHeight (T n) (j :: u) ⌊√(p n : ℝ) * e n t⌋₊ : ℝ) / p n)
        (cellAt (1 / 2) (2 * tTri / aTri) y (j :: u)) atTop (Iic R)) ∧
      ∀ᶠ n in atTop, e n (birthTime (1 / 2) (2 * tTri / aTri) y (j :: u)).toNNReal =
        ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / NNReal.sqrt (p n) := by
  let d := (birthTime (1 / 2) (2 * tTri / aTri) y (j :: u)).toNNReal
  let b := twigLimitHeight D'.size (y (j :: u))
  let ζ := twigLifetime D'.size (y (j :: u))
  let C := sSup ((fun t => (b t : ℝ≥0∞)) '' beforeAbsorption ζ)
  have hhy := hy.cadlag (j :: u)
  have hb₀ : b 0 = 0 := by simp [b, twigLimitHeight, lampertiHeight_zero hhy]
  have hsmall : SmallBeforeAbsorption ζ (cell (3 / 2) (2 * tTri) y (j :: u)) := by
    rw [D'.scaled_eq]
    exact smallBeforeAbsorption_scaled_twig D'.size_pos hhy (hy.decay (j :: u))
  have hreg := cell_has_regular_path peelingSpeed_pos hy u
  obtain ⟨hs₀, hsl⟩ := rankedJump_before_twigLifetime D.size_pos (hy.cadlag u)
    (hy.lifetime u) D.scaled_eq hreg hs
  have hz₀ : (0 : ℝ≥0) ∈ beforeAbsorption (twigLifetime D.size (y u)) :=
    (show (0 : ℝ≥0∞) ≤ (s : ℝ≥0∞) from zero_le).trans_lt hsl
  have hd : 0 < d := by
    have hh := strictMonoOn_twigLimitHeight D.size_pos (hy.cadlag u) hz₀ hsl hs₀
    have hh₀ : twigLimitHeight D.size (y u) 0 = 0 := by
      simp [twigLimitHeight, lampertiHeight_zero (hy.cadlag u)]
    rw [hh₀] at hh
    exact (by rw [show d = _ from D.height_birthTime hy hy' hs]; positivity)
  obtain ⟨R, hsR, hR⟩ := exists_between (show (s : ℝ≥0∞) < twigLifetime D.size (y u) from hsl)
  have hRf : R ≠ ⊤ := (hR.trans_le le_top).ne
  have hR' : (R.toNNReal : ℝ≥0∞) < twigLifetime D.size (y u) := by
    rwa [ENNReal.coe_toNNReal hRf]
  have hsR' : s < R.toNNReal := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hRf])
  have hcont : ContinuousOn (fun t => (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal +
      twigLimitHeight D.size (y u) t) (Iic R.toNNReal) :=
    ((continuousOn_twigLimitHeight D.size_pos (hy.cadlag u)).const_add _).mono
      (fun _ ht => (ENNReal.coe_le_coe.mpr ht).trans_lt hR')
  have hk := tendsto_previous_index (tendsto_twigRate_comp htop) htime
  simp only [Nat.add_sub_cancel] at hk
  have hdl := tendsto_height_at_index (tendsto_twigRate_comp htop)
    (fun R hR => D.absoluteClock B R hR) hsR' hR' hcont hk
  rw [← D.height_birthTime hy hy' hs] at hdl
  obtain ⟨e, he, hj, hmatch⟩ := j1Tendsto_sizeAtHeight_daughter_of_eventual_clock
    hA hborn hfinite (tendsto_twigRate_comp htop) (tendsto_sqrt_nat_comp htop)
    (cell_has_regular_path peelingSpeed_pos hy (j :: u)).2.1 D'.peeling hd hdl
    (D'.absoluteClock B') (continuousOn_twigLimitHeight D'.size_pos hhy) hb₀
    (strictMonoOn_twigLimitHeight D'.size_pos hhy) (show IsClockEndpoint ζ C b from isLUB_sSup _)
    (D'.smallAfterEntrance hy) (fun _ => hsmall)
  rw [(inverseClockPath_cell_and_birthAge hy hy' D'.scaled_eq).1,
    ← cellAt_eq_fromBirth height_speed_pos hy'] at hj
  refine ⟨e, he, ?_, ?_⟩
  · intro R
    simpa only [floor_sqrt_mul] using hj R
  · filter_upwards [hmatch, hborn, hfinite] with n he hn hf
    exact he.trans (activationLevel_eq_scaled_birthLayer hA hn hf _)

/-- The mother's downward jump is read at the same discrete layer that activates
the daughter, even when several peeling transitions occur in that layer. -/
theorem CoupledTwig.sample_mother_drop {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {y : Ulam → ℝ≥0 → ℝ} {u : Ulam} {j : ℕ} {s : ℝ≥0}
    (D : CoupledTwig A T p y u) (B : CoupledBirth A T p y u)
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hs : IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s)
    {k : ℕ → ℕ} (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfinite : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    (hm : Tendsto (fun n => (A.daughterSize (T n) u (k n) : ℝ) / p n) atTop
      (𝓝 (drop (cell (3 / 2) (2 * tTri) y u) s)))
    (htime : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n)) atTop (𝓝 s))
    (hlegal : ∀ n k, LegalMark (mapCareers A (T n) u k).1
      (mapCareers A (T n) u (k + 1)).1 (mapCareers A (T n) u k).2) :
    Tendsto (fun n => drop (fun t => (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
      (((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / NNReal.sqrt (p n)))
      atTop (𝓝 (drop (cell (3 / 2) (2 * tTri) y u) s)) := by
  let c (n : ℕ) := NNReal.sqrt (p n)
  let d (n : ℕ) := ((birthLayer A (T n) u).toNat : ℝ≥0) / c n
  let b₀ := (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal
  let b (t : ℝ≥0) := b₀ + twigLimitHeight D.size (y u) t
  have hc : Tendsto c atTop atTop := tendsto_sqrt_nat_comp htop
  have hreg := cell_has_regular_path peelingSpeed_pos hy u
  obtain ⟨hs₀, hsl⟩ := rankedJump_before_twigLifetime D.size_pos (hy.cadlag u)
    (hy.lifetime u) D.scaled_eq hreg hs
  have hz₀ : (0 : ℝ≥0) ∈ beforeAbsorption (twigLifetime D.size (y u)) :=
    (show (0 : ℝ≥0∞) ≤ (s : ℝ≥0∞) from zero_le).trans_lt hsl
  have hb₀ : b₀ < b s := by
    have hh := strictMonoOn_twigLimitHeight D.size_pos (hy.cadlag u) hz₀ hsl hs₀
    have hh₀ : twigLimitHeight D.size (y u) 0 = 0 := by
      simp [twigLimitHeight, lampertiHeight_zero (hy.cadlag u)]
    rw [hh₀] at hh
    exact lt_add_of_pos_right _ hh
  obtain ⟨e, he, hp⟩ := D.peeling
  have hcut := eventually_ceil_eq_of_matched_split (w := fun n => mapCareers A (T n) u)
    htop (fun n => twigRate_pos (p n)) hreg.2.1 he hp hs.1 hm htime
    (Eventually.of_forall fun n => hlegal n (k n))
  have hd : Tendsto d atTop (𝓝 b₀) := B.layer
  have hlim := tendsto_drop_at_activationLevel (tendsto_twigRate_comp htop) hc
    (fun n => absoluteHeight_mono A (T n) u) hreg.2.1 he hp (D.absoluteClock B)
    ((continuousOn_twigLimitHeight D.size_pos (hy.cadlag u)).const_add b₀)
    (fun _ hl _ hr h => by
      simpa only [add_comm] using add_lt_add_left
        (strictMonoOn_twigLimitHeight D.size_pos (hy.cadlag u) hl hr h) b₀)
    (d := d) hd hs₀ hsl hb₀
  apply hlim.congr'
  filter_upwards [hcut, hborn, hfinite, B.finite, hc.eventually_gt_atTop 0]
    with n hn hbn hfn hbfin hcn
  have hgate (t : ℝ≥0) : (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n =
      if d n ≤ t then sampledPath (c n) (absoluteHeight A (T n) u)
        (fun i => ((A.cycle (T n) u i).length : ℝ) / p n) t else 0 := by
    have h := sizeAtHeight_eq_gated_sampled hA (T n) u (p n) hcn t
    rw [← ENat.natCast_toNat hbfin, ENat.toENNReal_coe, ← ENNReal.coe_natCast,
      ← ENNReal.coe_div hcn.ne'] at h
    simpa only [d, c, floor_sqrt_mul, ENNReal.coe_le_coe] using h
  rw [hn, activationLevel_eq_scaled_birthLayer hA hbn hfn, ← funext hgate]

end PlanarMapsGrowthFragmentations.Corollary19Node
