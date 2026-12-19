/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Order.Lattice
public import PlanarMapsGrowthFragmentations.Layers.RootClock
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Inputs

/-!
# Recovering the discrete root clock from the cutoff observations
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open K4InverseSampling Twigs

/-- The peeling mesh is the reciprocal of this rate. -/
noncomputable def peelingRate (p : ℕ) : ℝ≥0 := (p : ℝ≥0) ^ (3 / 2 : ℝ)

/-- The layer mesh is the reciprocal of this rate. -/
noncomputable def layerRate (p : ℕ) : ℝ≥0 := NNReal.sqrt (p : ℝ≥0)

/-- Reading the perimeter at a specific grid point recovers its normalized discrete value. -/
noncomputable def readPerimeter (a : ℝ≥0) (f : ℝ≥0 → ℝ × ℝ) (j : ℕ) : ℝ :=
  (f ((j : ℝ≥0) / a)).1

/-- Read the integer clock at the grid points and take its running maximum. -/
noncomputable def readHeight (a c : ℝ≥0) (f : ℝ≥0 → ℝ × ℝ) (j : ℕ) : ℕ :=
  (Finset.range (j + 1)).sup fun i => ⌊(c : ℝ) * (f ((i : ℝ≥0) / a)).2⌋₊

/-- The clock reconstructed from a stopped height observation is nondecreasing. -/
theorem readHeight_mono (a c : ℝ≥0) (f : ℝ≥0 → ℝ × ℝ) :
    Monotone (readHeight a c f) := by
  intro i j h
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

/-- The first qualifying discrete index is the entrance mark recorded in the cutoff law. -/
theorem cutoffIndex_eq_of_isLeast {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ}
    {T : Triangulation} {k : ℕ}
    (hk : IsLeast {j | ((A.cycle T [] j).length : ℝ) ≤ ε * p} k) :
    cutoffIndex A ε p T = (k : ℝ≥0∞) := by
  apply le_antisymm (iInf₂_le k hk.1)
  refine le_iInf₂ fun j hj => ?_
  change (k : ℝ≥0∞) ≤ (j : ℝ≥0∞)
  exact_mod_cast hk.2 hj

private theorem floor_grid_eq {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (((j : ℝ≥0) / peelingRate p) : ℝ)⌋₊ = j := by
  have ha : 0 < peelingRate p := by unfold peelingRate; positivity
  have h : peelingRate p * ((j : ℝ≥0) / peelingRate p) = (j : ℝ≥0) :=
    mul_div_cancel₀ _ ha.ne'
  exact (congrArg (fun r : ℝ≥0 => ⌊(r : ℝ)⌋₊) h).trans (by simp)

theorem readPerimeter_cutoffPair {p : ℕ} (hp : 0 < p)
    (A : PeelingAlgorithm) (ε : ℝ) (T : Triangulation) (j : ℕ) :
    readPerimeter (peelingRate p) (cutoffPair A ε p T) j =
      ((A.cycle T [] j).length : ℝ) / p := by
  simp only [readPerimeter, cutoffPair]
  erw [floor_grid_eq hp]

/-- At each index strictly before the first small perimeter, the reconstructed height is the
original root height. -/
theorem readHeight_cutoffPair_of_lt {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ}
    (hp : 0 < p) {T : Triangulation} {k j : ℕ}
    (hk : IsLeast {i | ((A.cycle T [] i).length : ℝ) ≤ ε * p} k) (hj : j < k) :
    readHeight (peelingRate p) (layerRate p) (cutoffPair A ε p T) j = rootHeight A T j := by
  have hc : √(p : ℝ) ≠ 0 := by positivity
  unfold readHeight rootHeight
  apply Finset.sup_congr rfl
  intro i hi
  have hik : i ≤ k := ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hj).le
  simp only [cutoffPair, cutoffIndex_eq_of_isLeast hk]
  erw [floor_grid_eq hp]
  rw [min_eq_left (show (i : ℝ≥0∞) ≤ k by exact_mod_cast hik), ENNReal.toReal_natCast,
    Nat.floor_natCast, layerRate, Real.coe_sqrt]
  change ⌊√(p : ℝ) * (((A.minHeight T i).toNat : ℝ) / √(p : ℝ))⌋₊ = _
  rw [mul_div_cancel₀ _ hc, Nat.floor_natCast]


/-- The height-sampled path reconstructed from the cutoff observations. -/
noncomputable def sampledCutoffPath (p : ℕ) (f : ℝ≥0 → ℝ × ℝ) : ℝ≥0 → ℝ :=
  sampledPath (layerRate p) (readHeight (peelingRate p) (layerRate p) f)
    (readPerimeter (peelingRate p) f)

/-- The cutoff observations determine the height-sampled path up to an error bounded by all
perimeters from the first small index onward. -/
theorem dist_sampledCutoffPath_relativeSize_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {ε : ℝ} {p : ℕ} (hp : 0 < p) {T : Triangulation} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : IsLeast {i | ((A.cycle T [] i).length : ℝ) ≤ ε * p} k)
    (hsmall : ∀ j ≥ k, ((A.cycle T [] j).length : ℝ) / p ≤ δ) (t : ℝ≥0) :
    dist (sampledCutoffPath p (cutoffPair A ε p T) t)
      ((A.relativeSize T [] ⌊layerRate p * t⌋₊ : ℝ) / p) ≤ δ := by
  rw [← sampledPath_rootHeight hA T p (layerRate p) t, sampledCutoffPath]
  have he : readPerimeter (peelingRate p) (cutoffPair A ε p T) =
      fun j => ((A.cycle T [] j).length : ℝ) / p :=
    funext (readPerimeter_cutoffPair hp A ε T)
  rw [he]
  exact dist_sampledPath_le_of_agree_before hδ (fun _ hi => readHeight_cutoffPair_of_lt hp hk hi)
    (fun j hj => ⟨by positivity, hsmall j hj⟩) t


/-- On a finite map, the root twig reaches every nonnegative size cutoff. -/
theorem exists_isLeast_cutoff {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    [Finite T.Dart] {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ k, IsLeast {i | ((A.cycle T [] i).length : ℝ) ≤ ε * p} k := by
  obtain ⟨j, hj⟩ := exists_cycle_eq_nil (ends_of_finite (T := T) PeelingD2.reachableRegions hA) []
  have hex : ∃ i, ((A.cycle T [] i).length : ℝ) ≤ ε * p :=
    ⟨j, by simp [hj, mul_nonneg hε (Nat.cast_nonneg p)]⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj' => Nat.find_min' hex hj'⟩

/-- The rescaled entrance mark is the grid time of the first qualifying index. -/
theorem scaled_cutoffIndex_eq {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} (hp : 0 < p)
    {T : Triangulation} {k : ℕ}
    (hk : IsLeast {i | ((A.cycle T [] i).length : ℝ) ≤ ε * p} k) :
    cutoffIndex A ε p T / ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ)) =
      (((k : ℝ≥0) / peelingRate p : ℝ≥0) : ℝ≥0∞) := by
  have ha : peelingRate p ≠ 0 := by unfold peelingRate; positivity
  rw [cutoffIndex_eq_of_isLeast hk, ENNReal.coe_div ha, ENNReal.coe_natCast]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

/-- The peeling rate diverges with the initial perimeter. -/
theorem tendsto_peelingRate : Tendsto peelingRate atTop atTop :=
  (NNReal.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    tendsto_natCast_atTop_atTop

/-- The layer rate diverges with the initial perimeter. -/
theorem tendsto_layerRate : Tendsto layerRate atTop atTop := by
  have h := (NNReal.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  exact h.congr fun p => (NNReal.sqrt_eq_rpow (p : ℝ≥0)).symm


/-- Each reconstructed height-sampled value is measurable in the stopped observations. -/
theorem measurable_sampledCutoffPath (p : ℕ) (t : ℝ≥0) :
    Measurable (fun f : ℝ≥0 → ℝ × ℝ => sampledCutoffPath p f t) := by
  classical
  let r := ⌊layerRate p * t⌋₊
  let H := readHeight (peelingRate p) (layerRate p)
  let U := readPerimeter (peelingRate p)
  have hH (j : ℕ) : Measurable (fun f => H f j) := by
    change Measurable fun f : ℝ≥0 → ℝ × ℝ => (Finset.range (j + 1)).sup
      (fun i : ℕ => ⌊(layerRate p : ℝ) * (f ((i : ℝ≥0) / peelingRate p)).2⌋₊)
    simp_rw [← Finset.sup'_eq_sup (Finset.nonempty_range_add_one)]
    exact Finset.measurable_range_sup'' fun i _ =>
      (measurable_const.mul (measurable_snd.comp (measurable_pi_apply _))).nat_floor
  let E (j : ℕ) := {f | r ≤ H f j ∧ ∀ i < j, H f i < r}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have he : E j = {f | r ≤ H f j} ∩ ⋂ i : ℕ, ⋂ _ : i < j, {f | H f i < r} := by
      ext f
      simp [E]
    rw [he]
    exact (measurableSet_le measurable_const (hH j)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hH i) measurable_const)
  have hm : Measurable (fun f => ∑' j, (E j).indicator (fun f => U f j) f) :=
    Measurable.tsum fun j => (measurable_fst.comp (measurable_pi_apply _)).indicator (hE j)
  convert hm using 1
  funext f
  change (if h : ∃ j, (r : ℝ≥0) ≤ (H f j : ℝ≥0) then
    U f (firstGE (fun j => (H f j : ℝ≥0)) r) else 0) = _
  split
  · rename_i h
    let j := firstGE (fun j => (H f j : ℝ≥0)) r
    have hj : f ∈ E j := ⟨by exact_mod_cast firstGE_spec h, fun i hi => by
      exact_mod_cast lt_firstGE h hi⟩
    rw [tsum_eq_single j, indicator_of_mem hj]
    intro i hi
    apply indicator_of_notMem
    intro hi'
    have hle : j ≤ i := firstGE_le h (by exact_mod_cast hi'.1)
    exact (not_lt_of_ge hj.1) (hi'.2 j (lt_of_le_of_ne hle (Ne.symm hi)))
  · rename_i h
    have hz (j : ℕ) : (E j).indicator (fun f => U f j) f = 0 :=
      indicator_of_notMem (fun hj => h ⟨j, by exact_mod_cast hj.1⟩) _
    simp [hz]

end PlanarMapsGrowthFragmentations.Proposition12Node
