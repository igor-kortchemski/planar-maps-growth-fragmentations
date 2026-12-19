/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19SamplingInputs
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockMatchedBirth

/-!
# Ancestral birth times on the coupled peeling paths
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Corollary18Node Proposition12Node LampertiPath Lemma17Node Twigs

/-- The pathwise observations used to sample a coupled twig at absolute heights. -/
structure CoupledTwig (A : PeelingAlgorithm) (T : ℕ → Triangulation) (p : ℕ → ℕ)
    (y : Ulam → ℝ≥0 → ℝ) (u : Ulam) where
  size : ℝ≥0
  size_pos : 0 < size
  scaled_eq : cell (3 / 2) (2 * tTri) y u = scaled (3 / 2) (y u) size (2 * tTri)
  peeling : J1Tendsto (fun n => meshPath (twigRate (p n))
    (fun k => ((A.cycle (T n) u k).length : ℝ) / p n)) (cell (3 / 2) (2 * tTri) y u)
  late_tail : ∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
    |meshPath (twigRate (p n)) (fun k => ((A.cycle (T n) u k).length : ℝ) / p n) t| ≤ δ
  centered : ∀ R ∈ beforeAbsorption (twigLifetime size (y u)),
    TendstoUniformlyOn (fun n t =>
      ((absoluteHeight A (T n) u ⌊twigRate (p n) * t⌋₊ : ℝ) -
        absoluteHeight A (T n) u 0) / NNReal.sqrt (p n))
      (fun t => (twigLimitHeight size (y u) t : ℝ)) atTop (Iic R)
  split : ∀ j s, IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s →
    ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, BornAt A (T n) u j (k n)) ∧
      Tendsto (fun n => (A.daughterSize (T n) u (k n) : ℝ) / p n) atTop
        (𝓝 (drop (cell (3 / 2) (2 * tTri) y u) s)) ∧
      Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n)) atTop (𝓝 s)

/-- The initial height and activation layer of a coupled twig have its absolute
birth time as their common limit. -/
structure CoupledBirth (A : PeelingAlgorithm) (T : ℕ → Triangulation) (p : ℕ → ℕ)
    (y : Ulam → ℝ≥0 → ℝ) (u : Ulam) : Prop where
  initial : Tendsto (fun n => (absoluteHeight A (T n) u 0 : ℝ≥0) / NNReal.sqrt (p n))
    atTop (𝓝 (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal)
  layer : Tendsto (fun n => ((birthLayer A (T n) u).toNat : ℝ≥0) / NNReal.sqrt (p n))
    atTop (𝓝 (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal)
  finite : ∀ᶠ n in atTop, birthLayer A (T n) u ≠ ⊤

/-- The peeling mesh diverges whenever the perimeters do. -/
theorem tendsto_twigRate_comp {p : ℕ → ℕ} (htop : Tendsto p atTop atTop) :
    Tendsto (fun n => twigRate (p n)) atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  apply ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp htop)).congr'
  filter_upwards [htop.eventually_ge_atTop 1] with n hn
  exact (twigRate_eq hn).symm

/-- The height mesh diverges whenever the perimeters do. -/
theorem tendsto_sqrt_nat_comp {p : ℕ → ℕ} (htop : Tendsto p atTop atTop) :
    Tendsto (fun n => NNReal.sqrt (p n)) atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  simpa only [Real.coe_sqrt, NNReal.coe_natCast, Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp htop)

/-- The nonnegative height mesh induces the real floor in Corollary 19. -/
theorem floor_sqrt_mul (p : ℕ) (t : ℝ≥0) :
    ⌊NNReal.sqrt (p : ℝ≥0) * t⌋₊ = ⌊√(p : ℝ) * t⌋₊ := by
  change ⌊((NNReal.sqrt (p : ℝ≥0) * t : ℝ≥0) : ℝ)⌋₊ = _
  rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]

/-- At positive perimeter, the peeling mesh induces the real floor in Lemma 17. -/
theorem floor_twigRate_mul {p : ℕ} (hp : 0 < p) (t : ℝ≥0) :
    ⌊twigRate p * t⌋₊ = ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ := by
  change ⌊((twigRate p * t : ℝ≥0) : ℝ)⌋₊ = _
  rw [NNReal.coe_mul, twigRate_eq hp]

/-- The clock on a live interval is the sum of the limiting birth time and the
centered Lamperti clock. -/
theorem CoupledTwig.absoluteClock {A : PeelingAlgorithm} {T : ℕ → Triangulation}
    {p : ℕ → ℕ} {y : Ulam → ℝ≥0 → ℝ} {u : Ulam}
    (D : CoupledTwig A T p y u) (B : CoupledBirth A T p y u) :
    ∀ R ∈ beforeAbsorption (twigLifetime D.size (y u)),
      TendstoUniformlyOn (fun n => meshPath (twigRate (p n))
        (fun k => (absoluteHeight A (T n) u k : ℝ≥0) / NNReal.sqrt (p n)))
        (fun t => (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal +
          twigLimitHeight D.size (y u) t) atTop (Iic R) :=
  fun R hR => tendstoUniformlyOn_absoluteClock_of_centered B.initial (D.centered R hR)

/-- The inverse-sampling small-size condition follows from the coupled late tails. -/
theorem CoupledTwig.smallAfterEntrance {A : PeelingAlgorithm} {T : ℕ → Triangulation}
    {p : ℕ → ℕ} {y : Ulam → ℝ≥0 → ℝ} {u : Ulam}
    (D : CoupledTwig A T p y u)
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y) :
    SmallAfterEntrance (fun n k => ((A.cycle (T n) u k).length : ℝ) / p n) := by
  apply smallAfterEntrance_of_late_tail (ζ := twigLifetime D.size (y u))
    (fun n => twigRate_pos (p n)) D.peeling ?_ ?_ D.late_tail
  · rw [D.scaled_eq]
    exact fun _ hV => scaled_posLowerBound D.size_pos (hy.cadlag u) hV
  · rw [D.scaled_eq]
    exact smallBeforeAbsorption_scaled_twig D.size_pos (hy.cadlag u) (hy.decay u)

/-- A split with a positive limiting mark occurs on a nonempty discrete mother cycle. -/
theorem eventually_minOn_ne_top_of_mark {A : PeelingAlgorithm} {T : ℕ → Triangulation}
    {p k : ℕ → ℕ} {u : Ulam} {d : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun n => (A.daughterSize (T n) u (k n) : ℝ) / p n) atTop (𝓝 d))
    (hl : ∀ n k, LegalMark (mapCareers A (T n) u k).1
      (mapCareers A (T n) u (k + 1)).1 (mapCareers A (T n) u k).2) :
    ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤ := by
  filter_upwards [hm.eventually_const_lt hd] with n hn
  have hn' : 0 < A.daughterSize (T n) u (k n) := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have h := hl n (k n)
  rw [ne_eq, minOn_eq_top_iff]
  intro hz
  simp only [mapCareers, hz, List.length_nil, LegalMark] at h
  rcases h with h | h | h | h
  · exact hn'.ne' h.2.2
  · exact hn'.ne' h.2
  · exact (by omega : False)
  · omega

/-- A matched split identifies both the activation layer and the first minimum height
of its ranked daughter at the common limiting birth time. -/
theorem CoupledTwig.daughter_birth {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {y : Ulam → ℝ≥0 → ℝ} {u : Ulam} {j : ℕ} {s : ℝ≥0}
    (D : CoupledTwig A T p y u) (B : CoupledBirth A T p y u)
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y)
    (hs : IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s)
    {k : ℕ → ℕ} (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfinite : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    (htime : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n)) atTop (𝓝 s)) :
    CoupledBirth A T p y (j :: u) := by
  have hreg := cell_has_regular_path peelingSpeed_pos hy u
  obtain ⟨V, _, _, h0, _⟩ := hreg.2.2.2.1
  obtain ⟨hs₀, hsl⟩ := rankedJump_before_twigLifetime D.size_pos (hy.cadlag u)
    (hy.lifetime u) D.scaled_eq hreg hs
  have h := tendsto_scaled_birthLayer_of_matched_split hA hborn hfinite
    (tendsto_twigRate_comp htop) (tendsto_sqrt_nat_comp htop) (D.absoluteClock B)
    ((continuousOn_twigLimitHeight D.size_pos (hy.cadlag u)).const_add _) hs₀ hsl htime
  have hage := (inverseClockPath_cell_and_birthAge hy hy' D.scaled_eq).2 j
  have htime' : birthAge (3 / 2) (2 * tTri) y (j :: u) = (s : ℝ≥0∞) :=
    jumpTime_of_isRankedJump hreg.2.1 h0 hs
  have hb : (birthTime (1 / 2) (2 * tTri / aTri) y (j :: u)).toNNReal =
      (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal + twigLimitHeight D.size (y u) s := by
    rw [birthTime, hage, htime', ENNReal.toNNReal_coe, ENNReal.toNNReal_add
      (birthTime_ne_top height_speed_pos hy' u) ENNReal.coe_ne_top,
      ENNReal.toNNReal_coe]
  rw [← hb] at h
  refine ⟨tendsto_scaled_initial_height_of_birthLayer hA hborn hfinite
    (tendsto_sqrt_nat_comp htop) h, h, ?_⟩
  filter_upwards [hborn, hfinite] with n hn hf
  rw [birthLayer_eq hn]
  exact (ENat.add_lt_top.mpr ⟨hf.lt_top, by simp⟩).ne

end PlanarMapsGrowthFragmentations.Corollary19Node
