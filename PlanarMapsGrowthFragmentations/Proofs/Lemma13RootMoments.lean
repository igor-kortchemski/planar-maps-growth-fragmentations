/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Filtration

/-!
# Moments under the root-twig filtration
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Proposition3Finite K1Weights

/-- The actual signed mean-height increment at a root-twig step. -/
noncomputable def rootIncrement (A : PeelingAlgorithm) (i : ℕ) (T : Triangulation) : ℝ :=
  meanHeight (A.cycle T [] (i + 1)) - meanHeight (A.cycle T [] i)

/-- The two counts determining the drift at a root step. -/
noncomputable def rootCountPair (A : PeelingAlgorithm) (i : ℕ) (T : Triangulation) : ℕ × ℕ :=
  ((A.cycle T [] i).length, highCount (A.cycle T [] i))

/-- The predicted mean-height increment from the old perimeter and high count. -/
noncomputable def rootDrift (A : PeelingAlgorithm) (i : ℕ) : Triangulation → ℝ :=
  (fun z : ℕ × ℕ => drift z.1 z.2) ∘ rootCountPair A i

/-- The predicted square of the height increment at a root step. -/
noncomputable def rootSecondMoment (A : PeelingAlgorithm) (i : ℕ) : Triangulation → ℝ :=
  (fun z : ℕ × ℕ => secondMoment z.1 z.2) ∘ rootCountPair A i

variable {A : PeelingAlgorithm} {T : Triangulation} {i : ℕ}

/-- At a root cycle of perimeter at least three the height increment has absolute value
at most one. -/
theorem abs_rootIncrement_le_one (hA : A.IsLayers)
    (hm : 3 ≤ (A.cycle T [] i).length) : |rootIncrement A i T| ≤ 1 := by
  obtain ⟨n, d, _, _, _, _, _, _, _, he⟩ := root_height_increment hA hm
  let c := A.cycle T [] i
  have hmc : 3 ≤ c.length := hm
  have hc : c ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨hcnt, _⟩ := root_height_counts hA hc
  change highCount c + lowCount c = c.length at hcnt
  have hpos : (0 : ℝ) < c.length := by exact_mod_cast (show 0 < c.length by omega)
  have hgeom (k : ℕ) : ((min k (c.length - k - 1) : ℕ) : ℝ) / c.length ≤ 1 := by
    apply (div_le_one hpos).mpr
    exact_mod_cast (show min k (c.length - k - 1) ≤ c.length by omega)
  change |meanHeight (A.cycle T [] (i + 1)) - meanHeight c| ≤ 1
  cases hE : event d (after d c) with
  | close => rw [hE] at he; exact he.elim
  | grow =>
    rw [hE] at he
    rw [he]
    exact (abs_grow_le (show 0 < c.length by omega) (show highCount c ≤ c.length by omega)).trans
      ((div_le_one hpos).mpr (by exact_mod_cast (show 1 ≤ c.length by omega)))
  | split k =>
    rw [hE] at he
    exact he.2.1.trans (hgeom k)

/-- The actual root-height increment is measurable. -/
theorem measurable_rootIncrement (hA : A.IsLayers) :
    Measurable (rootIncrement A i) :=
  ((measurable_rootState hA (i + 1)).snd.snd).sub ((measurable_rootState hA i).snd.snd)

private theorem measurable_rootCountPair (hA : A.IsLayers) :
    Measurable (rootCountPair A i) := by
  have hm := measurable_rootState hA i
  exact hm.fst.prodMk hm.snd.fst

/-- The predicted root-height increment is measurable. -/
theorem measurable_rootDrift (hA : A.IsLayers) :
    Measurable (rootDrift A i) := by
  unfold rootDrift
  apply Measurable.comp (measurable_of_countable _) (measurable_rootCountPair hA)

-- The two integrals share the cutoff measure and the root-state measurability proof.
set_option maxHeartbeats 1200000 in
/-- The first signed moment and the second moment on any root-history event inside the
perimeter cutoff. -/
theorem setIntegral_root_moments (hA : A.IsLayers) (p i : ℕ) {B : Set Triangulation}
    (hB : MeasurableSet[rootFiltration hA i] B) (hlarge : ∀ T ∈ B, 3 ≤ (A.cycle T [] i).length)
    (hp : 1 ≤ p) :
    (∫ T in B, rootIncrement A i T ∂boltzmann p) =
      (∫ T in B, rootDrift A i T ∂boltzmann p) ∧
    (∫ T in B, rootIncrement A i T ^ 2 ∂boltzmann p) =
      ∫ T in B, rootSecondMoment A i T ∂boltzmann p := by
  let := boltzmannProbability p hp
  let μ := boltzmann p
  have hcut : B ∩ {T | 3 ≤ (A.cycle T [] i).length} = B := inter_eq_left.mpr hlarge
  have hBm : MeasurableSet B := (rootFiltration hA).le _ _ hB
  have ha := ae_restrict_mem (μ := μ) hBm
  obtain ⟨C, hC, hCg⟩ := drift_secondMoment_bounds partitionFunction
  have hh (T : Triangulation) (hT : T ∈ B) :
      |rootDrift A i T| ≤ C ∧
        secondMoment (A.cycle T [] i).length (highCount (A.cycle T [] i)) ≤ C := by
    have hm := hlarge T hT
    have hne : A.cycle T [] i ≠ [] := List.length_pos_iff.mp (by omega)
    have hc := (root_height_counts hA hne).1
    have H := hCg _ _ hm (by omega : highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length)
    have hm' : (1 : ℝ) ≤ (A.cycle T [] i).length := by exact_mod_cast (show
      1 ≤ (A.cycle T [] i).length by omega)
    exact ⟨H.1.trans (div_le_self hC.le hm'), H.2.trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one_of_one_le_of_nonpos hm' (by norm_num)))⟩
  have hshift : (∫⁻ T in B, ENNReal.ofReal (1 + rootIncrement A i T) ∂μ) =
      ∫⁻ T in B, ENNReal.ofReal (1 + rootDrift A i T) ∂μ := by
    have h := setLIntegral_root_height_of_filtration hA p i (fun x => ENNReal.ofReal (1 + x)) hB
    rw [hcut] at h
    refine h.trans (lintegral_congr_ae (ha.mono fun T hT => ?_))
    have hm := hlarge T hT
    have hc := (root_height_counts (A := A) (T := T) (i := i) hA
      (List.length_pos_iff.mp (by omega))).1
    exact heightStepMean_shift partitionFunction hm
      (by omega : highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length)
  have hsquare : (∫⁻ T in B, ENNReal.ofReal (rootIncrement A i T ^ 2) ∂μ) =
      ∫⁻ T in B, ENNReal.ofReal (secondMoment (A.cycle T [] i).length
        (highCount (A.cycle T [] i))) ∂μ := by
    have h := setLIntegral_root_height_of_filtration hA p i (fun x => ENNReal.ofReal (x ^ 2)) hB
    rw [hcut] at h
    exact h.trans (lintegral_congr_ae (ha.mono fun T hT =>
      heightStepMean_square partitionFunction (hlarge T hT)))
  have hint : IntegrableOn (rootIncrement A i) B μ :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_rootIncrement hA).aestronglyMeasurable
      (ha.mono fun T hT => by simpa [Real.norm_eq_abs] using
        abs_rootIncrement_le_one hA (hlarge T hT))
  have hid : IntegrableOn (rootDrift A i) B μ :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_rootDrift hA).aestronglyMeasurable
      (ha.mono fun T hT => by simpa [Real.norm_eq_abs] using (hh T hT).1)
  have hδ : ∀ᵐ T ∂μ.restrict B, 0 ≤ 1 + rootIncrement A i T :=
    ha.mono fun T hT => by
      have := (abs_le.mp (abs_rootIncrement_le_one hA (hlarge T hT))).1
      linarith
  have hd : ∀ᵐ T ∂μ.restrict B, 0 ≤ 1 + rootDrift A i T := by
    filter_upwards [ha] with T hT
    have hm := hlarge T hT
    have hj := (root_height_counts (A := A) (T := T) (i := i) hA
      (List.length_pos_iff.mp (by omega))).1
    have H := K1Weights.peeling_probabilities partitionFunction
      (show 1 ≤ (A.cycle T [] i).length by omega)
    let m := (A.cycle T [] i).length
    let j := highCount (A.cycle T [] i)
    have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < (A.cycle T [] i).length by omega)
    have hhj : j ≤ m := by dsimp [j,m]; omega
    have hg : 0 ≤ 1 + growIncrement m j := by
      have := (abs_le.mp (abs_grow_le (by omega) hhj)).1
      have h : (1 : ℝ) / m ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega))
      linarith
    have hs (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ 1 + splitIncrement m j k := by
      have hk' := Finset.mem_range.mp hk
      have := (abs_le.mp (abs_splitIncrement_le hk' hhj)).1
      have h : ((min k (m - k - 1) : ℕ) : ℝ) / m ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast (show min k (m - k - 1) ≤ m by omega))
      linarith
    have hsum : 0 ≤ bNew m * (1 + growIncrement m j) +
        ∑ k ∈ Finset.range m, bSplit m k * (1 + splitIncrement m j k) :=
      add_nonneg (mul_nonneg (bNew_nonneg partitionFunction (by dsimp [m]; omega)) hg)
        (Finset.sum_nonneg fun k hk =>
          mul_nonneg (bSplit_nonneg partitionFunction (by dsimp [m]; omega)
            (Finset.mem_range.mp hk))
            (hs k hk))
    change bNew m + _ + (if m = 2 then bClose else 0) = 1 at H
    simp only [ite_eq_right (by dsimp [m]; omega : m ≠ 2), add_zero] at H
    change 0 ≤ 1 + drift m j
    simp only [drift, mul_add, mul_one, Finset.sum_add_distrib] at hsum ⊢
    linarith
  constructor
  · have hhreal := congrArg ENNReal.toReal hshift
    rw [← integral_eq_lintegral_of_nonneg_ae hδ
        ((measurable_const.add (measurable_rootIncrement hA)).aestronglyMeasurable),
      ← integral_eq_lintegral_of_nonneg_ae hd
        ((measurable_const.add (measurable_rootDrift hA)).aestronglyMeasurable)] at hhreal
    rw [integral_add (integrable_const 1) hint, integral_add (integrable_const 1) hid] at hhreal
    exact add_left_cancel hhreal
  · have hmeas : Measurable (rootSecondMoment A i) := by
      unfold rootSecondMoment
      apply Measurable.comp (measurable_of_countable _) (measurable_rootCountPair hA)
    have hnon (T : Triangulation) (hT : T ∈ B) :
        0 ≤ secondMoment (A.cycle T [] i).length (highCount (A.cycle T [] i)) := by
      have hm := hlarge T hT
      exact add_nonneg (mul_nonneg (bNew_nonneg partitionFunction (by omega)) (sq_nonneg _))
        (Finset.sum_nonneg fun _ hk =>
          mul_nonneg (bSplit_nonneg partitionFunction (by omega) (Finset.mem_range.mp hk))
            (sq_nonneg _))
    have hsquare' : (∫⁻ T in B, ENNReal.ofReal (rootIncrement A i T ^ 2) ∂μ) =
        ∫⁻ T in B, ENNReal.ofReal (rootSecondMoment A i T) ∂μ := hsquare
    have hpos : ∀ᵐ T ∂μ.restrict B, 0 ≤ rootSecondMoment A i T := ha.mono hnon
    have hsq : ∀ᵐ T ∂μ.restrict B, 0 ≤ rootIncrement A i T ^ 2 :=
      ae_of_all _ fun _ => sq_nonneg _
    have hm : Measurable (fun T => rootIncrement A i T ^ 2) :=
      (measurable_rootIncrement hA).pow_const 2
    rw [integral_eq_lintegral_of_nonneg_ae hsq hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hpos hmeas.aestronglyMeasurable, hsquare']

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
