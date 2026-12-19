/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18OccupationDisplacement
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18OccupationTransfer
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18RankCoupling

/-!
# The boundary occupation estimate and stopped twig clock
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs Lemma13Geometry Lemma17Node Proposition3Finite

private theorem lintegral_displacementSum_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ} (u : Ulam) (b : ℝ) (q l : ℕ) {d : ℝ}
    (h : ∀ s, (∫⁻ T, ENNReal.ofReal (careerDisplacement b s l
      (fun k => (A.cycle T u k).length)) ∂boltzmann p) ≤ ENNReal.ofReal d) :
    (∫⁻ T, ENNReal.ofReal (∑ j ∈ range q, careerDisplacement b (j * l) l
      (fun k => (A.cycle T u k).length)) ∂boltzmann p) ≤ ENNReal.ofReal ((q : ℝ) * d) := by
  let G (j : ℕ) (T : Triangulation) :=
    careerDisplacement b (j * l) l (fun k => (A.cycle T u k).length)
  have he (j : ℕ) : AEMeasurable (fun T => ENNReal.ofReal (G j T)) (boltzmann p) := by
    let H : (Ulam → ℕ → ℕ × ℕ) → ℝ≥0∞ :=
      fun w => ENNReal.ofReal (careerDisplacement b (j * l) l (fun k => (w u k).1))
    have hm : Measurable H := ENNReal.measurable_ofReal.comp
      ((measurable_careerDisplacement b (j * l) l).comp
        (Measurable.of_eval fun k => ((measurable_pi_apply k).comp (measurable_pi_apply u)).fst))
    change AEMeasurable (H ∘ mapCareers A) (boltzmann p)
    exact hm.comp_aemeasurable (aemeasurable_mapCareers A hA p)
  have hnon (T : Triangulation) (j : ℕ) (_ : j ∈ range q) : 0 ≤ G j T :=
    blockMaximum_nonneg _ _ _
  change (∫⁻ T, ENNReal.ofReal (∑ j ∈ range q, G j T) ∂boltzmann p) ≤ _
  simp_rw [ENNReal.ofReal_sum_of_nonneg (hnon _)]
  rw [lintegral_finsetSum' _ (fun j _ => he j)]
  calc
    _ ≤ ∑ _j ∈ range q, ENNReal.ofReal d := sum_le_sum fun j _ => h (j * l)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

set_option maxHeartbeats 450000 in
/-- The expected boundary width corrections and the perimeter displacement term
are negligible when the block length is chosen after the probability tolerance. -/
theorem twigBoundaryEstimate : TwigBoundaryEstimate := by
  intro A hA u ε hε L K r hr b B hb hbB
  let a (p : ℕ) := (p : ℝ) ^ (3 / 2 : ℝ)
  let N (p : ℕ) := ⌊a p * L⌋₊
  let V (p : ℕ) := {T | BirthPerimeterIn A u p b B T}
  change Tendsto (fun p => boltzmann p (V p ∩ {T |
    r * a p ≤ (twigBoundaryVisits A T u (ε * p) (N p) K : ℝ)})) atTop (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro d hd
  let α := (min 1 (d / 4)).toReal
  have hα : 0 < α := ENNReal.toReal_pos
    (lt_min zero_lt_one (ENNReal.div_pos hd.ne' (by simp))).ne'
    (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))
  have hα' : ENNReal.ofReal α ≤ d / 4 := by
    dsimp [α]
    rw [ENNReal.ofReal_toReal (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))]
    exact min_le_right _ _
  obtain ⟨c, hc, M, hcM⟩ := one_low_probability_lower partitionFunction
  obtain ⟨C, hC, hH⟩ := stoppedTwigMinimum_sub_le
  let γ := c * r / 5
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let L' := L + 1
  have hL' : 0 < (L' : ℝ) := by dsimp [L']; positivity
  let η := α * γ / (4 * (L' : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D, hD, M', hdis⟩ := lintegral_rankedCareerDisplacement_le η hη
  obtain ⟨l₀, hl₀⟩ := exists_nat_ge (max (D / η) (((2 * K + 1 : ℝ) * L') / γ))
  let l := l₀ + 1
  have hl : 0 < l := Nat.succ_pos _
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hl₀l : (l₀ : ℝ) ≤ l := by exact_mod_cast Nat.le_succ l₀
  have hlD : D ≤ η * l := by
    have hh := (div_le_iff₀ hη).mp ((le_max_left _ _).trans (hl₀.trans hl₀l))
    linarith
  have hlK : (2 * K + 1 : ℝ) * L' ≤ γ * l := by
    have hh := (div_le_iff₀ hγ).mp ((le_max_right _ _).trans (hl₀.trans hl₀l))
    linarith
  let q (p : ℕ) := N p / l + 1
  let J (p : ℕ) := q p * l
  let W (p : ℕ) (T : Triangulation) :=
    ∑ j ∈ range (q p), careerDisplacement (ε * p) (j * l) l (fun k => (A.cycle T u k).length)
  have hNJ (p : ℕ) : N p ≤ J p := by
    have hr := Nat.mod_lt (N p) hl
    have he := Nat.mod_add_div (N p) l
    simp only [J, q, Nat.add_mul, one_mul, Nat.mul_comm (N p / l) l]
    omega
  have hJ (p : ℕ) (hp : (l : ℝ) ≤ a p) : (J p : ℝ) ≤ a p * L' := by
    have he : J p ≤ N p + l := by
      have hh := Nat.mod_add_div (N p) l
      simp only [J, q, Nat.add_mul, one_mul, Nat.mul_comm (N p / l) l]
      omega
    have hn : (N p : ℝ) ≤ a p * L := Nat.floor_le (by dsimp [a]; positivity)
    have hJ' : (J p : ℝ) ≤ (N p : ℝ) + l := by exact_mod_cast he
    simpa [L', mul_add] using hJ'.trans (add_le_add hn hp)
  obtain ⟨cutoff, hcutoff, F, hF⟩ :=
    exists_eventually_chronological_representatives A hA {u} hα
  let Rep (p : ℕ) := {T | ∃ v ∈ F, chronologicalTwigStart A T (cutoff * p) v = A.twigStart T u}
  let H (p : ℕ) := {T | BirthPerimeterIn A u p b B T ∧
    ∃ n ≤ ⌊a p * L'⌋₊, √(p : ℝ) ≤ |centeredTwigHeight A T u (ε * p) n|}
  have hHeight : Tendsto (fun p => boltzmann p (H p)) atTop (𝓝 0) := by
    simpa only [H, a, one_mul] using
      twigFluctuationEstimate A hA u ε hε L' 1 zero_lt_one b B hb hbB
  let E (p : ℕ) (v : Ulam) := {T | ∃ n, γ * a p ≤
    |oneLowErrorSum A (chronologicalBoundaryPeel A (cutoff * p) (ε * p) v (J p) K) n T|}
  let Eall (p : ℕ) := ⋃ v ∈ F, E p v
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hcast
  have hJlim : ∃ U : ℝ, ∀ᶠ p in atTop, (J p : ℝ) ≤ U * a p :=
    ⟨L', (ha.eventually_ge_atTop (l : ℝ)).mono fun p hp => by rw [mul_comm]; exact hJ p hp⟩
  have hErr : Tendsto (fun p => boltzmann p (Eall p)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum F (fun v _ => tendsto_measure_chronologicalOneLowError
      A hA v hε (cutoff * ·) J hJlim K hγ)
    have hlim : Tendsto (fun p => ∑ v ∈ F, boltzmann p (E p v)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun _ => measure_biUnion_finset_le _ _
  let Mbad (p : ℕ) := {T | γ / 2 * a p ≤ W p T}
  have hεp := hcast.const_mul_atTop hε
  let U := (l : ℝ) * (2 + C * L' / ε) / γ
  have hU := (Real.tendsto_sqrt_atTop.comp hcast).eventually_ge_atTop U
  filter_upwards [hF, hHeight.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα)),
    hErr.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα)), hU,
    ha.eventually_ge_atTop (l : ℝ), hεp.eventually_ge_atTop (3 : ℝ),
    hεp.eventually_ge_atTop (M : ℝ), hεp.eventually_ge_atTop (M' : ℝ),
    eventually_ge_atTop (1 : ℕ)] with p hpF hpH hpE hpU hpa hpε hpM hpM' hp
  have hpap : 0 < a p := by dsimp [a]; positivity
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hep : 0 < ε * (p : ℝ) := by positivity
  have hJ' : (J p : ℝ) ≤ a p * L' := hJ p hpa
  have hQ : (q p : ℝ) * l ≤ a p * L' := by simpa only [J, Nat.cast_mul] using hJ'
  have hKcorr : (q p : ℝ) * (2 * K + 1 : ℝ) ≤ γ * a p := by
    apply (le_of_mul_le_mul_right ?_ hlR)
    calc
      _ = (q p : ℝ) * ((2 * K + 1 : ℝ) * L') * (l / (L' : ℝ)) := by
        field_simp
      _ ≤ (q p : ℝ) * (γ * l) * (l / (L' : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlK (Nat.cast_nonneg _))
          (by positivity)
      _ = γ * ((q p : ℝ) * l) * (l / (L' : ℝ)) := by ring
      _ ≤ γ * (a p * L') * (l / (L' : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hγ.le) (by positivity)
      _ = γ * a p * l := by field_simp
  have hWm : AEMeasurable (fun T => ENNReal.ofReal (W p T)) (boltzmann p) := by
    let g (w : Ulam → ℕ → ℕ × ℕ) := ENNReal.ofReal
      (∑ j ∈ range (q p), careerDisplacement (ε * p) (j * l) l (fun k => (w u k).1))
    have hm : Measurable g := ENNReal.measurable_ofReal.comp
      (Finset.measurable_fun_sum _ fun j _ =>
        (measurable_careerDisplacement _ _ _).comp
          (Measurable.of_eval fun k => ((measurable_pi_apply k).comp (measurable_pi_apply u)).fst))
    change AEMeasurable (g ∘ mapCareers A) (boltzmann p)
    exact hm.comp_aemeasurable (aemeasurable_mapCareers A hA p)
  have hfine : (q p : ℝ) * (η * l + D) ≤ α * (γ / 2 * a p) := calc
    _ ≤ (q p : ℝ) * (2 * η * l) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlD]) (Nat.cast_nonneg _)
    _ = 2 * η * ((q p : ℝ) * l) := by ring
    _ ≤ 2 * η * (a p * L') := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by dsimp [η]; field_simp; ring
  have hpW : boltzmann p (Mbad p) ≤ ENNReal.ofReal α := by
    let τ := ENNReal.ofReal (γ / 2 * a p)
    have hτ : 0 < γ / 2 * a p := by positivity
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hτ).ne' ENNReal.ofReal_ne_top).mp
    calc
      τ * boltzmann p (Mbad p) ≤ ∫⁻ T, ENNReal.ofReal (W p T) ∂boltzmann p := by
        have h := mul_meas_ge_le_lintegral₀ hWm τ
        have hEq : {T | τ ≤ ENNReal.ofReal (W p T)} = Mbad p := by
          ext T
          change ENNReal.ofReal (γ / 2 * a p) ≤ ENNReal.ofReal (W p T) ↔
            γ / 2 * a p ≤ W p T
          rw [ENNReal.ofReal_le_ofReal_iff', or_iff_left hτ.not_ge]
        rwa [hEq] at h
      _ ≤ ENNReal.ofReal ((q p : ℝ) * (η * l + D)) :=
        lintegral_displacementSum_le hA u _ _ _
          (fun s => hdis hA hp (by linarith) hpM' u s l hl)
      _ ≤ τ * ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_mul hτ.le, mul_comm (γ / 2 * a p) α]
        exact ENNReal.ofReal_le_ofReal hfine
  have hpRep : boltzmann p (Rep p)ᶜ < ENNReal.ofReal α := by
    have he : (Rep p)ᶜ = {T | ¬ ∀ w ∈ ({u} : Finset Ulam), ∃ v ∈ F,
        chronologicalTwigStart A T (cutoff * p) v = A.twigStart T w} := by
      ext T
      simp [Rep]
    rwa [he]
  refine (measure_mono_ae (t := (Rep p)ᶜ ∪ H p ∪ Eall p ∪ Mbad p) ?_).trans ?_
  · filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht hT
    let := ht.1
    by_contra hgood
    have hnotR : T ∈ Rep p := by
      by_contra hh
      exact hgood (Or.inl (Or.inl (Or.inl hh)))
    obtain ⟨v, hv, hrep⟩ := hnotR
    have hEnd := ends_of_finite reachableRegions hA (T := T)
    have hh : |centeredTwigHeight A T u (ε * p) (J p)| < √(p : ℝ) := by
      by_contra! h
      exact hgood (Or.inl (Or.inl (Or.inr ⟨hT.1, J p, Nat.le_floor hJ', h⟩)))
    have he (n : ℕ) : |oneLowErrorSum A
        (chronologicalBoundaryPeel A (cutoff * p) (ε * p) v (J p) K) n T| < γ * a p := by
      by_contra! h
      exact hgood (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨v, hv, n, h⟩)))
    have hosc : W p T < γ / 2 * a p := lt_of_not_ge (fun h => hgood (Or.inr h))
    have ht' : r * a p ≤ twigBoundaryVisits A T u (ε * p) (J p) K :=
      hT.2.trans (by exact_mod_cast (twigBoundaryVisits_mono A T u (ε * p) K (hNJ p)))
    have hbound := sum_twigProgress_blocks_le hA (show 2 ≤ ε * (p : ℝ) by linarith) K l (q p) T u
    have hheight := hH hA T u (show 2 ≤ ε * (p : ℝ) by linarith) (J p)
    have hsqrt : √(p : ℝ) ≤ p := by
      have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
      have hs := Real.one_le_sqrt.mpr hpR
      nlinarith
    have ha_eq : a p = (p : ℝ) * √(p : ℝ) := by
      dsimp [a]
      rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity : (p : ℝ) ≠ 0)]
      norm_num
    have hscale : C * (J p : ℝ) / (ε * p) ≤ (C * L' / ε) * p := calc
      _ ≤ C * (a p * L') / (ε * p) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hC.le) hep.le
      _ = (C * L' / ε) * √(p : ℝ) := by rw [ha_eq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have hlen : (l : ℝ) * (2 + C * L' / ε) * p ≤ γ * a p := by
      change U ≤ √(p : ℝ) at hpU
      have h := (div_le_iff₀ hγ).mp hpU
      rw [ha_eq]
      nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) p)]
    have hsmall : (l : ℝ) * ((stoppedTwigMinimum A T u (ε * p) (J p) : ℝ) -
        stoppedTwigMinimum A T u (ε * p) 0) ≤ γ * a p := by
      have hdiff : (stoppedTwigMinimum A T u (ε * p) (J p) : ℝ) -
          stoppedTwigMinimum A T u (ε * p) 0 ≤ (2 + C * L' / ε) * p := by
        linarith only [hheight, hh, hsqrt, hscale, hpR]
      simpa only [← mul_assoc] using
        (mul_le_mul_of_nonneg_left hdiff hlR.le).trans (by simpa only [mul_assoc] using hlen)
    obtain ⟨n, hn⟩ := boundaryVisits_le_oneLowError_add_progress hA hEnd hrep hpε
      (fun m hm => hcM m (by exact_mod_cast hpM.trans hm.le)) (N := J p) (K := K)
    have hstart := mul_le_mul_of_nonneg_left ht' hc.le
    change _ ≤ (l : ℝ) * _ + 2 * W p T + (q p : ℝ) * (2 * K + 1 : ℝ) at hbound
    have hγ' : 5 * γ = c * r := by dsimp [γ]; ring
    linarith only [hstart, hn, he n, hbound, hsmall, hosc, hKcorr, mul_pos hγ hpap,
      congrArg (fun x : ℝ => x * a p) hγ']
  · refine (measure_union_le _ _).trans ?_
    have hsum : boltzmann p ((Rep p)ᶜ ∪ H p ∪ Eall p) ≤ d / 4 + d / 4 + d / 4 := by
      exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (hpRep.le.trans hα') (hpH.le.trans hα')))
        (hpE.le.trans hα'))
    refine (add_le_add hsum (hpW.trans hα')).trans ?_
    calc
      _ = (d / 4) * 4 := by
        rw [show (4 : ℝ≥0∞) = 2 + 2 by norm_num, mul_add, mul_two]
        ac_rfl
      _ ≤ d := (ENNReal.div_mul_cancel (by norm_num) (by simp)).le

/-- The stopped reciprocal-sum approximation of Corollary 18, at the exact
interface used for the relative and absolute height clock limits. -/
theorem twigStoppedHeightApproximation : TwigStoppedHeightApproximation :=
  twigStoppedHeightApproximation_of_estimates twigFluctuationEstimate twigBoundaryEstimate

end PlanarMapsGrowthFragmentations.Corollary18Node
