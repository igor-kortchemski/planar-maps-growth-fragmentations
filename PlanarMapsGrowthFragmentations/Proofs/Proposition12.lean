/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Tail
public import PlanarMapsGrowthFragmentations.Results.Lemma13
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Cutoff
public import PlanarMapsGrowthFragmentations.Layers.RootClockCutoff
public import PlanarMapsGrowthFragmentations.Paths.Ell3Paths
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Coupling
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Marginal
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12LimitLift

/-!
# Convergence of the height-sampled root twig for Proposition 12
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open K4InverseSampling LampertiPath

/-- On a coupled sequence, local convergence of the height clock and control after small
perimeters let inverse sampling give the limit of Proposition 12. -/
theorem j1Tendsto_relativeSize_root {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ → ℕ} {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {T : ℕ → Triangulation} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot)
    (hu : J1Tendsto
      (fun n => meshPath (a n) (fun j => ((A.cycle (T n) [] j).length : ℝ) / p n))
      (fun s => cellXTilde y (2 * tTri * s)))
    (hb : ∀ R ∈ beforeAbsorption (rootLifetime y),
      TendstoUniformlyOn
        (fun n => meshPath (a n) (fun j => (rootHeight A (T n) j : ℝ≥0) / c n))
        (lampertiHeight y) atTop (Iic R))
    (hsmall : SmallAfterEntrance (fun n j => ((A.cycle (T n) [] j).length : ℝ) / p n)) :
    J1Tendsto (fun n t => (A.relativeSize (T n) [] ⌊c n * t⌋₊ : ℝ) / p n) (cellXBar y) := by
  have hx : IsCadlag (fun s => cellXTilde y (2 * tTri * s)) := by
    exact isCadlag_comp_monotone (isCadlag_lamperti hy hdecay)
      (continuous_const.mul continuous_id)
      (fun _ _ h => mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ 2 * tTri))
  let B : ℝ≥0∞ := sSup ((fun s => (lampertiHeight y s : ℝ≥0∞)) ''
    beforeAbsorption (rootLifetime y))
  have hB : IsClockEndpoint (rootLifetime y) B (lampertiHeight y) := isLUB_sSup _
  have hs := j1Tendsto_inverseSampling ha hc (fun n => rootHeight_mono A (T n)) hx hu hb
    (continuousOn_lampertiHeight hy) (lampertiHeight_zero hy)
    (strictMonoOn_lampertiHeight hy) hB hsmall (fun _ => smallBeforeAbsorption_cellXTilde hy hdecay)
  rw [inverseClockPath_lampertiHeight hy] at hs
  convert hs using 1
  funext n t
  exact (sampledPath_rootHeight hA (T n) (p n) (c n) t).symm


/-- A bounded sequence of cutoff times and a uniformly small tail beyond the cutoff suffice
for the small-entrance condition of inverse sampling. The compact part is controlled by
the aligned perimeter paths. -/
theorem smallAfterEntrance_of_bounded_cutoffs {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    (hx : SmallBeforeAbsorption ζ x)
    (hpos : ∀ T ∈ beforeAbsorption ζ, ∃ d > 0, ∀ t ≤ T, d ≤ x t)
    {k : ℕ → ℕ} {R : ℝ≥0} (hk : ∀ᶠ n in atTop, (k n : ℝ≥0) / a n ≤ R)
    (htail : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j ≥ k n, |u n j| ≤ δ) : SmallAfterEntrance u := by
  intro δ hδ
  obtain ⟨T, hT, _, hsmall⟩ := hx (δ / 2) (half_pos hδ)
  obtain ⟨d, hd, hlower⟩ := hpos T hT
  let e := min (δ / 2) (d / 3)
  have he : 0 < e := lt_min (half_pos hδ) (by positivity)
  obtain ⟨align, halign, hualign⟩ := hu
  have htime := (Metric.tendstoUniformly_iff.mp
    (K4Clocks.tendstoUniformly_orderIso_symm halign)) 1 zero_lt_one
  have hsize := (Metric.tendstoUniformlyOn_iff.mp (hualign (R + 1))) e he
  refine ⟨d / 3, by positivity, ?_⟩
  filter_upwards [hk, htail δ hδ, htime, hsize, ha.eventually_gt_atTop 0]
    with n hn htailn htn hsn han
  intro i j hij hi
  by_cases hj : k n ≤ j
  · exact htailn j hj
  have hjR : (j : ℝ≥0) / a n ≤ R :=
    (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_of_not_ge hj)) zero_le).trans hn
  let s (l : ℕ) := (align n).symm ((l : ℝ≥0) / a n)
  have hsmono : Monotone s := fun l m h =>
    (align n).symm.monotone (div_le_div_of_nonneg_right (by exact_mod_cast h) zero_le)
  have hsj : s j ≤ R + 1 := by
    have hh := htn ((j : ℝ≥0) / a n)
    rw [NNReal.dist_eq, abs_lt] at hh
    exact_mod_cast (show (s j : ℝ) ≤ (R : ℝ) + 1 from
      by
        have hlow : -1 < (((j : ℝ≥0) / a n : ℝ≥0) : ℝ) - (s j : ℝ) := hh.1
        linarith [hlow, NNReal.coe_le_coe.mpr hjR])
  have herr (l : ℕ) (hl : l ≤ j) : |u n l - x (s l)| < e := by
    have h := hsn (s l) ((hsmono hl).trans hsj)
    rw [dist_comm] at h
    simpa only [s, OrderIso.apply_symm_apply, meshPath_index han, Real.dist_eq] using h
  have hsi : T < s i := by
    by_contra! h
    have hh := (abs_lt.mp (herr i hij)).1
    have hd' := hlower (s i) h
    have he' : e ≤ d / 3 := min_le_right _ _
    linarith
  calc
    |u n j| = |(u n j - x (s j)) + x (s j)| := by ring_nf
    _ ≤ |u n j - x (s j)| + |x (s j)| := abs_add_le _ _
    _ ≤ δ := by
      have hh := hsmall (s j) (hsi.le.trans (hsmono hij))
      have he' : e ≤ δ / 2 := min_le_left _ _
      linarith [herr j le_rfl]


private theorem cutoffPair_height_before_cutoff {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε) {T : Triangulation} {k : ℕ}
    (hk : IsLeast {i | ((A.cycle T [] i).length : ℝ) ≤ ε * p} k) {s : ℝ≥0}
    (hs : s < (k : ℝ≥0) / peelingRate p) :
    (cutoffPair A ε p T s).2 =
      (meshPath (peelingRate p) (fun j => (rootHeight A T j : ℝ≥0) / layerRate p) s : ℝ) := by
  let j := ⌊peelingRate p * s⌋₊
  have ha : 0 < peelingRate p := by unfold peelingRate; positivity
  have hj : j < k := (Nat.floor_lt (zero_le : 0 ≤ peelingRate p * s)).2
    (by simpa only [mul_comm (peelingRate p) s] using (lt_div_iff₀ ha).mp hs)
  have ht : A.minHeight T j ≠ ⊤ := by
    intro ht
    have hz : A.cycle T [] j = [] := Twigs.minOn_eq_top_iff.mp ht
    have hlen : ((A.cycle T [] j).length : ℝ) ≤ ε * p := by
      rw [hz, List.length_nil, Nat.cast_zero]
      positivity
    exact (not_lt_of_ge (hk.2 hlen)) hj
  have hfloor : ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ)⌋₊ = j := by
    change ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ)⌋₊ = ⌊peelingRate p * s⌋₊
    change ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ)⌋₊ =
      ⌊((peelingRate p * s : ℝ≥0) : ℝ)⌋₊
    rw [NNReal.coe_mul, peelingRate, NNReal.coe_rpow, NNReal.coe_natCast]
  simp only [cutoffPair, hfloor, cutoffIndex_eq_of_isLeast hk, meshPath]
  change ((A.minHeight T ⌊(min (j : ℝ≥0∞) (k : ℝ≥0∞)).toReal⌋₊).toNat : ℝ) / √(p : ℝ) =
    ((rootHeight A T j : ℝ≥0) / layerRate p : ℝ≥0)
  rw [min_eq_left (by exact_mod_cast hj.le : (j : ℝ≥0∞) ≤ k), ENNReal.toReal_natCast,
    Nat.floor_natCast, rootHeight_eq hA ht]
  simp [layerRate]

/-- Joint convergence of shrinking-cutoff observations and vanishing subsequent excursions
give convergence of the original root sizes, on any realization of those observations. -/
theorem j1Tendsto_relativeSize_of_cutoffPair {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) {T : ℕ → Triangulation} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {k : ℕ → ℕ}
    (hk : ∀ n, IsLeast {i | ((A.cycle (T n) [] i).length : ℝ) ≤ ε n * p n} (k n))
    (ha : Tendsto (fun n => peelingRate (p n)) atTop atTop)
    (hc : Tendsto (fun n => layerRate (p n)) atTop atTop)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hd : Tendsto y atTop atBot)
    (hζ : lifetime (3 / 2) y ≠ ⊤) (hB : lifetime (1 / 2) y ≠ ⊤)
    (hpair : J1Tendsto (fun n => cutoffPair A (ε n) (p n) (T n)) (fullLimitPair y))
    (hmark : Tendsto (fun n => (((k n : ℝ≥0) / peelingRate (p n) : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 (rootLifetime y)))
    (htail : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j ≥ k n, ((A.cycle (T n) [] j).length : ℝ) / p n ≤ δ) :
    J1Tendsto (fun n t => (A.relativeSize (T n) [] ⌊layerRate (p n) * t⌋₊ : ℝ) / p n)
      (cellXBar y) := by
  have hX := NodeB2.J1Tendsto.comp_lipschitz hpair (Φ := Prod.fst) LipschitzWith.prod_fst
  have hHt := NodeB2.J1Tendsto.comp_lipschitz hpair (Φ := Prod.snd) LipschitzWith.prod_snd
  have hHl := hHt.tendstoLocallyUniformly_of_continuous
    (NNReal.continuous_coe.comp (continuous_stoppedLampertiHeight hy hζ hB))
  let a := fun n => peelingRate (p n)
  let c := fun n => layerRate (p n)
  let u := fun n j => ((A.cycle (T n) [] j).length : ℝ) / p n
  have hu : J1Tendsto (fun n => meshPath (a n) (u n)) (fun s => cellXTilde y (2 * tTri * s)) := by
    convert hX using 1 <;> rfl
  have hb (R : ℝ≥0) (hR : R ∈ beforeAbsorption (rootLifetime y)) :
      TendstoUniformlyOn
        (fun n => meshPath (a n) (fun j => (rootHeight A (T n) j : ℝ≥0) / c n))
        (lampertiHeight y) atTop (Iic R) := by
    have hlim := tendstoLocallyUniformly_iff_forall_isCompact.mp hHl (Iic R)
      (by rw [← Icc_bot]; exact isCompact_Icc)
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro η hη
    filter_upwards [hlim η hη, hmark.eventually (Ioi_mem_nhds hR)] with n hn hnR t ht
    have htr : t < (k n : ℝ≥0) / a n := ht.trans_lt (ENNReal.coe_lt_coe.mp hnR)
    have hpre : t ∈ beforeAbsorption (rootLifetime y) :=
      (ENNReal.coe_le_coe.mpr ht).trans_lt hR
    have he := cutoffPair_height_before_cutoff hA (hp n) (hε n) (hk n) htr
    have hh := hn t ht
    classical
    change dist (stoppedLampertiHeight y t : ℝ) (cutoffPair A (ε n) (p n) (T n) t).2 < η at hh
    rw [stoppedLampertiHeight, ite_eq_left hpre, he] at hh
    simpa only [a, c, meshPath, NNReal.dist_eq, Real.dist_eq, NNReal.coe_div,
      NNReal.coe_natCast] using hh
  have hζfin : rootLifetime y ≠ ⊤ :=
    ENNReal.div_ne_top hζ (by exact_mod_cast peelingSpeed_pos.ne')
  have hkBound : ∀ᶠ n in atTop, (k n : ℝ≥0) / a n ≤ (rootLifetime y).toNNReal + 1 := by
    have h := (ENNReal.tendsto_toNNReal hζfin).comp hmark
    filter_upwards [h.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))]
      with n hn
    exact hn.le
  have hs := smallAfterEntrance_of_bounded_cutoffs ha hu (smallBeforeAbsorption_cellXTilde hy hd)
    (fun _ h => cellXTilde_posLowerBound hy h) hkBound (fun δ hδ => by
      filter_upwards [htail δ hδ] with n hn j hj
      simpa only [abs_of_nonneg (by dsimp [u]; positivity : 0 ≤ u n j)] using hn j hj)
  exact j1Tendsto_relativeSize_root hA ha hc hy hd hu hb hs


/-- On a coupled space, the joint observations from a summably shrinking cutoff determine
almost-sure convergence of the rescaled root sizes. -/
theorem ae_j1Tendsto_relativeSize_of_cutoffPair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (hpInf : Tendsto p atTop atTop) {T : ℕ → Ω → Triangulation} (hT : ∀ n, Measurable (T n))
    (hlaw : ∀ n, μ.map (T n) = boltzmann (p n))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hs : Summable (fun n => (ε n) ^ 3))
    {ξ : Ω → ℝ≥0 → ℝ}
    (hξ : ∀ᵐ ω ∂μ, IsCadlag (ξ ω) ∧ Tendsto (ξ ω) atTop atBot ∧
      lifetime (3 / 2) (ξ ω) ≠ ⊤ ∧ lifetime (1 / 2) (ξ ω) ≠ ⊤)
    (hobs : ∀ᵐ ω ∂μ, J1Tendsto (fun n => cutoffPair A (ε n) (p n) (T n ω))
      (fullLimitPair (ξ ω)) ∧ Tendsto (fun n => cutoffIndex A (ε n) (p n) (T n ω) /
        ENNReal.ofReal ((p n : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 (rootLifetime (ξ ω)))) :
    ∀ᵐ ω ∂μ, J1Tendsto
      (fun n t => (A.relativeSize (T n ω) [] ⌊layerRate (p n) * t⌋₊ : ℝ) / p n)
      (cellXBar (ξ ω)) := by
  have hf : ∀ᵐ ω ∂μ, ∀ n, Finite (T n ω).Dart := by
    refine ae_all_iff.2 fun n =>
      ae_of_ae_map (p := fun U : Triangulation => Finite U.Dart) (hT n).aemeasurable ?_
    rw [hlaw n]
    exact (BoltzmannProbability.ae_finite_perimeter (p n)).mono fun _ h => h.1
  have hsmall := ae_smallRootExcursions hA hp hT hlaw hε hs
  filter_upwards [hf, hsmall, hξ, hobs] with ω hfin htail ⟨hy, hd, hζ, hB⟩ ⟨hpair, hmark⟩
  have hcut (n : ℕ) :
      ∃ k, IsLeast {i | ((A.cycle (T n ω) [] i).length : ℝ) ≤ ε n * p n} k := by
    let := hfin n
    exact exists_isLeast_cutoff hA (hε n)
  choose k hk using hcut
  have hmark' := hmark.congr fun n => scaled_cutoffIndex_eq (hp n) (hk n)
  exact j1Tendsto_relativeSize_of_cutoffPair hA hp hε hk (tendsto_peelingRate.comp hpInf)
    (tendsto_layerRate.comp hpInf) hy hd hζ hB hpair hmark'
    (fun δ hδ => (htail δ hδ).mono fun n hn j hj => hn _ _ hj (hk n).1)

private noncomputable def rootPath (A : PeelingAlgorithm) (p : ℕ)
    (T : Triangulation) (t : ℝ≥0) : ℝ :=
  (A.relativeSize T [] ⌊layerRate p * t⌋₊ : ℝ) / p

private theorem aePath_rootPath (h13 : HeightClockInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (p : ℕ) :
    AEPath (boltzmann p) (rootPath A p) := by
  refine ⟨fun t => ?_, Eventually.of_forall fun T =>
    isCadlag_relativeSize_root hA T p (layerRate p)⟩
  by_cases hp : p = 0
  · subst p
    simp [rootPath]
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  let ε : ℝ := 1 / (2 * p)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : ε * (p : ℝ) = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hpair : AEPath (boltzmann p) (cutoffPair A ε p) :=
    (h13 A hA Ω μ ξ hξ ε hε).aePath p
  apply ((measurable_sampledCutoffPath p t).comp_aemeasurable hpair.aemeasurable).congr
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  let := hT.1
  obtain ⟨k, hk⟩ := exists_isLeast_cutoff (T := T) (p := p) hA hε.le
  have hzero : (A.cycle T [] k).length = 0 := by
    have hh := hk.1
    change ((A.cycle T [] k).length : ℝ) ≤ ε * p at hh
    rw [he] at hh
    by_contra hn
    have h1 : (1 : ℝ) ≤ (A.cycle T [] k).length := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith
  have hnil := List.length_eq_zero_iff.mp hzero
  have hkTop : A.minHeight T k = ⊤ := Twigs.minOn_eq_top_iff.mpr hnil
  have hsmall (j : ℕ) (hj : k ≤ j) :
      ((A.cycle T [] j).length : ℝ) / p ≤ 0 := by
    have hjTop : A.minHeight T j = ⊤ :=
      top_le_iff.mp (hkTop ▸ Twigs.minHeight_mono PeelingD2.reachableRegions hA T hj)
    have hjnil := Twigs.minOn_eq_top_iff.mp hjTop
    simp [hjnil]
  exact dist_le_zero.mp (dist_sampledCutoffPath_relativeSize_le hA hp0 le_rfl hk hsmall t)


private abbrev Observation := CadlagPath (ℝ × ℝ) × ℝ≥0∞

private noncomputable def rootObservation (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) : Observation :=
  pairPath (cutoffPair A ε p)
    (fun U => cutoffIndex A ε p U / ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ))) T

private noncomputable def limitObservation (y : ℝ≥0 → ℝ) : Observation :=
  (CadlagPath.ofFun (fullLimitPair y), rootLifetime y)

private theorem map_snd_map_pair {B C D : Type*}
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : ProbabilityMeasure B) {g : B → C} {h : B → D}
    (hg : AEMeasurable g (P : Measure B)) (hh : AEMeasurable h (P : Measure B)) :
    (P.map (fun w => (g w, h w))).map Prod.snd = P.map h := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hg.prodMk hh)]
  rfl

private theorem ae_comp_of_map {B C : Type*} [MeasurableSpace B] [MeasurableSpace C]
    {P : Measure B} {f : B → C} (hf : Measurable f) {Q : Measure C} (h : P.map f = Q)
    {s : Set C} (hs : MeasurableSet s) (ha : ∀ᵐ c ∂Q, c ∈ s) :
    ∀ᵐ b ∂P, f b ∈ s := (ae_map_iff hf.aemeasurable hs).mp (h.symm ▸ ha)

set_option maxHeartbeats 800000 in
private theorem tendstoInLaw_rootPath_of_jointLaw
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (hpInf : Tendsto p atTop atTop) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hs : Summable (fun n => (ε n) ^ 3))
    (hRoot : ∀ n, AEPath (boltzmann (p n)) (rootPath A (p n)))
    (hcut : ∀ n, AEPath (boltzmann (p n)) (cutoffPair A (ε n) (p n)))
    (hmark : ∀ n, AEMeasurable (fun T => (rootObservation A (ε n) (p n) T).2)
      (boltzmann (p n)))
    (hFull : AEPath μ (fun ω => fullLimitPair (ξ ω)))
    (hLife : AEMeasurable (fun ω => rootLifetime (ξ ω)) μ)
    (hZ : AEPath μ (fun ω => cellXBar (ξ ω)))
    (hconv :
      letI : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
        fun n => boltzmannProbability (p n) (hp n)
      Tendsto (fun n => jointLaw (boltzmann (p n)) (cutoffPair A (ε n) (p n))
        (fun T => (rootObservation A (ε n) (p n) T).2)) atTop
        (𝓝 (jointLaw μ (fun ω => fullLimitPair (ξ ω)) (fun ω => rootLifetime (ξ ω))))) :
    TendstoInLaw atTop (fun n => boltzmann (p n)) (fun n => rootPath A (p n)) μ
      (fun ω => cellXBar (ξ ω)) := by
  let C n := BoltzmannRep (p n)
  let : ∀ n, IsProbabilityMeasure (boltzmannRepMeasure (p n)) :=
    fun n => isProbabilityMeasure_boltzmannRepMeasure (hp n)
  let : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
    fun n => boltzmannProbability (p n) (hp n)
  let P (n : ℕ) : ProbabilityMeasure (C n) := ⟨boltzmannRepMeasure (p n), inferInstance⟩
  let I : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  let F (n : ℕ) (c : C n) := rootObservation A (ε n) (p n) c.triangulation
  let D (ω : Ω) := CadlagPath.ofFun (ξ ω)
  let G (ω : Ω) := limitObservation (ξ ω)
  have hD : AEMeasurable D μ := (show AEPath μ ξ from
    ⟨fun t => (hξ.measurable t).aemeasurable, hξ.cadlag⟩).aemeasurable_ofFun
  have hG : AEMeasurable G μ := hFull.aemeasurable_pairPath hLife
  have hF (n : ℕ) : Measurable (F n) := measurable_of_countable _
  let J (n : ℕ) : ProbabilityMeasure (C n × Observation) :=
    (P n).map (fun c => (c, F n c))
  let Q : ProbabilityMeasure (CadlagPath ℝ × Observation) := I.map (fun w => (D w, G w))
  have hj (n : ℕ) : (J n).map Prod.snd =
      jointLaw (boltzmann (p n)) (cutoffPair A (ε n) (p n))
        (fun T => (rootObservation A (ε n) (p n) T).2) := by
    rw [show (J n).map Prod.snd = (P n).map (F n) from
      map_snd_map_pair (P n) measurable_id.aemeasurable (hF n).aemeasurable]
    apply ProbabilityMeasure.toMeasure_injective
    change (boltzmannRepMeasure (p n)).map (F n) = _
    rw [toMeasure_jointLaw, ← map_boltzmannRepMeasure (p n)]
    exact (AEMeasurable.map_map_of_aemeasurable (by
      rw [map_boltzmannRepMeasure]
      exact (hcut n).aemeasurable_pairPath (hmark n))
      (measurable_of_countable BoltzmannRep.triangulation).aemeasurable).symm
  have hq : Q.map Prod.snd =
      jointLaw μ (fun ω => fullLimitPair (ξ ω)) (fun ω => rootLifetime (ξ ω)) :=
    map_snd_map_pair I hD hG
  have hweak : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 (Q.map Prod.snd)) := by
    simp_rw [hj, hq]
    exact hconv
  obtain ⟨K, L, X, Y, hK, hL, hX, hY, hKX, hLY, hXY⟩ :=
    exists_joint_observation_representation J Q hweak
  let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
  let T (n : ℕ) (w : unitInterval × unitInterval) := (K n w).triangulation
  have hT (n : ℕ) : Measurable (T n) :=
    (measurable_of_countable BoltzmannRep.triangulation).comp (hK n)
  have hTlaw (n : ℕ) : V.map (T n) = boltzmann (p n) := by
    let f : C n × Observation → Triangulation := BoltzmannRep.triangulation ∘ Prod.fst
    have hf : Measurable f := (measurable_of_countable _).comp measurable_fst
    have hh := congrArg (Measure.map f) (hKX n)
    rw [Measure.map_map hf ((hK n).prodMk (hX n))] at hh
    change V.map (T n) =
      ((boltzmannRepMeasure (p n)).map (fun c : C n => (c, F n c))).map f at hh
    calc
      _ = _ := hh
      _ = (boltzmannRepMeasure (p n)).map BoltzmannRep.triangulation :=
        Measure.map_map hf (measurable_id.prodMk (hF n))
      _ = boltzmann (p n) := map_boltzmannRepMeasure _
  have hXd (n : ℕ) : ∀ᵐ w ∂V, X n w = F n (K n w) := by
    refine ae_comp_of_map ((hK n).prodMk (hX n)) (hKX n)
      (measurableSet_eq_fun measurable_snd ((hF n).comp measurable_fst)) ?_
    change ∀ᵐ c ∂(boltzmannRepMeasure (p n)).map (fun c : C n => (c, F n c)),
      c ∈ {c | c.2 = F n c.1}
    exact (ae_map_iff (measurable_id.prodMk (hF n)).aemeasurable
      (measurableSet_eq_fun measurable_snd ((hF n).comp measurable_fst))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hCutCadlag (n : ℕ) : ∀ᵐ w ∂V, IsCadlag (cutoffPair A (ε n) (p n) (T n w)) := by
    apply ae_of_ae_map (p := fun U => IsCadlag (cutoffPair A (ε n) (p n) U))
      (hT n).aemeasurable
    rw [hTlaw n]
    exact (hcut n).2
  have hYd : ∀ᵐ w ∂V, LimitDriverMatches (L w) (Y w) := by
    apply ae_comp_of_map (hL.prodMk hY) hLY measurableSet_limitDriverMatches
    change ∀ᵐ c ∂μ.map (fun w => (D w, G w)), c ∈ {c | LimitDriverMatches c.1 c.2}
    apply (ae_map_iff (hD.prodMk hG) measurableSet_limitDriverMatches).mpr
    filter_upwards [
      (show AEPath μ ξ from ⟨fun t => (hξ.measurable t).aemeasurable, hξ.cadlag⟩).ofFun_ae_eq,
      hFull.ofFun_ae_eq, Xi.ae_tendsto_atBot hξ,
      CellMoments.ae_lifetime_lt_top hξ (by norm_num : (0 : ℝ) < 3 / 2),
      CellMoments.ae_lifetime_lt_top hξ (by norm_num : (0 : ℝ) < 1 / 2)] with w hw hf hd h3 h1
    exact ⟨hw.symm ▸ hd, hw.symm ▸ h3.ne, hw.symm ▸ h1.ne,
      congrArg rootLifetime hw.symm, fun t => by
        change (CadlagPath.ofFun (fullLimitPair (ξ w))) _ = _
        exact (congrFun hf _).trans (congrArg (fun y => fullLimitPair y _) hw.symm)⟩
  have hpath := ae_j1Tendsto_relativeSize_of_cutoffPair hA hp hpInf hT hTlaw hε hs
    (ξ := fun w => ⇑(L w)) (hYd.mono fun w h => ⟨(L w).isCadlag, h.1, h.2.1, h.2.2.1⟩)
    (by
      filter_upwards [hXY, hYd, ae_all_iff.2 hXd, ae_all_iff.2 hCutCadlag]
        with w hw hy hx hc
      refine ⟨?_, ?_⟩
      · have hh := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp
          ((continuous_fst.tendsto (Y w)).comp hw)
        rw [hy.path_eq] at hh
        have he : (fun n => ⇑((X n w).1)) = fun n => cutoffPair A (ε n) (p n) (T n w) := by
          funext n
          rw [hx n]
          exact CadlagPath.coe_ofFun (hc n)
        change J1Tendsto (fun n => ⇑((X n w).1)) (fullLimitPair (L w)) at hh
        rwa [he] at hh
      · have hh := (continuous_snd.tendsto (Y w)).comp hw
        rw [hy.2.2.2.1] at hh
        exact hh.congr fun n => congrArg Prod.snd (hx n))
  have hLlaw : V.map L = μ.map D := by
    have hh := congrArg (Measure.map Prod.fst) hLY
    rw [Measure.map_map measurable_fst (hL.prodMk hY)] at hh
    change V.map L = (μ.map (fun w => (D w, G w))).map Prod.fst at hh
    exact hh.trans (AEMeasurable.map_map_of_aemeasurable
      measurable_fst.aemeasurable (hD.prodMk hG))
  have hbar (t : ℝ≥0) : Measurable fun y : CadlagPath ℝ => cellXBar y t :=
    (CellMeasurable.measurable_lamperti (fun y : CadlagPath ℝ => y.isCadlag)
      CadlagPath.measurable_eval (1 / 2)).comp (measurable_id.prodMk measurable_const)
  have hcoupledZ : AEPath V (fun w => cellXBar (L w)) := by
    refine ⟨fun t => ((hbar t).comp hL).aemeasurable, ?_⟩
    filter_upwards [hYd] with w hw
    exact isCadlag_comp_monotone
      (LampertiPath.isCadlag_lamperti (L w).isCadlag hw.1)
      (continuous_const.mul continuous_id)
      (fun _ _ hle => mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ 2 * tTri / aTri))
  have hcoupledX (n : ℕ) : AEPath V (fun w => rootPath A (p n) (T n w)) := by
    refine ⟨fun t => ?_, Eventually.of_forall fun w =>
      isCadlag_relativeSize_root hA (T n w) (p n) (layerRate (p n))⟩
    have hh := (hRoot n).1 t
    rw [← hTlaw n] at hh
    exact hh.comp_aemeasurable (hT n).aemeasurable
  have hcoupled : TendstoInLaw atTop (fun _ => V)
      (fun n w => rootPath A (p n) (T n w)) V (fun w => cellXBar (L w)) :=
    tendstoInLawJoint_of_ae_tendsto hcoupledX (fun _ => aemeasurable_const) hcoupledZ
      aemeasurable_const (hpath.mono fun _ h => ⟨h, tendsto_const_nhds⟩)
  refine ⟨fun n => ⟨(hRoot n).1, aemeasurable_const⟩, ⟨hZ.1, aemeasurable_const⟩,
    fun n => (hRoot n).2, hZ.2, ?_⟩
  intro Φ hm hb hc
  have he (n : ℕ) : (∫ w, Φ (rootPath A (p n) (T n w), ()) ∂V) =
      ∫ U, Φ (rootPath A (p n) U, ()) ∂boltzmann (p n) := by
    have hh := (hm.comp_aemeasurable
      ((hRoot n).aemeasurable.prodMk (aemeasurable_const (b := ())))).aestronglyMeasurable
    rw [← hTlaw n] at hh ⊢
    exact (integral_map (hT n).aemeasurable hh).symm
  have hlim : (∫ w, Φ (cellXBar (L w), ()) ∂V) = ∫ w, Φ (cellXBar (ξ w), ()) ∂μ := by
    have hΦ : Measurable fun y : CadlagPath ℝ => Φ (cellXBar y, ()) :=
      hm.comp ((measurable_pi_iff.mpr hbar).prodMk measurable_const)
    calc
      _ = ∫ y, Φ (cellXBar y, ()) ∂V.map L :=
        (integral_map hL.aemeasurable hΦ.aestronglyMeasurable).symm
      _ = ∫ w, Φ (cellXBar (D w), ()) ∂μ := by
        rw [hLlaw, integral_map hD hΦ.aestronglyMeasurable]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [(show AEPath μ ξ from
          ⟨fun t => (hξ.measurable t).aemeasurable, hξ.cadlag⟩).ofFun_ae_eq] with w hw
        exact congrArg (fun y => Φ (cellXBar y, ())) hw
  simpa only [he, hlim] using hcoupled.2.2.2.2 Φ hm hb hc


private theorem aePath_cellXBar {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    AEPath μ (fun w => cellXBar (ξ w)) := by
  let D (w : Ω) := CadlagPath.ofFun (ξ w)
  have hD : AEPath μ ξ := ⟨fun t => (hξ.measurable t).aemeasurable, hξ.cadlag⟩
  refine ⟨fun t => ?_, ?_⟩
  · have hm : Measurable fun y : CadlagPath ℝ => cellXBar y t :=
      (CellMeasurable.measurable_lamperti (fun y : CadlagPath ℝ => y.isCadlag)
        CadlagPath.measurable_eval (1 / 2)).comp (measurable_id.prodMk measurable_const)
    apply (hm.comp_aemeasurable hD.aemeasurable_ofFun).congr
    filter_upwards [hD.ofFun_ae_eq] with w hw
    exact congrFun (congrArg cellXBar hw) t
  · filter_upwards [hξ.cadlag, Xi.ae_tendsto_atBot hξ] with w hc hd
    exact isCadlag_comp_monotone (LampertiPath.isCadlag_lamperti hc hd)
      (continuous_const.mul continuous_id)
      (fun _ _ hle => mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ 2 * tTri / aTri))

/-- The convergence of Proposition 12 follows from the joint height-clock input of Lemma 13. -/
theorem _root_.PlanarMapsGrowthFragmentations.proposition12_of_lemma13
    (h13 : HeightClockInput.{u}) : Proposition12.{u} := by
  intro A hA Ω _ μ _ ξ hξ
  have hR := aePath_rootPath h13 hA hξ
  have hZ := aePath_cellXBar hξ
  change TendstoInLaw atTop boltzmann (fun p T t =>
    (A.relativeSize T [] ⌊√(p : ℝ) * (t : ℝ)⌋₊ : ℝ) / p) μ (fun ω => cellXBar (ξ ω))
  have he (p : ℕ) (T : Triangulation) (t : ℝ≥0) :
      rootPath A p T t = (A.relativeSize T [] ⌊√(p : ℝ) * (t : ℝ)⌋₊ : ℝ) / p := by
    change (A.relativeSize T [] ⌊((layerRate p * t : ℝ≥0) : ℝ)⌋₊ : ℝ) / p = _
    rw [NNReal.coe_mul, layerRate, Real.coe_sqrt, NNReal.coe_natCast]
  simp_rw [← he]
  apply tendstoInLawJoint_of_nat_add hR (fun _ => aemeasurable_const) 1
  apply tendstoInLawJoint_of_subseq' (fun n => hR (n + 1)) (fun _ => aemeasurable_const) hZ
    aemeasurable_const
  intro ns hns
  let p n := ns n + 1
  have hp (n : ℕ) : 1 ≤ p n := Nat.succ_pos _
  have hpInf : Tendsto p atTop atTop := (tendsto_add_atTop_nat 1).comp hns
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun n => (ε n) ^ 3) := by
    have hh := summable_geometric_of_lt_one (r := (1 / 2 : ℝ) ^ 3)
      (by norm_num) (by norm_num)
    refine hh.congr fun n => ?_
    dsimp [ε]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  obtain ⟨m, hm, -, hconv⟩ :=
    exists_tendsto_diagonal_cutoff_jointLaw h13 hA hξ hε hε0 hpInf hp (fun _ => 0)
  have hFull := cutoffLimit_tendstoInLawJoint h13 hA hξ hε hε0
  refine ⟨m, tendstoInLaw_rootPath_of_jointLaw hA hξ (fun n => hp (m n))
    (hpInf.comp hm.tendsto_atTop) (fun n => (hε n).le) hs (fun n => hR (p (m n)))
    (fun n => (h13 A hA Ω μ ξ hξ (ε n) (hε n)).aePath (p (m n)))
    (fun n => (h13 A hA Ω μ ξ hξ (ε n) (hε n)).aemeasurable_mark (p (m n)))
    hFull.aePath_limit hFull.aemeasurable_mark_limit hZ hconv⟩

end PlanarMapsGrowthFragmentations.Proposition12Node
