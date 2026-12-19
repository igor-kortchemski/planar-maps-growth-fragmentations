/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BoltzmannCoupling
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# Removing the exponential holding times on the coupled space
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node K4InverseSampling

private def badArrival (a R : ℝ≥0) (ε : ℝ) : Set (ℕ → ℝ) :=
  {e | ∃ k ≤ ⌊a * R⌋₊ + 1, ε * (a : ℝ) < |twigArrival e k - (k : ℝ)|}

private theorem measurableSet_badArrival (a R : ℝ≥0) (ε : ℝ) :
    MeasurableSet (badArrival a R ε) := by
  rw [show badArrival a R ε =
    ⋃ k : ℕ, ⋃ _ : k ≤ ⌊a * R⌋₊ + 1,
      {e | ε * (a : ℝ) < |twigArrival e k - (k : ℝ)|} by ext e; simp [badArrival]]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).sub measurable_const))

private theorem tendsto_badArrival {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => twigGapLaw (badArrival (a n) R ε)) atTop (𝓝 0) := by
  let S (N : ℕ) := ⋃ n : ℕ, ⋃ _ : N ≤ n, badArrival (a n) R ε
  have hS (N : ℕ) : MeasurableSet (S N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_badArrival _ _ _
  have hmono : Antitone S := by
    intro n m h e he
    simp only [S, mem_iUnion] at he ⊢
    obtain ⟨k, hk, he⟩ := he
    exact ⟨k, h.trans hk, he⟩
  have hzero : twigGapLaw (⋂ N, S N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [twigArrival_strongLaw] with e he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_scaledArrival_le he.2 ha R hε)
    intro hm
    obtain ⟨n, hn, k, hk, hbad⟩ := by
      simpa only [S, mem_iUnion, badArrival, mem_ofPred_eq] using mem_iInter.mp hm N
    exact (not_lt_of_ge (hN n hn k hk)) hbad
  have hlim := tendsto_measure_iInter_atTop (μ := twigGapLaw)
    (fun N => (hS N).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hzero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => measure_mono fun _ he =>
      mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, he⟩⟩

private theorem close_of_good_arrival {a R : ℝ≥0} {ε : ℝ} {e : ℕ → ℝ} (ha : 0 < a)
    (he : ∀ k, 0 < e k) (hdiv : Tendsto (twigArrival e) atTop atTop)
    (hgood : e ∉ badArrival a R ε) :
    ∀ t ≤ R, dist (scaledTwigClock e he hdiv ha t) t ≤ ε := by
  intro t ht
  have haf : 0 < (a : ℝ) := ha
  have hfloor : ⌊a * t⌋₊ ≤ ⌊a * R⌋₊ := Nat.floor_mono (mul_le_mul_right ht a)
  have heq : linearArrival e (a * t) / (a : ℝ) - t =
      (linearArrival e (a * t) - ((a * t : ℝ≥0) : ℝ)) / (a : ℝ) := by
    rw [NNReal.coe_mul]
    field_simp
  have hN (k : ℕ) (hk : k ≤ ⌊a * R⌋₊ + 1) :
      |twigArrival e k - (k : ℝ)| ≤ ε * (a : ℝ) :=
    not_lt.mp fun h => hgood ⟨k, hk, h⟩
  change ⌊((a * t : ℝ≥0) : ℝ)⌋₊ ≤ ⌊a * R⌋₊ at hfloor
  have hb := linearArrival_error_of_neighbors e (a * t) (ε * a)
    (hN _ (by omega)) (hN _ (by omega))
  rw [NNReal.dist_eq, scaledTwigClock_coe, heq, abs_div, abs_of_pos haf]
  exact (div_le_iff₀ haf).mpr hb

/-- On a further subsequence of a Boltzmann coupling, the same sampled maps have convergent
deterministic peeling careers. This removes the holding times without recoupling the maps. -/
theorem exists_subseq_coupled_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : PeelingAlgorithm) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop)
    {T : ℕ → Ω → Triangulation × (Ulam × ℕ → ℝ)}
    (hT : ∀ n, MeasurePreserving (T n) μ (mapWithClocksLaw (p n)))
    {x : Ω → Ulam → ℝ≥0 → ℝ} (F : Finset Ulam)
    (hpath : ∀ᵐ w ∂μ, ∀ u ∈ F, J1Tendsto
      (fun n => mapAgeTwig A (p n) (T n w) u) (x w u)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂μ, ∀ u ∈ F, J1Tendsto
      (fun n => meshPath ((p (r n) : ℝ≥0) ^ (3 / 2 : ℝ))
        (fun k => ((A.cycle (T (r n) w).1 u k).length : ℝ) / p (r n))) (x w u) := by
  let a (n : ℕ) : ℝ≥0 := (p n : ℝ≥0) ^ (3 / 2 : ℝ)
  let e (n : ℕ) (w : Ω) (u : Ulam) (k : ℕ) := (T n w).2 (u, k)
  have ha (n : ℕ) : 0 < a n :=
    NNReal.rpow_pos (show (0 : ℝ≥0) < (p n : ℝ≥0) by exact_mod_cast hp n)
  have hatop : Tendsto a atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simpa only [a, NNReal.coe_rpow, NNReal.coe_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp htop)
  have he (n : ℕ) (u : Ulam) : MeasurePreserving (fun w => e n w u) μ twigGapLaw := by
    refine ⟨Measurable.of_eval fun k => (measurable_pi_apply (u, k)).comp
      (measurable_snd.comp (hT n).measurable), ?_⟩
    change μ.map ((fun (z : Triangulation × (Ulam × ℕ → ℝ)) k => z.2 (u, k)) ∘ T n) = _
    have hm : Measurable (fun (z : Triangulation × (Ulam × ℕ → ℝ)) k => z.2 (u, k)) :=
      Measurable.of_eval fun k => (measurable_pi_apply (u, k)).comp measurable_snd
    rw [← Measure.map_map hm (hT n).measurable, (hT n).map_eq]
    exact twig_gaps_map (p n) (hp n) u
  have hgood : ∀ᵐ w ∂μ, ∀ n u,
      (∀ k, 0 < e n w u k) ∧ Tendsto (twigArrival (e n w u)) atTop atTop :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun u => (he n u).quasiMeasurePreserving.ae
      twigGapLaw_ae_good
  let bad (i : Ulam × ℕ × ℕ) (n : ℕ) :=
    (fun w => e n w i.1) ⁻¹' badArrival (a n) i.2.1 (1 / (i.2.2 + 1 : ℝ))
  have hb (i : Ulam × ℕ × ℕ) : Tendsto (fun n => μ (bad i n)) atTop (𝓝 0) := by
    refine (tendsto_badArrival hatop (i.2.1 : ℝ≥0) (by positivity :
      0 < 1 / (i.2.2 + 1 : ℝ))).congr ?_
    intro n
    exact ((he n i.1).measure_preimage (measurableSet_badArrival _ _ _).nullMeasurableSet).symm
  obtain ⟨r, hr, hclock⟩ := exists_subseq_ae_avoid μ bad hb
  refine ⟨r, hr, ?_⟩
  filter_upwards [hpath, hgood, hclock] with w hw hg hc u hu
  let f (n : ℕ) := mapAgeTwig A (p (r n)) (T (r n) w) u
  let g (n : ℕ) := meshPath (a (r n))
    (fun k => ((A.cycle (T (r n) w).1 u k).length : ℝ) / p (r n))
  have hf : J1Tendsto f (x w u) := (hw u hu).subseq hr
  change J1Tendsto g (x w u)
  rw [j1Tendsto_iff_j1Near] at hf ⊢
  intro R η hη
  let θ := η / 2
  have hθ : 0 < θ := half_pos hη
  let d : ℝ≥0 := θ.toNNReal
  let q : ℕ := ⌈((R + d + d : ℝ≥0) : ℝ)⌉₊
  have hq : R + d + d ≤ (q : ℝ≥0) := by
    exact_mod_cast Nat.le_ceil (((R + d + d : ℝ≥0) : ℝ))
  obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hθ).exists
  filter_upwards [hf R θ hθ, hc (u, q, k)] with n hn hbn
  let c := scaledTwigClock (e (r n) w u) (hg (r n) u).1 (hg (r n) u).2 (ha (r n))
  have hce (t : ℝ≥0) : f n (c t) = g n t := by
    change mapAgeTwig A (p (r n)) (T (r n) w) u (c t) = _
    rw [mapAgeTwig]
    change holdingPath (a (r n)) (e (r n) w u)
      (fun k => ((A.cycle (T (r n) w).1 u k).length : ℝ) / p (r n)) (c t) = _
    exact holdingPath_comp_scaledTwigClock (hg (r n) u).1 (hg (r n) u).2 (ha (r n)) _ t
  have hnear : J1Near (R + d + d) θ (f n) (g n) :=
    J1Near.of_local c (fun t ht =>
      (close_of_good_arrival (ha (r n)) (hg (r n) u).1 (hg (r n) u).2 hbn t
        (ht.trans hq)).trans hk.le) (fun t _ => by rw [hce]; simpa using hθ.le)
  have hd : (d : ℝ) = θ := Real.coe_toNNReal _ hθ.le
  exact (J1Near.trans hd.ge (hnear.symm hd.ge) hn).mono le_rfl (add_halves η).le

/-- Couple the deterministic peeling steps and the stopped height errors, with the original
Boltzmann law at every selected index. -/
theorem exists_coupledBoltzmann_floor_and_clock_errors
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    (hApprox : Corollary18Node.TwigStoppedHeightApproximation)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop)
    {I : Type*} [Countable I]
    (v : I → Ulam) (ε δ b B : I → ℝ) (L : I → ℝ≥0)
    (hε : ∀ i, 0 < ε i) (hδ : ∀ i, 0 < δ i) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B i) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ (r : ℕ → ℕ) (_ : StrictMono r) (T : ℕ → unitInterval × Ω → Triangulation),
      (∀ n, MeasurePreserving (T n) P (boltzmann (p (r n)))) ∧
      ∀ᵐ w ∂P,
        (∀ u ∈ F, J1Tendsto (fun n => meshPath ((p (r n) : ℝ≥0) ^ (3 / 2 : ℝ))
          (fun k => ((A.cycle (T n w) u k).length : ℝ) / p (r n)))
          (cell (3 / 2) (2 * tTri) (ξ w.2) u)) ∧
        ∀ i, ∀ᶠ n in atTop, T n w ∉
          badStoppedClock A (p (r n)) (v i) (ε i) (L i) (δ i) (b i) (B i) := by
  let P := (volume : Measure unitInterval).prod μ
  obtain ⟨r, hr, T, hT, hconv⟩ :=
    exists_coupledBoltzmann_age_and_clock_errors hA hApprox hξ F p hp htop v ε δ b B L hε hδ hb hB
  have hpath : ∀ᵐ w ∂P, ∀ u ∈ F, J1Tendsto
      (fun n => mapAgeTwig A (p (r n)) (T n w) u) (cell (3 / 2) (2 * tTri) (ξ w.2) u) := by
    filter_upwards [hconv] with w hw u hu
    obtain ⟨c, hclock, hvalues⟩ := hw.1
    refine ⟨c, hclock, fun R => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hvalues R) η hη] with n hn t ht
    exact (dist_le_pi_dist _ _ (⟨u, hu⟩ : F)).trans_lt (hn t ht)
  obtain ⟨s, hs, hfloor⟩ := exists_subseq_coupled_floor A (fun n => hp (r n))
    (htop.comp hr.tendsto_atTop) hT F hpath
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨r ∘ s, hr.comp hs, fun n w => (T (s n) w).1, ?_, ?_⟩
  · intro n
    exact (show MeasurePreserving Prod.fst (mapWithClocksLaw (p (r (s n))))
      (boltzmann (p (r (s n)))) from measurePreserving_fst).comp (hT (s n))
  · filter_upwards [hfloor, hconv] with w hf hc
    exact ⟨hf, fun i => hs.tendsto_atTop.eventually (hc.2 i)⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
