/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitClock
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

/-!
# Transfer of path convergence to exponential holding times
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open K4Clocks

/-- The counting index of the first strictly subsequent arrival. -/
noncomputable def holdingIndex (e : ℕ → ℝ) (t : ℝ) : ℕ :=
  sInf {k | t < twigArrival e (k + 1)}

theorem holdingIndex_eq {e : ℕ → ℝ} (he : ∀ i, 0 < e i) {t : ℝ} {k : ℕ}
    (h₁ : twigArrival e k ≤ t) (h₂ : t < twigArrival e (k + 1)) :
    holdingIndex e t = k := by
  apply (csInf_eq_iff ⟨k, h₂⟩ k).mpr
  refine ⟨h₂, fun i hi => ?_⟩
  have hm : Monotone (twigArrival e) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [twigArrival, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (he k).le
  by_contra! h
  exact (not_lt_of_ge ((hm (Nat.succ_le_of_lt h)).trans h₁)) hi

/-- Computing the holding index is jointly measurable in the gaps and the age. -/
theorem measurable_holdingIndex : Measurable (fun z : (ℕ → ℝ) × ℝ => holdingIndex z.1 z.2) := by
  classical
  let A (i : ℕ) := {z : (ℕ → ℝ) × ℝ | z.2 < twigArrival z.1 (i + 1)}
  have hm (i : ℕ) : MeasurableSet (A i) := by
    apply measurableSet_lt measurable_snd
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst
  apply measurable_to_countable'
  intro k
  have he : (fun z : (ℕ → ℝ) × ℝ => holdingIndex z.1 z.2) ⁻¹' {k} =
      (A k \ ⋃ i, ⋃ _ : i < k, A i) ∪ ((⋃ i, A i)ᶜ ∩ {z | k = 0}) := by
    ext z
    let B := {i | z.2 < twigArrival z.1 (i + 1)}
    by_cases h : B.Nonempty
    · have hnot : z ∉ (⋃ i, A i)ᶜ := by
        obtain ⟨i, hi⟩ := h
        exact fun hz => hz (mem_iUnion.mpr ⟨i, hi⟩)
      simp only [mem_preimage, mem_singleton_iff, mem_union, Set.mem_sdiff, mem_iUnion,
        mem_inter_iff, hnot, false_and, or_false, holdingIndex]
      simp only [A, mem_ofPred_eq, exists_prop]
      change sInf B = k ↔ k ∈ B ∧ ¬ ∃ i, i < k ∧ i ∈ B
      rw [csInf_eq_iff h]
      exact and_congr_right (fun _ => ⟨fun h ⟨i, hi, hm⟩ => hi.not_ge (h i hm),
        fun h i hi => not_lt.mp fun hl => h ⟨i, hl, hi⟩⟩)
    · have hb : B = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have hno (i : ℕ) : z ∉ A i := fun hi => h ⟨i, hi⟩
      simp only [mem_preimage, mem_singleton_iff, mem_union, Set.mem_sdiff, mem_inter_iff, hno,
        false_and, false_or, mem_compl_iff, mem_iUnion, not_exists, forall_const,
        not_false_eq_true, true_and,
        mem_ofPred_eq, holdingIndex]
      change sInf B = k ↔ k = 0
      rw [hb, Nat.sInf_empty]
      exact eq_comm
  rw [he]
  exact ((hm k).diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i)).union
    ((MeasurableSet.iUnion hm).compl.inter (by by_cases hk : k = 0 <;> simp [hk]))

/-- Giving the integer-step career its exponential holding intervals at rate `v`. -/
noncomputable def holdingPath (v : ℝ≥0) (e : ℕ → ℝ) (w : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  w (holdingIndex e (v * t))

/-- The interpolating clock matches the holding and floor samplers exactly. -/
theorem holdingPath_comp_scaledTwigClock {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {v : ℝ≥0} (hv : 0 < v)
    (w : ℕ → ℝ) (t : ℝ≥0) :
    holdingPath v e w (scaledTwigClock e he hdiv hv t) = natFloorPath v w t := by
  have heq : (v : ℝ) * (scaledTwigClock e he hdiv hv t : ℝ) = linearArrival e (v * t) := by
    rw [scaledTwigClock_coe]
    field_simp [show (v : ℝ) ≠ 0 from (show 0 < (v : ℝ) from hv).ne']
  have hi := linearArrival_interval he (v * t)
  unfold holdingPath natFloorPath
  rw [heq, holdingIndex_eq he hi.1 hi.2, NNReal.coe_mul]

private theorem arrival_div_tendsto_atTop {e : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => twigArrival e n / n) atTop (𝓝 1)) :
    Tendsto (twigArrival e) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * b),
    eventually_ge_atTop (1 : ℕ)] with n hn hb hpos
  have ht := (lt_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hpos)).mp hn
  linarith

/-- The canonical exponential clocks have positive gaps and diverging arrivals. -/
theorem twigGapLaw_ae_good :
    ∀ᵐ e ∂twigGapLaw, (∀ i, 0 < e i) ∧ Tendsto (twigArrival e) atTop atTop :=
  twigArrival_strongLaw.mono fun _ h => ⟨h.1, arrival_div_tendsto_atTop h.2⟩

private def badVertices (v T : ℝ≥0) (ε : ℝ) : Set (ℕ → ℝ) :=
  {e | ∃ k ≤ ⌊((v * T : ℝ≥0) : ℝ)⌋₊ + 1, ε * (v : ℝ) < |twigArrival e k - (k : ℝ)|}

private theorem measurableSet_badVertices (v T : ℝ≥0) (ε : ℝ) :
    MeasurableSet (badVertices v T ε) := by
  rw [show badVertices v T ε =
    ⋃ k : ℕ, ⋃ _ : k ≤ ⌊((v * T : ℝ≥0) : ℝ)⌋₊ + 1,
      {e | ε * (v : ℝ) < |twigArrival e k - (k : ℝ)|} by ext e; simp [badVertices]]
  have hA (k : ℕ) : Measurable (fun e : ℕ → ℝ => twigArrival e k) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hA k).sub measurable_const))

private theorem tendsto_badVertices {v : ℕ → ℝ≥0} (hv : Tendsto v atTop atTop)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => twigGapLaw (badVertices (v n) T ε)) atTop (𝓝 0) := by
  let S (N : ℕ) := ⋃ n : ℕ, ⋃ _ : N ≤ n, badVertices (v n) T ε
  have hS (N : ℕ) : MeasurableSet (S N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_badVertices _ _ _
  have hmono : Antitone S := by
    intro n m h e he
    simp only [S, mem_iUnion] at he ⊢
    obtain ⟨k, hk, he⟩ := he
    exact ⟨k, h.trans hk, he⟩
  have hzero : twigGapLaw (⋂ N, S N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [twigArrival_strongLaw] with e he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_scaledArrival_le he.2 hv T hε)
    intro hm
    obtain ⟨n, hn, k, hk, hb⟩ := by
      simpa only [S, mem_iUnion, badVertices, mem_ofPred_eq] using mem_iInter.mp hm N
    exact (not_lt_of_ge (hN n hn k hk)) hb
  have hl := tendsto_measure_iInter_atTop (μ := twigGapLaw)
    (fun N => (hS N).nullMeasurableSet) hmono
    ⟨0, measure_ne_top _ _⟩
  rw [hzero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
  intro n
  exact measure_mono fun e he => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, he⟩⟩

private theorem close_of_goodVertices {v T : ℝ≥0} {ε : ℝ} {e : ℕ → ℝ} (hv : 0 < v)
    (he : ∀ k, 0 < e k) (hdiv : Tendsto (twigArrival e) atTop atTop)
    (hgood : e ∉ badVertices v T ε) :
    ∀ t ≤ T, dist (scaledTwigClock e he hdiv hv t) t ≤ ε := by
  intro t ht
  have hv' : 0 < (v : ℝ) := hv
  have hfloor := Nat.floor_mono
    (show ((v * t : ℝ≥0) : ℝ) ≤ ((v * T : ℝ≥0) : ℝ) from mul_le_mul_right ht v)
  have heq : linearArrival e (v * t) / (v : ℝ) - t =
      (linearArrival e (v * t) - ((v * t : ℝ≥0) : ℝ)) / (v : ℝ) := by
    rw [NNReal.coe_mul]
    field_simp
  have hN (k : ℕ) (hk : k ≤ ⌊((v * T : ℝ≥0) : ℝ)⌋₊ + 1) :
      |twigArrival e k - (k : ℝ)| ≤ ε * (v : ℝ) :=
    not_lt.mp fun h => hgood ⟨k, hk, h⟩
  have hb := linearArrival_error_of_neighbors e (v * t) (ε * v)
    (hN _ (by omega)) (hN _ (by omega))
  rw [NNReal.dist_eq, scaledTwigClock_coe, heq, abs_div, abs_of_pos hv']
  exact (div_le_iff₀ hv').mpr hb

/-- A fixed sequence of holding gaps with asymptotic mean one gives the same local
pathwise limit as deterministic sampling. -/
theorem holdingPath_j1_of_floorPath {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n)
    (hvtop : Tendsto v atTop atTop) {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (havg : Tendsto (fun n : ℕ => twigArrival e n / n) atTop (𝓝 1))
    {w : ℕ → ℕ → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto (fun n => natFloorPath (v n) (w n)) g) :
    J1Tendsto (fun n => holdingPath (v n) e (w n)) g := by
  let hdiv := arrival_div_tendsto_atTop havg
  rw [j1Tendsto_iff_j1Near] at h ⊢
  intro T ε hε
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  let U := T + Real.toNNReal η
  filter_upwards [h T η hη, eventually_scaledArrival_le havg hvtop U hη] with n hn hgood
  have hverts : e ∉ badVertices (v n) U η := by
    rintro ⟨k, hk, hbad⟩
    exact hbad.not_ge (hgood k hk)
  have hc : J1Near U η (holdingPath (v n) e (w n))
      (natFloorPath (v n) (w n)) :=
    J1Near.of_local (scaledTwigClock e he hdiv (hv n))
      (close_of_goodVertices (hv n) he hdiv hverts) fun t _ => by
        rw [holdingPath_comp_scaledTwigClock he hdiv (hv n), dist_self]
        exact hη.le
  exact (J1Near.trans (show η ≤ (Real.toNNReal η : ℝ) by simp [hη.le])
    hc hn).mono le_rfl (by dsimp [η]; linarith)

/-- With independent mean-one exponential gaps, replacing deterministic sampling times
by holding times preserves convergence in law. The scalar marks are carried along. -/
theorem tendstoInLawJoint_holdingPath {Ω Ω' M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MetricSpace M] [CompleteSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n) (hvtop : Tendsto v atTop atTop)
    {w : ℕ → Ω → ℕ → ℝ} (hw : ∀ n, Measurable (w n))
    {S : ℕ → Ω → M} {Z : Ω' → ℝ≥0 → ℝ} {R : Ω' → M}
    (h : TendstoInLawJoint atTop μ (fun n ω => natFloorPath (v n) (w n ω)) S ν Z R) :
    TendstoInLawJoint atTop (fun n => (μ n).prod twigGapLaw)
      (fun n z => holdingPath (v n) z.2 (w n z.1)) (fun n z => S n z.1) ν Z R := by
  let P (n : ℕ) := (μ n).prod twigGapLaw
  let Y (n : ℕ) (z : Ω × (ℕ → ℝ)) := natFloorPath (v n) (w n z.1)
  let Y' (n : ℕ) (z : Ω × (ℕ → ℝ)) := holdingPath (v n) z.2 (w n z.1)
  have hfst (n : ℕ) : MeasurePreserving Prod.fst (P n) (μ n) :=
    measurePreserving_fst
  have hsnd (n : ℕ) : MeasurePreserving Prod.snd (P n) twigGapLaw :=
    measurePreserving_snd
  have hgood (n : ℕ) : ∀ᵐ z ∂P n, (∀ i, 0 < z.2 i) ∧
      Tendsto (twigArrival z.2) atTop atTop := (hsnd n).quasiMeasurePreserving.ae twigGapLaw_ae_good
  have hAE (n : ℕ) : AEPath (P n) (Y' n) := by
    constructor
    · intro t
      let i (e : ℕ → ℝ) := holdingIndex e (v n * t)
      have hi : Measurable i := measurable_holdingIndex.comp
        (measurable_id.prodMk measurable_const)
      have hme : Measurable (fun z : Ω × (ℕ → ℝ) => w n z.1 (i z.2)) := by
        have hEval : Measurable (fun z : Ω × ℕ => w n z.1 z.2) :=
          measurable_from_prod_countable_left fun k => (measurable_pi_apply k).comp (hw n)
        exact hEval.comp (measurable_fst.prodMk (hi.comp measurable_snd))
      exact hme.aemeasurable
    · filter_upwards [hgood n] with z hz
      let c := scaledTwigClock z.2 hz.1 hz.2 (hv n)
      have he : Y' n z = fun t => Y n z (c.symm t) := by
        funext t
        have hh := holdingPath_comp_scaledTwigClock hz.1 hz.2 (hv n) (w n z.1) (c.symm t)
        change Y' n z (c (c.symm t)) = _ at hh
        simpa only [OrderIso.apply_symm_apply] using hh
      rw [he]
      exact isCadlag_comp_monotone (isCadlag_natFloorPath _ (NNReal.coe_nonneg _) _)
        c.symm.continuous c.symm.monotone
  have hbase : TendstoInLawJoint atTop P Y (fun n z => S n z.1) ν Z R := by
    refine ⟨fun n => ⟨fun t => ((h.aePath n).1 t).comp_quasiMeasurePreserving
      (hfst n).quasiMeasurePreserving,
      (h.aemeasurable_mark n).comp_quasiMeasurePreserving (hfst n).quasiMeasurePreserving⟩,
      h.2.1, fun n => ae_of_all _ fun z => isCadlag_natFloorPath _ (NNReal.coe_nonneg _) _,
      h.2.2.2.1, ?_⟩
    intro Φ hm hb hc
    apply (h.2.2.2.2 Φ hm hb hc).congr
    intro n
    let f (ω : Ω) := Φ (natFloorPath (v n) (w n ω), S n ω)
    have hf : AEStronglyMeasurable f (μ n) :=
      (hm.comp_aemeasurable ((h.aePath n).aemeasurable.prodMk
        (h.aemeasurable_mark n))).aestronglyMeasurable
    change (∫ ω, f ω ∂μ n) = ∫ z, f z.1 ∂P n
    rw [← (hfst n).map_eq, integral_map measurable_fst.aemeasurable]
    rw [(hfst n).map_eq]
    exact hf
  refine hbase.slutsky_j1Near hAE hbase.aemeasurable_mark (fun T ε hε => ?_) (fun η hη => ?_)
  · let T' := T + Real.toNNReal ε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_badVertices hvtop T' hε) (fun _ => bot_le) (fun n => ?_)
    rw [← (hsnd n).measure_preimage (measurableSet_badVertices _ _ _).nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [hgood n] with z hz hbad
    by_contra hg
    apply hbad
    apply J1Near.symm (show ε ≤ (Real.toNNReal ε : ℝ) by simp [hε.le])
    apply J1Near.of_local (scaledTwigClock z.2 hz.1 hz.2 (hv n))
    · exact close_of_goodVertices (hv n) hz.1 hz.2 hg
    · intro t _
      change dist (holdingPath (v n) z.2 (w n z.1)
        (scaledTwigClock z.2 hz.1 hz.2 (hv n) t)) (Y n z t) ≤ ε
      rw [holdingPath_comp_scaledTwigClock hz.1 hz.2 (hv n), show Y n z t =
        natFloorPath (v n) (w n z.1) t from rfl, dist_self]
      exact hε.le
  · simp [not_lt_of_ge hη.le]

end Lemma17Node
end PlanarMapsGrowthFragmentations
