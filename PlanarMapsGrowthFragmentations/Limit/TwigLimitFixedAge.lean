/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPredictable
public import PlanarMapsGrowthFragmentations.Limit.CellMoments

/-!
# Absence of fixed-age jumps after the Lamperti time change
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LampertiPath CellMoments

private noncomputable def smallAge (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹

private theorem smallAge_tendsto : Tendsto smallAge atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

private theorem smallAge_antitone : Antitone smallAge := by
  intro i j hij
  change ((j : ℝ≥0) + 1)⁻¹ ≤ ((i : ℝ≥0) + 1)⁻¹
  exact inv_anti₀ (by positivity) (add_le_add_left (by exact_mod_cast hij) 1)

private theorem tendsto_measure_earlyJump {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → DLoc} (hZ : Measurable Z) {e : ℚ} (he : 0 < e) :
    Tendsto (fun n => μ ((fun ω => (Z ω).1) ⁻¹' earlyJump e (smallAge n))) atTop (𝓝 0) := by
  let S (n : ℕ) := (fun ω => (Z ω).1) ⁻¹' earlyJump e (smallAge n)
  have hm := measurable_pi_iff.mpr fun t => (DLoc.measurable_eval t).comp hZ
  have hS (n : ℕ) : MeasurableSet (S n) := hm (measurableSet_earlyJump _ _)
  have hmono : Antitone S := by
    intro i j hij ω hw
    obtain ⟨s, hs, hsj, hj⟩ := (mem_earlyJump_iff (Z ω).2 he _).mp hw
    exact (mem_earlyJump_iff (Z ω).2 he _).mpr ⟨s, hs, hsj.trans_le (smallAge_antitone hij), hj⟩
  have hz : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hw
    let r := firstJumpAbove 0 (e : ℝ) (Z ω).1
    have hr (n : ℕ) : r < (smallAge n : ℝ≥0∞) := by
      have hh := (mem_earlyJump_iff (Z ω).2 he _).mp (mem_iInter.mp hw n)
      obtain ⟨s, hs, hsn, hj⟩ := hh
      have hle : r ≤ (s : ℝ≥0∞) := iInf_le_of_le s (iInf_le_of_le ⟨hs, hj⟩ le_rfl)
      exact hle.trans_lt (by exact_mod_cast hsn)
    have hlim : Tendsto (fun n => (smallAge n : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.continuous_coe.continuousAt.tendsto.comp smallAge_tendsto
    have hr0 : r = 0 := nonpos_iff_eq_zero.mp
      (ge_of_tendsto hlim (Eventually.of_forall fun n => (hr n).le))
    have hj := firstJumpAbove_attained (Z ω).2 0 (by exact_mod_cast he)
      (show r = ((0 : ℝ≥0) : ℝ≥0∞) by exact hr0)
    exact (lt_irrefl _) hj.1
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hS n).nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  rwa [hz, measure_empty] at ht

private def clockCrossing (γ : ℝ) (L : ℝ≥0∞) (S : Finset ℝ≥0) (r : ℝ≥0) : Set DLoc :=
  {f | L < clock γ f.1 r ∧ ∀ s ∈ S, s < r → clock γ f.1 s ≤ L}

private theorem measurableSet_clockCrossing (γ : ℝ) (L : ℝ≥0∞) (S : Finset ℝ≥0) (r : ℝ≥0) :
    MeasurableSet (clockCrossing γ L S r) := by
  rw [show clockCrossing γ L S r = {f | L < clock γ f.1 r} ∩
      ⋂ s : S, ⋂ _ : (s : ℝ≥0) < r, {f | clock γ f.1 s ≤ L} by
    ext f
    simp [clockCrossing]]
  have hm (s : ℝ≥0) : Measurable (fun f : DLoc => clock γ f.1 s) :=
    (measurable_dloc_clock γ).comp (measurable_id.prodMk measurable_const)
  exact (measurableSet_lt measurable_const (hm r)).inter
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm s) measurable_const)

private theorem crossing_history {γ : ℝ} {L : ℝ≥0∞} {S : Finset ℝ≥0} {r : ℝ≥0} {f : DLoc} :
    driverHistory r f ∈ clockCrossing γ L S r ↔ f ∈ clockCrossing γ L S r := by
  change (_ < _ ∧ _) ↔ (_ < _ ∧ _)
  rw [clock_driverHistory le_rfl]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h s hs hsr
  · simpa only [clock_driverHistory hsr.le] using h s hs hsr
  · simpa only [clock_driverHistory hsr.le] using h s hs hsr

private def gridJump {Ω : Type*} (Z : Ω → DLoc) (γ : ℝ) (e : ℚ)
    (δ : ℝ≥0) (L : ℝ≥0∞) (S : Finset ℝ≥0) : Set Ω :=
  ⋃ r : S, (Z ⁻¹' clockCrossing γ L S r) ∩
    ((fun ω t => (Z ω).1 (r + t) - (Z ω).1 r) ⁻¹' earlyJump e δ)

private theorem measure_gridJump_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (γ : ℝ) (e : ℚ) (δ : ℝ≥0)
    (L : ℝ≥0∞) (S : Finset ℝ≥0) :
    μ (gridJump Z γ e δ L S) ≤ μ ((fun ω => (Z ω).1) ⁻¹' earlyJump e δ) := by
  let E (r : S) := Z ⁻¹' clockCrossing γ L S r
  let B (r : S) := (fun ω t => (Z ω).1 (r + t) - (Z ω).1 r) ⁻¹' earlyJump e δ
  have hE (r : S) : MeasurableSet (E r) := hZ (measurableSet_clockCrossing _ _ _ _)
  have hd : Pairwise (fun i j : S => Disjoint (E i) (E j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hi hj => ?_
    have hne : (i : ℝ≥0) ≠ j := fun h => hij (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hi.1.not_ge (hj.2 i i.2 hlt)
    · exact hj.1.not_ge (hi.2 j j.2 hlt)
  have hf (r : S) : μ (E r ∩ B r) = μ (E r) * μ ((fun ω => (Z ω).1) ⁻¹' earlyJump e δ) := by
    have hh := (indepFun_driverHistory_shift hξ r).measure_inter_preimage_eq_mul
      (clockCrossing γ L S r) (earlyJump e δ)
      (measurableSet_clockCrossing _ _ _ _) (measurableSet_earlyJump _ _)
    have he : (fun ω => driverHistory r (Z ω)) ⁻¹' clockCrossing γ L S r = E r :=
      Set.ext fun _ => crossing_history
    rw [he, measure_earlyJump_shift hξ] at hh
    exact hh
  change μ (⋃ r, E r ∩ B r) ≤ _
  calc
    _ ≤ ∑' r, μ (E r ∩ B r) := measure_iUnion_le _
    _ = μ (⋃ r, E r) * μ ((fun ω => (Z ω).1) ⁻¹' earlyJump e δ) := by
      simp_rw [hf, ENNReal.tsum_mul_right, ← measure_iUnion hd hE]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_left (prob_le_one : μ (⋃ r, E r) ≤ 1) _

private theorem measure_eventually_mem_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℕ → Set Ω} {c : ℝ≥0∞}
    (hc : ∀ n, μ (B n) ≤ c) :
    μ {ω | ∀ᶠ n in atTop, ω ∈ B n} ≤ c := by
  let U (N : ℕ) := ⋂ n : ℕ, ⋂ _ : N ≤ n, B n
  have hm : Monotone U := by
    intro N M hNM ω hw
    simp only [U, mem_iInter] at hw ⊢
    exact fun n hn => hw n (hNM.trans hn)
  have he : {ω | ∀ᶠ n in atTop, ω ∈ B n} = ⋃ N, U N := by
    ext ω
    simp [eventually_atTop, U]
  rw [he, hm.measure_iUnion]
  exact iSup_le fun N => (measure_mono (iInter_subset_of_subset N
    (iInter_subset _ le_rfl) : U N ⊆ B N)).trans (hc N)

private noncomputable def grid (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range n).image fun i => (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ).toNNReal

private theorem eventually_mem_grid (r : ℚ) : ∀ᶠ n in atTop, (r : ℝ).toNNReal ∈ grid n := by
  filter_upwards [eventually_gt_atTop (Encodable.encode r)] with n hn
  exact Finset.mem_image.mpr ⟨Encodable.encode r, Finset.mem_range.mpr hn, by simp⟩

private theorem exists_rat_grid_between {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < b := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  have hq0 : 0 ≤ (q : ℝ) := a.2.trans hq.le
  exact ⟨q, by exact_mod_cast (show (a : ℝ) < (q : ℝ).toNNReal by simpa [hq0] using hq),
    by exact_mod_cast (show ((q : ℝ).toNNReal : ℝ) < (b : ℝ) by simpa [hq0] using hq')⟩

private theorem eventually_gridJump_of_hit {Ω : Type*} (Z : Ω → DLoc) (ω : Ω)
    (γ : ℝ) {e : ℚ} (he : 0 < e) {δ : ℝ≥0} (hδ : 0 < δ) {x s : ℝ≥0}
    (hs : 0 < s) (hclock : clock γ (Z ω).1 s = x)
    (hj : (e : ℝ) < BGW.Skorokhod.jumpSize (Z ω).1 s) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ω ∈ gridJump Z γ e δ ((x - smallAge k : ℝ≥0) : ℝ≥0∞) (grid n) := by
  let a := s - δ
  have has : a < s := tsub_lt_self hs hδ
  have ha := (strictMono_clock (γ := γ) (Z ω).2) has
  rw [hclock] at ha
  have hL : Tendsto (fun k => ((x - smallAge k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (x : ℝ≥0∞)) := by
    have ht : Tendsto (fun k => x - smallAge k) atTop (𝓝 x) := by
      simpa only [tsub_zero] using (tendsto_const_nhds (x := x)).sub smallAge_tendsto
    exact ENNReal.continuous_coe.continuousAt.tendsto.comp ht
  have hx : 0 < x := by exact_mod_cast (zero_le.trans_lt ha)
  filter_upwards [hL.eventually_const_lt ha] with k hk
  let L : ℝ≥0∞ := ((x - smallAge k : ℝ≥0) : ℝ≥0∞)
  have hLs : L < clock γ (Z ω).1 s := by
    rw [hclock]
    change ((x - smallAge k : ℝ≥0) : ℝ≥0∞) < (x : ℝ≥0∞)
    exact_mod_cast tsub_lt_self hx (show 0 < smallAge k by unfold smallAge; positivity)
  have hn := (continuous_clock (γ := γ) (Z ω).2).continuousAt
    (Ioi_mem_nhds hLs)
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp hn
  let b := s - d.toNNReal
  have hbs : b < s := tsub_lt_self hs (Real.toNNReal_pos.mpr hd)
  obtain ⟨q, hq, hqs⟩ := exists_rat_grid_between (max_lt has hbs)
  let t := (q : ℝ).toNNReal
  have ht : L < clock γ (Z ω).1 t := by
    apply hb
    have hts : (t : ℝ) ≤ (s : ℝ) := hqs.le
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hts)]
    have hbq : s - d.toNNReal < t := (le_max_right _ _).trans_lt hq
    have hbound : s < t + d.toNNReal := by
      by_cases h : d.toNNReal ≤ s
      · exact (tsub_lt_iff_right h).mp hbq
      · exact (lt_of_not_ge h).trans_le (le_add_of_nonneg_left bot_le)
    have hr : (s : ℝ) < (t : ℝ) + d := by
      simpa only [NNReal.coe_add, Real.coe_toNNReal _ hd.le] using
        (show (s : ℝ) < ((t + d.toNNReal : ℝ≥0) : ℝ) from hbound)
    linarith
  filter_upwards [eventually_mem_grid q] with n hn
  classical
  let S := (grid n).filter fun r => L < clock γ (Z ω).1 r
  have hS : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨hn, ht⟩⟩
  let r := S.min' hS
  have hr := Finset.mem_filter.mp (S.min'_mem hS)
  have hrs : r < s := (S.min'_le t (Finset.mem_filter.mpr ⟨hn, ht⟩)).trans_lt hqs
  have har : a < r := by
    by_contra! h
    exact hk.not_ge (hr.2.le.trans ((strictMono_clock (γ := γ) (Z ω).2).monotone h))
  refine mem_iUnion.mpr ⟨⟨r, hr.1⟩, ⟨hr.2, ?_⟩, ?_⟩
  · intro b hb hbr
    exact not_lt.mp fun h => hbr.not_ge (S.min'_le b (Finset.mem_filter.mpr ⟨hb, h⟩))
  · have hshift : IsCadlag (fun t => (Z ω).1 (r + t) - (Z ω).1 r) := (DLoc.shift r (Z ω)).2
    have hsd : s - r < δ := by
      apply (tsub_lt_iff_right hrs.le).mpr
      by_cases h : δ ≤ s
      · have hb := (tsub_lt_iff_right h).mp har
        rwa [add_comm] at hb
      · exact (lt_of_not_ge h).trans_le (le_add_of_nonneg_right bot_le)
    exact (mem_earlyJump_iff hshift he δ).mpr
      ⟨s - r, tsub_pos_of_lt hrs, hsd, (jumpSize_shift r hrs).symm ▸ hj⟩

/-- Almost surely a driver has no jump at a fixed level of its continuous clock. -/
theorem ae_no_jump_at_clock_level {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (γ : ℝ) (x : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, clock γ (ξ ω) s = x → Xi.signedJump (ξ ω) s = 0 := by
  let _ := Xi.isProbabilityMeasure hξ
  obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  have hZX := isXi_cadlag_version hξ hZ hv
  have hzero (e : ℚ) (he : 0 < e) :
      μ {ω | ∃ s : ℝ≥0, 0 < s ∧ clock γ (Z ω).1 s = x ∧
        (e : ℝ) < BGW.Skorokhod.jumpSize (Z ω).1 s} = 0 := by
    have hb (l : ℕ) :
        μ {ω | ∃ s : ℝ≥0, 0 < s ∧ clock γ (Z ω).1 s = x ∧
          (e : ℝ) < BGW.Skorokhod.jumpSize (Z ω).1 s} ≤
          μ ((fun ω => (Z ω).1) ⁻¹' earlyJump e (smallAge l)) := by
      let B (k n : ℕ) := gridJump Z γ e (smallAge l)
        ((x - smallAge k : ℝ≥0) : ℝ≥0∞) (grid n)
      apply le_trans (measure_mono (t := {ω | ∀ᶠ k in atTop, ∀ᶠ n in atTop, ω ∈ B k n}) ?_)
      · exact measure_eventually_mem_le fun k =>
          measure_eventually_mem_le fun n => measure_gridJump_le hZ hZX _ _ _ _ _
      · rintro ω ⟨s, hs, hc, hj⟩
        exact eventually_gridJump_of_hit Z ω γ he (by unfold smallAge; positivity) hs hc hj
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto (tendsto_measure_earlyJump hZ he)
      (Eventually.of_forall hb))
  have hno : ∀ᵐ ω ∂μ, ∀ e : ℚ, 0 < e → ¬ ∃ s : ℝ≥0, 0 < s ∧ clock γ (Z ω).1 s = x ∧
      (e : ℝ) < BGW.Skorokhod.jumpSize (Z ω).1 s := by
    apply ae_all_iff.mpr
    intro e
    by_cases he : 0 < e
    · exact (measure_eq_zero_iff_ae_notMem.mp (hzero e he)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ he' => (he he').elim
  filter_upwards [hno, hv] with ω hw hv s hclock
  by_contra hn
  have hs : 0 < s := pos_iff_ne_zero.mpr fun h => hn (h ▸ Xi.signedJump_zero _)
  have hpos : 0 < BGW.Skorokhod.jumpSize (Z ω).1 s := by
    change 0 < |Xi.signedJump (Z ω).1 s|
    rw [show (Z ω).1 = ξ ω from hv]
    exact abs_pos.mpr hn
  obtain ⟨e, he, hj⟩ := exists_rat_btwn hpos
  exact hw e (by exact_mod_cast he) ⟨s, hs, hv.symm ▸ hclock, hj⟩

/-- The Lamperti career almost surely has no downward jump at a deterministic age. -/
theorem ae_lamperti_not_pos_drop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ¬ 0 < drop (lamperti γ (ξ ω)) t := by
  let _ := Xi.isProbabilityMeasure hξ
  filter_upwards [ae_no_jump_at_clock_level hξ γ t, hξ.cadlag, Xi.ae_tendsto_atBot hξ,
    ae_lifetime_lt_top hξ hγ] with ω hn hc hd hl hj
  obtain ⟨s, hs, hs'⟩ := (drop_lamperti_pos_iff_exists hc hd hl.ne t).mp hj
  have he : clock γ (ξ ω) s = t := by
    rw [hs, ENNReal.coe_toNNReal (clock_ne_top hc s)]
  have hz := hn s he
  unfold Xi.signedJump at hz
  unfold drop at hs'
  linarith

end Lemma17Node
end PlanarMapsGrowthFragmentations
