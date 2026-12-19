/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellMoments
public import PlanarMapsGrowthFragmentations.Limit.XiMarginal
public import PlanarMapsGrowthFragmentations.Paths.Entrance
public import PlanarMapsGrowthFragmentations.Paths.StoppedIntegral
public import BGW.StableTrees.WalkPassageLimit
public import SelfSimilarMarkovChains.Bridges.LevyLaw

/-!
# First lower entrance of the limiting cell

The first half of Lemma A5.1 uses atomlessness of the driver infimum on rational intervals and
transfers the resulting strict crossing through the Lamperti clock.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace K11CellEntrance

open BGW.Skorokhod SelfSimilarMarkovChains BGW.StableTrees

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : Ω → ℝ≥0 → ℝ}

private lemma ae_add_ne_of_indep {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (hsingle : ∀ x, μ.map X {x} = 0) (z : ℝ) :
    ∀ᵐ ω ∂μ, X ω + Y ω ≠ z := by
  let E : Set (ℝ × ℝ) := {p | p.1 + p.2 = z}
  let joint : Ω → ℝ × ℝ := fun ω => (X ω, Y ω)
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_fst.add measurable_snd)
    measurable_const
  have hsum : μ {ω | X ω + Y ω = z} = 0 := by
    calc
      μ {ω | X ω + Y ω = z} = μ (joint ⁻¹' E) := rfl
      _ = μ.map joint E := (Measure.map_apply (hX.prodMk hY) hE).symm
      _ = (μ.map X).prod (μ.map Y) E := by
        rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
      _ = ∫⁻ y, μ.map X ((fun x => (x, y)) ⁻¹' E) ∂μ.map Y := Measure.prod_apply_symm hE
      _ = ∫⁻ _, (0 : ℝ≥0∞) ∂μ.map Y := by
        have hsec (y : ℝ) : (fun x => (x, y)) ⁻¹' E = {z - y} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, E]
          constructor
          · intro h
            change x + y = z at h
            exact eq_sub_of_add_eq h
          · intro h
            change x = z - y at h
            change x + y = z
            linarith
        simp_rw [hsec, hsingle]
      _ = 0 := lintegral_zero
  apply ae_iff.mpr
  simpa only [not_not] using hsum

private lemma ae_futureInf_ne_aux {Z : Ω → ℝ} {F : Ω → DLoc}
    (hZ : Measurable Z) (hF : Measurable F)
    (hind : IndepFun Z F μ) (hsingle : ∀ x, μ.map Z {x} = 0) (t : ℝ≥0) (z : ℝ) :
    ∀ᵐ ω ∂μ, Z ω + runningInfLoc (F ω) t ≠ z := by
  let Y : Ω → ℝ := fun ω => runningInfLoc (F ω) t
  have hmInf : Measurable (fun f : DLoc => runningInfLoc f t) :=
    measurable_runningInfLoc_uncurry.comp (measurable_const.prodMk measurable_id)
  have hY : Measurable Y := hmInf.comp hF
  exact ae_add_ne_of_indep hZ hY (hind.comp measurable_id hmInf) hsingle z

private lemma bddBelow_image_interval {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (u v : ℝ≥0) :
    BddBelow (x '' Icc u v) :=
  (isBounded_image_of_isCadlag_of_isCompact hx isCompact_Icc).bddBelow

private lemma iInf_subtype_Icc_eq (x : ℝ≥0 → ℝ) (hx : IsCadlag x) {u v : ℝ≥0}
    (huv : u ≤ v) : (⨅ w : Set.Icc u v, x w) = sInf (x '' Icc u v) := by
  let _ : Nonempty (Set.Icc u v) := ⟨⟨u, le_rfl, huv⟩⟩
  have hb : BddBelow (Set.range fun w : Set.Icc u v => x w) := by
    obtain ⟨m, hm⟩ := bddBelow_image_interval hx u v
    exact ⟨m, by rintro _ ⟨w, rfl⟩; exact hm ⟨w, w.2, rfl⟩⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨x u, ⟨u, ⟨le_rfl, huv⟩, rfl⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ciInf_le hb ⟨w, hw⟩
  · apply le_ciInf
    intro w
    exact csInf_le (bddBelow_image_interval hx u v) ⟨w, w.2, rfl⟩

omit ξ [IsProbabilityMeasure μ] in
private lemma shifted_runningInf_eq {Z : ℝ≥0 → Ω → ℝ}
    (hZ : SelfSimilarMarkovChains.IsLevy 0 Xi.drift levyMeasure Z μ) (u v : ℝ≥0)
    (huv : u ≤ v) : ∀ ω,
      Z u ω + runningInfLoc (DLoc.shift u (levyPath hZ 0 ω)) (v - u) =
        sInf ((fun t => Z t ω) '' Icc u v) := by
  intro ω
  let A := ⨅ w : Set.Icc u v, Z w.1 ω
  let B := ⨅ r : Set.Iic (v - u), Z (u + r.1) ω - Z u ω
  have hA : BddBelow (Set.range fun w : Set.Icc u v => Z w.1 ω) := by
    obtain ⟨m, hm⟩ := bddBelow_image_interval (hZ.cadlag ω) u v
    refine ⟨m, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hm ⟨w, w.2, rfl⟩
  have hB : BddBelow (Set.range fun r : Set.Iic (v - u) => Z (u + r.1) ω - Z u ω) := by
    obtain ⟨m, hm⟩ := hA
    refine ⟨m - Z u ω, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hr : u + r.1 ∈ Icc u v := by
      refine ⟨by simp, ?_⟩
      calc
        u + r.1 ≤ u + (v - u) := add_le_add_right r.2 u
        _ = v := add_tsub_cancel_of_le huv
    exact sub_le_sub_right (hm ⟨⟨u + r.1, hr⟩, rfl⟩) _
  simp only [runningInfLoc, DLoc.shift, levyPath_apply, add_zero]
  change Z u ω + B = sInf ((fun t => Z t ω) '' Icc u v)
  rw [← iInf_subtype_Icc_eq (fun t => Z t ω) (hZ.cadlag ω) huv]
  change Z u ω + B = A
  apply le_antisymm
  · let _ : Nonempty (Set.Icc u v) := ⟨⟨u, le_rfl, huv⟩⟩
    apply le_ciInf
    intro w
    let r : Set.Iic (v - u) := ⟨w.1 - u, tsub_le_tsub_right w.2.2 u⟩
    have hw : Z w.1 ω = Z u ω + (Z (u + r.1) ω - Z u ω) := by
      have hur : u + (w.1 - u) = w.1 := add_tsub_cancel_of_le w.2.1
      rw [show u + r.1 = w.1 from hur]
      ring
    rw [hw]
    exact add_le_add_right (ciInf_le hB r) _
  · have hlow : A - Z u ω ≤ B := by
      apply le_ciInf
      intro r
      let w : Set.Icc u v := ⟨u + r.1, by simp, by
        calc
          u + r.1 ≤ u + (v - u) := add_le_add_right r.2 u
          _ = v := add_tsub_cancel_of_le huv⟩
      exact sub_le_sub_right (ciInf_le hA w) _
    dsimp only [A, B] at hlow ⊢
    linarith


/-- The driver infimum on every fixed bounded interval with a positive left endpoint has no atom. -/
theorem ae_sInf_Icc_ne (hξ : IsXi ξ μ) {u v : ℝ≥0} (hu : 0 < u) (huv : u ≤ v)
    (z : ℝ) : ∀ᵐ ω ∂μ, sInf ((fun t => ξ ω t) '' Icc u v) ≠ z := by
  obtain ⟨Z, hv, hZ⟩ := Xi.exists_isLevy_modification hξ
  let X : Ω → ℝ := fun ω => Z u ω
  let F : Ω → DLoc := fun ω => DLoc.shift u (levyPath hZ 0 ω)
  have hX : Measurable X := hZ.measurable u
  have hF : Measurable F := (DLoc.measurable_shift_fixed u).comp (measurable_levyPath hZ 0)
  have hle : MeasurableSpace.comap X inferInstance ≤ pathFiltration Z hZ.measurable u := by
    change MeasurableSpace.comap (Z u) inferInstance ≤
      ⨆ s ≤ u, MeasurableSpace.comap (Z s) inferInstance
    exact le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl)
  have hindPath : IndepFun X F μ := indep_of_indep_of_le_left (hZ.map_shift u).2 hle
  have hmapX : μ.map X = μ.map (fun ω => ξ ω u) := Measure.map_congr
    (hv.mono fun ω hω => hω u)
  have hsingle (x : ℝ) : μ.map X {x} = 0 := by
    rw [hmapX]
    exact (Xi.noAtoms_time hξ u hu).measure_singleton x
  have hne := ae_futureInf_ne_aux hX hF hindPath hsingle (v - u) z
  filter_upwards [hv, hne] with ω hω hne
  rw [shifted_runningInf_eq hZ u v huv ω] at hne
  simpa only [hω] using hne

private lemma exists_eq_sInf_zero {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hdrop : ∀ t, 0 ≤ drop x t) (T : ℝ≥0) :
    ∃ w ∈ Icc 0 T, x w = sInf (x '' Icc 0 T) := by
  obtain ⟨w, hw⟩ := BGW.Skorokhod.exists_min_leftLim (DLoc.restrict T ⟨x, hx⟩) T.2
  let z : ℝ≥0 := ⟨w.1, w.2.1⟩
  have hzmem : z ∈ Icc 0 T := ⟨w.2.1, w.2.2⟩
  have hnonneg : x z ≤ Function.leftLim x z := sub_nonneg.mp (hdrop z)
  have hleft := K11StoppedIntegral.leftLim_restrict hx T w
  have hwval : x z = ⨅ q, DLoc.restrict T ⟨x, hx⟩ q := by
    change DLoc.restrict T ⟨x, hx⟩ w = _
    calc
      DLoc.restrict T ⟨x, hx⟩ w =
          min (Function.leftLim (DLoc.restrict T ⟨x, hx⟩) w)
            (DLoc.restrict T ⟨x, hx⟩ w) := (min_eq_right (hleft ▸ hnonneg)).symm
      _ = _ := hw
  refine ⟨⟨w, w.2.1⟩, w.2, ?_⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨x z, ⟨z, hzmem, rfl⟩⟩
    · rintro b ⟨v, hv, rfl⟩
      let q : Set.Icc (0 : ℝ) (T : ℝ) := ⟨v, hv.1, hv.2⟩
      exact hwval.le.trans (ciInf_le (BGW.Skorokhod.isBounded_range _).bddBelow q)
  · apply csInf_le (bddBelow_image_interval hx _ _)
    exact ⟨z, hzmem, rfl⟩

private lemma ae_driver_entranceRegular (hξ : IsXi ξ μ) {z : ℝ} (hz : z < 0) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ≥0, entrance z (ξ ω) (fun t => t) = (s : ℝ≥0∞) ∧
      K11Entrance.EntranceRegular (ξ ω) z s := by
  let Q : Type := ℚ × ℚ
  let U : Q → ℝ≥0 := fun q => (q.1 : ℝ).toNNReal
  let V : Q → ℝ≥0 := fun q => (q.2 : ℝ).toNNReal
  have hpair (q : Q) : ∀ᵐ ω ∂μ, 0 < (q.1 : ℝ) → (q.1 : ℝ) ≤ q.2 →
      sInf ((fun t => ξ ω t) '' Icc (U q) (V q)) ≠ z := by
    by_cases hu : 0 < (q.1 : ℝ)
    · by_cases huv : (q.1 : ℝ) ≤ q.2
      · have h := ae_sInf_Icc_ne hξ (u := U q) (v := V q)
          (Real.toNNReal_pos.mpr hu) (Real.toNNReal_mono huv) z
        simpa only [hu, huv, forall_true_left] using h
      · filter_upwards [] with ω hpos hle
        exact (huv hle).elim
    · filter_upwards [] with ω hpos
      exact (hu hpos).elim
  have hrat : ∀ᵐ ω ∂μ, ∀ q : Q, 0 < (q.1 : ℝ) → (q.1 : ℝ) ≤ q.2 →
      sInf ((fun t => ξ ω t) '' Icc (U q) (V q)) ≠ z := ae_all_iff.mpr hpair
  filter_upwards [hξ.cadlag, hξ.zero, Xi.ae_tendsto_atBot hξ,
    Xi.ae_drop_nonneg_and_lt_one hξ, hrat] with ω hcad hzero hdecay hjumps hne
  obtain ⟨a, ha⟩ := ((tendsto_atBot.1 hdecay) z).exists
  have hfin : entrance z (ξ ω) (fun t => t) ≠ ∞ := by
    apply ne_top_of_le_ne_top (show (a : ℝ≥0∞) ≠ ∞ by simp)
    exact iInf_le_of_le a (iInf_le_of_le ha le_rfl)
  let s := (entrance z (ξ ω) (fun t => t)).toNNReal
  have hs : entrance z (ξ ω) (fun t => t) = (s : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hfin).symm
  refine ⟨s, hs, ?_⟩
  have hbefore (δ : ℝ≥0) (hδ : 0 < δ) (hδs : δ < s) :
      z < sInf ((fun t => ξ ω t) '' Icc 0 (s - δ)) := by
    obtain ⟨w, hw, hweq⟩ := exists_eq_sInf_zero hcad (fun t => (hjumps t).1) (s - δ)
    rw [← hweq]
    by_contra hn
    have hwz : ξ ω w ≤ z := le_of_not_gt hn
    have hle : s ≤ w := by
      rw [← ENNReal.coe_le_coe, ← hs]
      exact iInf_le_of_le w (iInf_le_of_le hwz le_rfl)
    exact (not_le_of_gt (hw.2.trans_lt
      (tsub_lt_self (bot_le.trans_lt hδs) hδ))) hle
  have hafter (δ : ℝ≥0) (hδ : 0 < δ) :
      sInf ((fun t => ξ ω t) '' Icc 0 (s + δ)) < z := by
    by_contra hn
    have hzinf : z ≤ sInf ((fun t => ξ ω t) '' Icc 0 (s + δ)) := le_of_not_gt hn
    have hslt : entrance z (ξ ω) (fun t => t) < ((s + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [hs]
      exact_mod_cast (lt_add_of_pos_right s hδ)
    unfold entrance at hslt
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp hslt
    obtain ⟨hqz, hqtime⟩ := iInf_lt_iff.mp hq
    have hlow : ∀ w ∈ Icc 0 (s + δ), z ≤ ξ ω w := by
      intro w hw
      exact hzinf.trans (csInf_le (bddBelow_image_interval hcad _ _) ⟨w, hw, rfl⟩)
    have hqtime' : q < s + δ := ENNReal.coe_lt_coe.mp hqtime
    have hqeq : ξ ω q = z := le_antisymm hqz (hlow q ⟨bot_le, hqtime'.le⟩)
    have hqpos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := le_antisymm (le_of_not_gt hq0) bot_le
      rw [hq0', hzero] at hqeq
      linarith
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hqR : (q : ℝ) < ((s + δ : ℝ≥0) : ℝ) := by exact_mod_cast hqtime'
    obtain ⟨u, hu0, huq⟩ := exists_rat_btwn hqreal
    obtain ⟨v, hqv, hvR⟩ := exists_rat_btwn hqR
    have hres := hne (u, v) hu0 (le_of_lt (huq.trans hqv))
    apply hres
    apply le_antisymm
    · apply csInf_le (bddBelow_image_interval hcad _ _)
      refine ⟨q, ⟨?_, ?_⟩, hqeq⟩
      · simpa only [U, Real.toNNReal_coe] using Real.toNNReal_mono huq.le
      · simpa only [V, Real.toNNReal_coe] using Real.toNNReal_mono hqv.le
    · apply le_csInf
      · exact ⟨ξ ω q, ⟨q, ⟨by
          simpa only [U, Real.toNNReal_coe] using Real.toNNReal_mono huq.le,
          by simpa only [V, Real.toNNReal_coe] using Real.toNNReal_mono hqv.le⟩, rfl⟩⟩
      · rintro b ⟨w, hw, rfl⟩
        apply hlow w
        exact ⟨bot_le, hw.2.trans (by
          simpa only [V, Real.toNNReal_coe] using Real.toNNReal_mono hvR.le)⟩
  exact ⟨hbefore, hafter⟩

/-- **Lemma A5.1, limit-process part.** The time-changed limiting cell has a finite entrance
time satisfying the strict compact-infimum conditions for deterministic entrance convergence. -/
theorem ae_cell_entranceRegular (hξ : IsXi ξ μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {c : ℝ≥0} (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ≥0,
      entrance ε (fun t => cellXTilde (ξ ω) (c * t)) (fun t => t) = (s : ℝ≥0∞) ∧
        K11Entrance.EntranceRegular (fun t => cellXTilde (ξ ω) (c * t)) ε s := by
  have hz : Real.log ε < 0 := Real.log_neg hε0 hε1
  filter_upwards [ae_driver_entranceRegular hξ hz, hξ.cadlag, hξ.zero,
    Xi.ae_tendsto_atBot hξ, CellMoments.ae_lifetime_lt_top hξ (by norm_num : (0 : ℝ) < 3 / 2),
    Xi.ae_drop_nonneg_and_lt_one hξ] with ω ⟨τ, hτ, hreg⟩ hcad hzero hdecay hlife hjumps
  let γ : ℝ := 3 / 2
  let Y : ℝ≥0 → ℝ := fun t => lamperti γ (ξ ω) (c * t)
  have heq : Y = LampertiPath.scaled γ (ξ ω) 1 c := by
    funext t
    simp [Y, LampertiPath.scaled]
  have hYcad : IsCadlag Y := by
    rw [heq]
    exact LampertiPath.isCadlag_scaled hcad hdecay zero_lt_one hc
  have hYdrop : ∀ t, 0 ≤ drop Y t := by
    rw [heq]
    exact LampertiPath.drop_scaled_nonneg hcad hdecay zero_lt_one hc (by
      intro u
      exact LampertiPath.drop_lamperti_nonneg hcad hdecay hlife.ne (fun v => (hjumps v).1) u)

  have hclockfin (u : ℝ≥0) : clock γ (ξ ω) u ≠ ∞ := LampertiPath.clock_ne_top hcad u
  let g : ℝ≥0 → ℝ≥0 := fun u => (clock γ (ξ ω) u).toNNReal / c
  let S : ℝ≥0 := g τ
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u
    apply Tendsto.div_const _ c
    exact (ENNReal.tendsto_toNNReal (hclockfin u)).comp
      (LampertiPath.continuous_clock hcad).continuousAt
  change ∃ s : ℝ≥0, entrance ε Y (fun t => t) = (s : ℝ≥0∞) ∧
    K11Entrance.EntranceRegular Y ε s
  have hbefore (δ : ℝ≥0) (hδ : 0 < δ) (hδS : δ < S) :
      ε < sInf (Y '' Icc 0 (S - δ)) := by
    obtain ⟨w, hw, hweq⟩ := exists_eq_sInf_zero hYcad hYdrop (S - δ)
    rw [← hweq]
    have hwS : w < S := hw.2.trans_lt (tsub_lt_self (bot_le.trans_lt hδS) hδ)
    have hraw : c * w < (clock γ (ξ ω) τ).toNNReal := by
      apply (mul_lt_mul_of_pos_left hwS hc).trans_eq
      dsimp [S, g]
      exact mul_div_cancel₀ _ hc.ne'
    have hrawlt : ((c * w : ℝ≥0) : ℝ≥0∞) < lifetime γ (ξ ω) := by
      apply lt_trans _ (LampertiPath.clock_lt_lifetime hcad τ)
      rw [← ENNReal.coe_toNNReal (hclockfin τ)]
      exact_mod_cast (hraw.trans_le (ENNReal.toNNReal_mono (hclockfin τ) le_rfl))
    have hτraw : LampertiPath.inverseClock γ (ξ ω) (c * w) < τ := by
      rw [← LampertiPath.inverseClock_clock hcad τ]
      apply LampertiPath.strictMonoOn_inverseClock hcad hrawlt ?_ (by exact_mod_cast hraw)
      show ((clock γ (ξ ω) τ).toNNReal : ℝ≥0∞) < lifetime γ (ξ ω)
      rw [ENNReal.coe_toNNReal (hclockfin τ)]
      exact LampertiPath.clock_lt_lifetime hcad τ
    let r := LampertiPath.inverseClock γ (ξ ω) (c * w)
    let δ' := (τ - r) / 2
    have hδ' : 0 < δ' := div_pos (tsub_pos_of_lt hτraw) (by norm_num)
    have hδ'τ : δ' < τ := by
      calc
        δ' ≤ τ / 2 := div_le_div_of_nonneg_right tsub_le_self (by norm_num)
        _ < τ := half_lt_self (bot_le.trans_lt hτraw)
    have hrmem : r ∈ Icc 0 (τ - δ') := by
      refine ⟨bot_le, (le_tsub_iff_left hδ'τ.le).mpr ?_⟩
      exact (calc
        δ' + r < (τ - r) + r := by
          simpa only [add_comm] using
            add_lt_add_left (half_lt_self (tsub_pos_of_lt hτraw)) r
        _ = τ := tsub_add_cancel_of_le hτraw.le).le
    have hx := hreg.before δ' hδ' hδ'τ
    have hlow := hx.trans_le (csInf_le (bddBelow_image_interval hcad _ _) ⟨r, hrmem, rfl⟩)
    change ε < lamperti γ (ξ ω) (c * w)
    rw [← Real.exp_log hε0, LampertiPath.lamperti_eq_exp hcad hrawlt]
    exact Real.exp_lt_exp.mpr hlow
  have hafter (δ : ℝ≥0) (hδ : 0 < δ) :
      sInf (Y '' Icc 0 (S + δ)) < ε := by
    have hgc' := Metric.continuousWithinAt_iff.mp (hgc.continuousWithinAt (x := τ) (s := Ici τ))
      (δ : ℝ) (by exact_mod_cast hδ)
    obtain ⟨η, hη, hclose⟩ := hgc'
    have hreg' := hreg.after (η.toNNReal / 2) (by positivity)
    have hn : ((fun t => ξ ω t) '' Icc 0 (τ + η.toNNReal / 2)).Nonempty :=
      ⟨ξ ω 0, ⟨0, by simp, rfl⟩⟩
    obtain ⟨x, hxmem, hxr⟩ := exists_lt_of_csInf_lt hn hreg'
    obtain ⟨r, hrmem, rfl⟩ := hxmem
    have hτr : τ ≤ r := by
      rw [← ENNReal.coe_le_coe, ← hτ]
      exact iInf_le_of_le r (iInf_le_of_le hxr.le le_rfl)
    have hdr : dist r τ < η := by
      rw [NNReal.dist_eq]
      have hr' : r ≤ τ + η.toNNReal / 2 := hrmem.2
      have hreal : (r : ℝ) - τ < η := by
        have hh : (r : ℝ) ≤ τ + η.toNNReal / 2 := by exact_mod_cast hr'
        rw [Real.coe_toNNReal _ hη.le] at hh
        have hηR : (0 : ℝ) < η := by exact_mod_cast hη
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hτr))]
      exact hreal
    have hgr : dist (g r) S < (δ : ℝ) := hclose (by exact hτr) hdr
    have hgr' : g r < S + δ := by
      rw [NNReal.dist_eq] at hgr
      have hh := (abs_lt.mp hgr).2
      have hreal : (g r : ℝ) < (S : ℝ) + δ := by linarith
      exact_mod_cast hreal
    have hcmul : c * g r = (clock γ (ξ ω) r).toNNReal := by
      dsimp [g]
      exact mul_div_cancel₀ _ hc.ne'
    have hlifetime : ((c * g r : ℝ≥0) : ℝ≥0∞) < lifetime γ (ξ ω) := by
      calc
        ((c * g r : ℝ≥0) : ℝ≥0∞) = ((clock γ (ξ ω) r).toNNReal : ℝ≥0∞) := by
          exact_mod_cast hcmul
        _ = clock γ (ξ ω) r := ENNReal.coe_toNNReal (hclockfin r)
        _ < lifetime γ (ξ ω) := LampertiPath.clock_lt_lifetime hcad r
    have hyr : Y (g r) < Real.exp (Real.log ε) := by
      change lamperti γ (ξ ω) (c * g r) < Real.exp (Real.log ε)
      rw [LampertiPath.lamperti_eq_exp hcad hlifetime, hcmul,
        LampertiPath.inverseClock_clock hcad]
      exact Real.exp_lt_exp.mpr hxr
    rw [Real.exp_log hε0] at hyr
    exact (csInf_le (bddBelow_image_interval hYcad _ _)
      ⟨g r, ⟨bot_le, hgr'.le⟩, rfl⟩).trans_lt hyr
  have hupper (δ : ℝ≥0) (hδ : 0 < δ) :
      entrance ε Y (fun t => t) ≤ ((S + δ : ℝ≥0) : ℝ≥0∞) := by
    have hn : (Y '' Icc 0 (S + δ)).Nonempty := ⟨Y 0, ⟨0, by simp, rfl⟩⟩
    obtain ⟨x, hxmem, hxr⟩ := exists_lt_of_csInf_lt hn (hafter δ hδ)
    obtain ⟨r, hr, rfl⟩ := hxmem
    apply (iInf_le_of_le r (iInf_le_of_le hxr.le le_rfl)).trans
    exact ENNReal.coe_le_coe.mpr hr.2
  have hlower : (S : ℝ≥0∞) ≤ entrance ε Y (fun t => t) := by
    unfold entrance
    refine le_iInf fun r => le_iInf fun hr => ?_
    by_contra hSr
    have hrS : r < S := ENNReal.coe_lt_coe.mp (lt_of_not_ge hSr)
    let δ := (S - r) / 2
    have hδ : 0 < δ := div_pos (tsub_pos_of_lt hrS) (by norm_num)
    have hδS : δ < S := by
      calc
        δ ≤ S / 2 := div_le_div_of_nonneg_right tsub_le_self (by norm_num)
        _ < S := half_lt_self (bot_le.trans_lt hrS)
    have hrmem : r ∈ Icc 0 (S - δ) := by
      refine ⟨bot_le, (le_tsub_iff_left hδS.le).mpr ?_⟩
      calc
        δ + r ≤ (S - r) + r := by
          have h := add_le_add_right (show δ ≤ S - r from by
            dsimp [δ]
            exact half_le_self bot_le) r
          simpa only [add_comm] using h
        _ = S := tsub_add_cancel_of_le hrS.le
    have hlow := (hbefore δ hδ hδS).trans_le
      (csInf_le (bddBelow_image_interval hYcad _ _) ⟨r, hrmem, rfl⟩)
    exact (not_lt_of_ge hr) hlow
  have hS : entrance ε Y (fun t => t) = (S : ℝ≥0∞) := by
    apply le_antisymm
    · apply le_of_forall_gt_imp_ge_of_dense
      intro b hb
      obtain ⟨q, hSq, hqb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
      have hSq' : S < q := by exact_mod_cast hSq
      have hδ : 0 < q - S := tsub_pos_of_lt hSq'
      have hcancel : S + (q - S) = q := add_tsub_cancel_of_le hSq'.le
      have hlt : ((S + (q - S) : ℝ≥0) : ℝ≥0∞) < b := by
        rw [hcancel]
        exact hqb
      exact (hupper (q - S) hδ).trans hlt.le
    · exact hlower
  exact ⟨S, hS, ⟨hbefore, hafter⟩⟩

omit [IsProbabilityMeasure μ] in
/-- For a threshold at least one, the entrance of the time-changed limiting cell is zero. -/
theorem entrance_cellXTilde_of_one_le (hξ : IsXi ξ μ) {ε : ℝ} (hε : 1 ≤ ε) (c : ℝ≥0) :
    ∀ᵐ ω ∂μ, entrance ε (fun t => cellXTilde (ξ ω) (c * t)) (fun t => t) = 0 := by
  filter_upwards [hξ.cadlag, hξ.zero] with ω hcad hz
  apply le_antisymm _ bot_le
  unfold entrance
  refine iInf_le_of_le 0 (iInf_le_of_le ?_ bot_le)
  simp only [mul_zero]
  change cellXTilde (ξ ω) 0 ≤ ε
  rw [cellXTilde, LampertiPath.lamperti_zero hcad hz]
  exact hε

end K11CellEntrance
end PlanarMapsGrowthFragmentations
