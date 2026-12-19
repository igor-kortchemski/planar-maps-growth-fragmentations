/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.JumpsCompensation
public import PlanarMapsGrowthFragmentations.Limit.JumpsIndependence
public import BGW.Skorokhod.JumpEnumeration

/-!
# Distinct daughter masses
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

/-- The mass born at a downward jump of the exponential of a driving path. -/
noncomputable def daughterMass (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  Real.exp (Function.leftLim f s) * (1 - Real.exp (signedJump f s))

private theorem measurable_daughterMass :
    Measurable (fun p : DLoc × ℝ≥0 => daughterMass p.1.1 p.2) := by
  have hl := BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  exact hl.exp.mul (measurable_const.sub (DLoc.measurable_eval₂.sub hl).exp)

private theorem measurable_signedJump_eval :
    Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
  DLoc.measurable_eval₂.sub
    (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2)

private theorem isXi_of_cadlag_version (hξ : IsXi ξ μ) {Z : Ω → DLoc} (hZ : Measurable Z)
    (hv : (fun ω => (Z ω).1) =ᵐ[μ] ξ) : IsXi (fun ω => (Z ω).1) μ := by
  refine ⟨fun s => (DLoc.measurable_eval s).comp hZ, Eventually.of_forall fun ω => (Z ω).2,
    ?_, ?_, ?_⟩
  · filter_upwards [hξ.zero, hv] with ω hw he
    exact (congrFun he _).trans hw
  · intro n u hu
    exact (hξ.indep n u hu).congr fun i => hv.mono fun ω hw => by simp [← hw]
  · intro s t hst q hq
    refine (mgf_congr (hv.mono fun ω hw => ?_)).trans (hξ.laplace s t hst q hq)
    rw [show (Z ω).1 = ξ ω from hw]

private def pastPath (r : ℝ≥0) (f : DLoc) : DLoc := extendToDLoc r (DLoc.restrict r f)

private theorem pastPath_eval (r : ℝ≥0) (f : DLoc) (s : ℝ≥0) :
    (pastPath r f).1 s = f.1 (min s r) := rfl

private theorem pastPath_leftLim (r : ℝ≥0) (f : DLoc) {s : ℝ≥0}
    (hs : 0 < s) (hsr : s ≤ r) :
    Function.leftLim (pastPath r f).1 s = Function.leftLim f.1 s := by
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply leftLim_eq_of_tendsto
  refine (f.2.tendsto_nhdsLT_leftLim s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((pastPath_eval r f t).trans (congrArg f.1 (min_eq_left (ht.le.trans hsr)))).symm

private theorem indepFun_pastPath_shift {Z : Ω → DLoc}
    (hξ : IsXi (fun ω => (Z ω).1) μ) (r : ℝ≥0) :
    IndepFun (fun ω => pastPath r (Z ω)) (fun ω => DLoc.shift r (Z ω)) μ := by
  let A (ω : Ω) (s : Iic r) := (Z ω).1 s
  let B (ω : Ω) (s : ℝ≥0) := (Z ω).1 (r + s) - (Z ω).1 r
  apply indep_of_indep_of_le (indepFun_process_shift hξ r)
  · apply Measurable.comap_le
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (fun ω => pastPath r (Z ω))
      (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
        MeasurableSpace.comap A inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let st : Iic r := ⟨min t r, min_le_right _ _⟩
    change MeasurableSpace.comap ((fun x : Iic r → ℝ => x st) ∘ A) inferInstance ≤
      MeasurableSpace.comap A inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply st).comap_le
  · apply Measurable.comap_le
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (fun ω => DLoc.shift r (Z ω))
      (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
        MeasurableSpace.comap B inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun x : ℝ≥0 → ℝ => x t) ∘ B) inferInstance ≤
      MeasurableSpace.comap B inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

private theorem ae_no_ties_across {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s t : jumpTimes (Z ω).1, s.1 ≤ r → r < t.1 →
      daughterMass (Z ω).1 s.1 ≠ daughterMass (Z ω).1 t.1 := by
  let := isProbabilityMeasure hξ
  let P (ω : Ω) := pastPath r (Z ω)
  let Q (ω : Ω) := DLoc.shift r (Z ω)
  have hP : Measurable P := (measurable_extendToDLoc r).comp
    ((DLoc.measurable_restrict r).comp hZ)
  have hQ : Measurable Q := (DLoc.measurable_shift_fixed r).comp hZ
  let J (i : ℕ) (f : DLoc) := (localJumpTimeCover i f).untopD 0
  have hJ (i : ℕ) : Measurable (J i) := (localJumpTimeCover_spec.1 i).untopD 0
  let c (i : ℕ) (f : DLoc) := daughterMass f.1 (J i f) / Real.exp (f.1 r)
  have hc (i : ℕ) : Measurable (c i) :=
    (measurable_daughterMass.comp (measurable_id.prodMk (hJ i))).div
      (DLoc.measurable_eval r).exp
  have hpair (i j : ℕ) : ∀ᵐ ω ∂μ, signedJump (Q ω).1 (J j (Q ω)) ≠ 0 →
      daughterMass (Q ω).1 (J j (Q ω)) ≠ c i (P ω) := by
    let B (p : DLoc × DLoc) : Prop := signedJump p.2.1 (J j p.2) ≠ 0 →
      daughterMass p.2.1 (J j p.2) ≠ c i p.1
    have hm : MeasurableSet {p | B p} := by
      have htest : Measurable (fun p : DLoc × DLoc => (p.2, J j p.2)) :=
        measurable_snd.prodMk ((hJ j).comp measurable_snd)
      have hh := measurableSet_eq_fun
        (measurable_signedJump_eval.comp htest) (measurable_const (a := (0 : ℝ)))
      have hh' := measurableSet_eq_fun
        (measurable_daughterMass.comp htest) ((hc i).comp measurable_fst)
      convert hh.union hh'.compl using 1
      ext p
      simp only [B, mem_ofPred_eq, mem_union, mem_compl_iff, Function.comp_apply]
      tauto
    change ∀ᵐ ω ∂μ, B (P ω, Q ω)
    rw [← ae_map_iff (hP.prodMk hQ).aemeasurable hm,
      (indepFun_pastPath_shift hξ r).map_prod_eq_prod_map_map hP.aemeasurable hQ.aemeasurable,
      Measure.ae_prod_iff_ae_ae hm]
    apply ae_of_all
    intro f
    have hB : MeasurableSet {g | B (f, g)} := (measurable_const.prodMk measurable_id) hm
    rw [ae_map_iff hQ.aemeasurable hB]
    exact (ae_daughterMass_ne_const (isXi_shift hξ r) (c i f)).mono fun ω hw hs =>
      hw ⟨J j (Q ω), ⟨pos_iff_ne_zero.mpr fun h => hs (h.symm ▸ signedJump_zero _), hs⟩⟩
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with ω hw s t hs ht
  let u := t.1 - r
  have hu : 0 < u := tsub_pos_of_lt ht
  have hru : r + u = t.1 := add_tsub_cancel_of_le ht.le
  have hse : (P ω).1 s.1 = (Z ω).1 s.1 := by
    change (pastPath r (Z ω)).1 s.1 = _
    rw [pastPath_eval, min_eq_left hs]
  have hsl := pastPath_leftLim r (Z ω) s.2.1 hs
  have hsj : signedJump (P ω).1 s.1 = signedJump (Z ω).1 s.1 := by
    unfold signedJump
    rw [hse, hsl]
  have htl : Function.leftLim (Z ω).1 t.1 = (Z ω).1 r + Function.leftLim (Q ω).1 u := by
    rw [← hru]
    exact BGW.StableTrees.leftLim_add_time_of_eq (Z ω).2 (Q ω).2 hu
      (fun v => by change (Z ω).1 (r + v) = (Z ω).1 r + ((Z ω).1 (r + v) - (Z ω).1 r); ring)
  have htj : signedJump (Q ω).1 u = signedJump (Z ω).1 t.1 := by
    unfold signedJump
    rw [htl]
    change (Z ω).1 (r + u) - (Z ω).1 r - _ = _
    rw [hru]
    ring
  have hps : signedJump (P ω).1 s.1 ≠ 0 := hsj.symm ▸ s.2.2
  have hqu : signedJump (Q ω).1 u ≠ 0 := htj.symm ▸ t.2.2
  obtain ⟨i, hi⟩ := localJumpTimeCover_spec.2 (P ω) s.1 s.2.1 (sub_ne_zero.mp hps)
  obtain ⟨j, hj⟩ := localJumpTimeCover_spec.2 (Q ω) u hu (sub_ne_zero.mp hqu)
  have hi' : J i (P ω) = s.1 := by simp only [J, hi, WithTop.untopD_coe]
  have hj' : J j (Q ω) = u := by simp only [J, hj, WithTop.untopD_coe]
  have hne := hw i j
  rw [hj'] at hne
  specialize hne hqu
  intro he
  apply hne
  change _ = daughterMass (P ω).1 (J i (P ω)) / Real.exp ((pastPath r (Z ω)).1 r)
  rw [hi', pastPath_eval, min_self]
  have hleft : daughterMass (pastPath r (Z ω)).1 s.1 = daughterMass (Z ω).1 s.1 := by
    unfold daughterMass
    rw [hsl, hsj]
  rw [hleft, he]
  unfold daughterMass
  rw [htl, Real.exp_add, htj]
  field_simp [Real.exp_ne_zero]

/-- Almost surely the daughter masses are pairwise distinct across nonzero jumps. -/
theorem ae_daughterMass_injective (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, Function.Injective (fun s : jumpTimes (ξ ω) => daughterMass (ξ ω) s.1) := by
  obtain ⟨Z, hZ, hv⟩ := exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  have hZξ := isXi_of_cadlag_version hξ hZ hv
  let Q (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
  have hinj : ∀ᵐ ω ∂μ, Function.Injective
      (fun s : jumpTimes (Z ω).1 => daughterMass (Z ω).1 s.1) := by
    filter_upwards [ae_all_iff.mpr (fun q => ae_no_ties_across hZ hZξ (Q q))] with ω hw
    have hne (s t : jumpTimes (Z ω).1) (hst : s.1 < t.1) :
        daughterMass (Z ω).1 s.1 ≠ daughterMass (Z ω).1 t.1 := by
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s.1 : ℝ) < t.1 from hst)
      have hQ : (Q q : ℝ) = q := Real.coe_toNNReal _ (s.1.2.trans hsq.le)
      apply hw q s t
      · change (s.1 : ℝ) ≤ Q q
        simpa only [hQ] using hsq.le
      · change (Q q : ℝ) < t.1
        simpa only [hQ] using hqt
    intro s t h
    apply Subtype.ext
    rcases lt_trichotomy s.1 t.1 with hlt | he | hgt
    · exact (hne s t hlt h).elim
    · exact he
    · exact (hne t s hgt h.symm).elim
  filter_upwards [hv, hinj] with ω hw hi
  change (Z ω).1 = ξ ω at hw
  rw [← hw]
  exact hi

end PlanarMapsGrowthFragmentations.Xi
