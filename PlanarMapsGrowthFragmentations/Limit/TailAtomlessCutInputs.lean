/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutCanonical
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutEventually
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutMeasurable
public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalGeneration

/-!
# Restart inputs for the atomlessness of the cubic tail
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellCanonical CellScale LampertiPath LampertiRestart Generations

private noncomputable def cutSequence (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private theorem cutSequence_pos (n : ℕ) : 0 < cutSequence n := by
  unfold cutSequence
  positivity

private theorem tendsto_rootCutTime {γ : ℝ} {c : ℝ≥0} {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    Tendsto (fun n => rootCutTime γ c y (cutSequence n)) atTop (𝓝 0) := by
  have hs : Tendsto cutSequence atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((continuous_clock (γ := γ) hy).continuousAt (x := 0)).tendsto.comp hs
  rw [clock_zero] at ht
  have hel := (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp ht
  simpa only [rootCutTime, elapsedTime, Function.comp_def, ENNReal.toNNReal_zero, zero_div]
    using hel.div_const c

private theorem indepFun_pullback {Ω Ω' A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Ω → Ω'} (hZ : MeasurePreserving Z μ ν) {f : Ω' → A} {g : Ω' → B}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g ν) :
    IndepFun (f ∘ Z) (g ∘ Z) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hZ.measurable).aemeasurable
    (hg.comp hZ.measurable).aemeasurable]
  change μ.map ((fun z => (f z, g z)) ∘ Z) = (μ.map (f ∘ Z)).prod (μ.map (g ∘ Z))
  rw [← Measure.map_map (hf.prodMk hg) hZ.measurable, ← Measure.map_map hf hZ.measurable,
    ← Measure.map_map hg hZ.measurable, hZ.map_eq]
  exact hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

/-- The driving law supplies the restart and small-cut identities required by Lemma B5.1. -/
noncomputable def restartInputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) (k : ℕ) : RestartInputs μ ξ (1 / 2) c k :=
  Classical.choice (show Nonempty (RestartInputs μ ξ (1 / 2) c k) from by
    obtain ⟨ν, hν⟩ := Xi.exists_process
    obtain ⟨Z, hZ, hcoord⟩ := exists_product_realization hξ hν
    obtain ⟨R⟩ := exists_regularPath hν (by norm_num : (0 : ℝ) < 1 / 2)
    let L := tailSup (1 / 2) c (drivers R) k
    let K (n : ℕ) := canonicalRestart R c (cutSequence n)
    let r (n : ℕ) (ω : Ω) := canonicalCutEmbedding R c (cutSequence n) (Z ω [])
    let F (n : ℕ) : Ω → ℝ≥0∞ := L ∘ K n ∘ Z
    let C (n : ℕ) (ω : Ω) := cutTailSup (1 / 2) c (ξ ω) k (r n ω)
    have hL : Measurable L := measurable_canonicalTail R hc k
    have hK (n : ℕ) := canonicalRestart_law_indep R hν hc (cutSequence n)
    have hEq := ae_drivers_realization R hZ hcoord
    have hzroot : MeasurePreserving (fun ω => Z ω []) μ (ν : Measure DLoc) :=
      (measurePreserving_eval_infinitePi (fun _ : Ulam => (ν : Measure DLoc)) []).comp hZ
    have hg : ∀ᵐ ω ∂μ, R.path (Z ω []) = Z ω [] ∧
        ∀ n, R.path (DLoc.shift (cutSequence n) (Z ω [])) =
          DLoc.shift (cutSequence n) (Z ω []) := by
      have hShift (n : ℕ) : MeasurePreserving (DLoc.shift (cutSequence n)) ν ν :=
        ⟨DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id),
          map_shift_eq hν (cutSequence n)⟩
      exact (hzroot.quasiMeasurePreserving.ae R.ae_eq).and
        (ae_all_iff.mpr fun n => ((hShift n).comp hzroot).quasiMeasurePreserving.ae R.ae_eq)
    refine ⟨⟨cutSequence, cutSequence_pos, C, F,
      fun n => (hL.comp (((hK n).1).measurable.comp hZ.measurable)).aemeasurable, ?_, ?_, ?_, ?_⟩⟩
    · intro n
      change μ.map (L ∘ (K n ∘ Z)) = μ.map (tailSup (1 / 2) c ξ k)
      rw [← Measure.map_map hL ((hK n).1.comp hZ).measurable, ((hK n).1.comp hZ).map_eq,
        ← hZ.map_eq, Measure.map_map hL hZ.measurable]
      apply Measure.map_congr
      filter_upwards [hEq] with ω hω
      change tailSup (1 / 2) c (fun _ : Unit => drivers R (Z ω)) k () =
        tailSup (1 / 2) c (fun _ : Unit => ξ ω) k ()
      rw [hω]
    · intro n
      let V (z : PathFamily) := (z []).1 (cutSequence n)
      have hV : Measurable V := (DLoc.measurable_eval _).comp (measurable_pi_apply [])
      have hi := indepFun_pullback hZ hV (hL.comp (hK n).1.measurable)
        ((hK n).2.comp measurable_id hL)
      apply hi.congr ?_ (ae_of_all _ fun _ => rfl)
      filter_upwards [hcoord] with ω hω
      exact congrFun (hω []) (cutSequence n)
    · intro n
      filter_upwards [hg, hEq] with ω hgood hω
      obtain ⟨-, -, he⟩ := canonicalCutTail_spec R hc (Z ω) (cutSequence n) k
        hgood.1 (hgood.2 n)
      change cutTailSup (1 / 2) c (ξ ω) k (r n ω) =
        ENNReal.ofReal (Real.exp (3 * ξ ω [] (cutSequence n))) * F n ω
      change drivers R (Z ω) = ξ ω at hω
      rw [← hω]
      exact he
    · have hgen := CellCanonical.cellGenerationLaw hξ (by norm_num : (0 : ℝ) < 1 / 2) hc
      filter_upwards [hg, hEq,
        ae_tsum_iSup_cube_lt_top_of_inputs hξ (by norm_num) hc hgen kappaNegative,
        ae_tsum_generationAbsorptionSup_lt_top_of_inputs hξ hc hgen kappaNegative,
        ae_finite_generation_absorptionFive hξ hc hgen] with ω hgood hω hs hgSum hf
      intro hpos
      change drivers R (Z ω) = ξ ω at hω
      have hmatch (n : ℕ) := canonicalCutTail_spec R hc (Z ω) (cutSequence n) k
        hgood.1 (hgood.2 n)
      have ha := tendsto_rootCutTime (γ := (1 / 2 : ℝ)) (c := c)
        ((regular_drivers R (Z ω)).cadlag [])
      have hFifth (n : ℕ) : (∑' u : generation n,
          ENNReal.ofReal (absorptionTime (cell (1 / 2) c (drivers R (Z ω)) u)) ^ 5) ≠ ⊤ := by
        rw [hω]
        simpa only [absorptionFiveMoment, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_pow] using hf n
      have hsup : (∑' u, ⨆ t,
          ENNReal.ofReal (cell (1 / 2) c (drivers R (Z ω)) u t ^ 3)) ≠ ⊤ := by
        rw [hω]
        exact hs.ne
      have hsum : (∑' n, ⨆ u : generation n,
          ENNReal.ofReal (absorptionTime (cell (1 / 2) c (drivers R (Z ω)) u))) ≠ ⊤ := by
        rw [hω]
        exact hgSum.ne
      have hpos' : 0 < tailSup (1 / 2) c (fun _ : Unit => drivers R (Z ω)) k () := by
        rw [hω]
        exact hpos
      have hev := eventually_cutTailSup_eq (k := k) hc (regular_drivers R (Z ω))
        hsup hsum hFifth ha (fun n => (hmatch n).1) (fun n => (hmatch n).2.1) hpos'
      filter_upwards [hev] with n hn
      change tailSup (1 / 2) c (fun _ : Unit => ξ ω) k () =
        cutTailSup (1 / 2) c (ξ ω) k (r n ω)
      rw [← hω]
      exact hn.symm)

end PlanarMapsGrowthFragmentations.TailAtomless
