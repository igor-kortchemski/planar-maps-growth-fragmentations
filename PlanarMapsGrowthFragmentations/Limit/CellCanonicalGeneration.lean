/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalCells
public import PlanarMapsGrowthFragmentations.Limit.CellLawIndepMeasurable

/-!
# Generation moment factorization

First compute on the product of path laws, where a birth size and its driver are independent.
Then transport the nonnegative integrals along the path realization of the original system.
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellCanonical

open CellLaw.Independence Generations LampertiPath

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

private theorem measurable_supPower (hc : 0 < c) (u : Ulam) {q : ℝ} (hq : 0 < q) :
    Measurable fun z => ⨆ t, ENNReal.ofReal (cell γ c (drivers R z) u t ^ q) := by
  simp_rw [cell_supPower R hc]
  exact (measurable_birthPower R hc u q).mul
    ((measurable_unitSupPower R hq).comp (measurable_pi_apply u))

private theorem measurable_absorptionFive (hc : 0 < c) (u : Ulam) :
    Measurable fun z => ENNReal.ofReal
      ((CellScale.absorptionTime (cell γ c (drivers R z) u) : ℝ) ^ 5) := by
  simp_rw [cell_absorptionFive R hc]
  exact (measurable_birthPower R hc u (5 * γ)).mul
    ((measurable_unitAbsorptionFive R c).comp (measurable_pi_apply u))

private theorem lintegral_unitJumpSum [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ z, ∑' j, ENNReal.ofReal (jumpSize (unitCell R c z) j ^ q) ∂ν) =
      ENNReal.ofReal (CellMoments.daughterMoment q) := by
  have hq₀ : 0 < q := by linarith [hq.1]
  rw [← CellMoments.lintegral_daughterMass_rpow_eq_ofReal hν (by linarith [hq.1])
    (CellSup.psi_neg_of_pos_of_le_three hq₀ hq.2.le) (ne_top_of_lt (kappaNegative q hq))]
  apply lintegral_congr_ae
  filter_upwards [R.ae_eq] with z hz
  let h := R.regular z
  have he : R.path z = z := hz
  calc
    _ = ∑' t, ENNReal.ofReal (drop (lamperti γ (R.path z).1) t ^ q) :=
      rootJumpSum_eq_drop_lamperti (Z := fun p _ => (R.path p).1) z h hc hq₀
    _ = _ := by
      rw [CellMoments.tsum_drop_lamperti (h.cadlag []) (h.decay [])
        (lt_top_iff_ne_top.mpr (h.lifetime [])) (h.nonneg []) hq₀, he]

private theorem lintegral_birthPower_cons [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c)
    (u : Ulam) (q : ℝ) (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ z, ∑' j, ENNReal.ofReal (cell γ c (drivers R z) (j :: u) 0 ^ q) ∂productLaw ν) =
      ENNReal.ofReal (CellMoments.daughterMoment q) *
        ∫⁻ z, ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) ∂productLaw ν := by
  let G (z : DLoc) := ∑' j, ENNReal.ofReal (jumpSize (unitCell R c z) j ^ q)
  have hG : Measurable G :=
    measurable_rootJumpSum (fun z => R.regular z)
      (fun _ t => (DLoc.measurable_eval t).comp R.measurable_path) hc (by linarith [hq.1])
  have he (z : PathFamily) :
      (∑' j, ENNReal.ofReal (cell γ c (drivers R z) (j :: u) 0 ^ q)) =
        ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) * G (z u) := by
    let B := cell γ c (drivers R z) u 0
    have hB : 0 < B := (cell_regular R hc z u).1
    rw [ENNReal.tsum_mul_left.symm]
    apply tsum_congr
    intro j
    rw [birth_cons R, jumpSize_cell R hc, Real.mul_rpow hB.le]
    · exact ENNReal.ofReal_mul (Real.rpow_nonneg hB.le q)
    · change 0 ≤ jumpSize (cell γ c (drivers R (fun _ => z u)) []) j
      rw [← birth_cons R]
      exact (cell_regular R hc (fun _ => z u) [j]).1.le
  simp_rw [he]
  rw [lintegral_birthPower_mul R hc u q hG, lintegral_unitJumpSum R hν hc hq, mul_comm]

private theorem lintegral_daughter_observable [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c)
    (u : Ulam) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) {G : DLoc → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, ∑' j, ENNReal.ofReal (cell γ c (drivers R z) (j :: u) 0 ^ q) * G (z (j :: u))
        ∂productLaw ν) =
      ENNReal.ofReal (CellMoments.daughterMoment q) *
        (∫⁻ z, ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) ∂productLaw ν) *
        ∫⁻ z, G z ∂ν := by
  have hm (j : ℕ) : AEMeasurable
      (fun z => ENNReal.ofReal (cell γ c (drivers R z) (j :: u) 0 ^ q)) (productLaw ν) :=
    (measurable_birthPower R hc (j :: u) q).aemeasurable
  have hm' (j : ℕ) : AEMeasurable (fun z =>
      ENNReal.ofReal (cell γ c (drivers R z) (j :: u) 0 ^ q) * G (z (j :: u))) (productLaw ν) :=
    (hm j).mul (hG.comp (measurable_pi_apply (j :: u))).aemeasurable
  rw [lintegral_tsum hm']
  simp_rw [lintegral_birthPower_mul R hc _ q hG]
  rw [ENNReal.tsum_mul_right, ← lintegral_tsum hm, lintegral_birthPower_cons R hν hc u q hq]

private theorem root_birth (z : PathFamily) : cell γ c (drivers R z) [] 0 = 1 := by
  let h := regular_drivers R z
  simp [cell, lamperti_zero (h.cadlag []) (h.zero [])]

private theorem lintegral_eval [IsProbabilityMeasure ν] {G : DLoc → ℝ≥0∞}
    (hG : Measurable G) (u : Ulam) :
    (∫⁻ z, G (z u) ∂productLaw ν) = ∫⁻ z, G z ∂ν :=
  (measurePreserving_eval_infinitePi (fun _ : Ulam => ν) u).lintegral_comp hG

private theorem product_generationLaw [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c) :
    CellGenerationLaw (productLaw ν) (drivers R) γ c where
  aemeasurable_zero u := (measurable_cell_apply R hc u 0).aemeasurable
  aemeasurable_zero_rpow u q := (measurable_birthPower R hc u q).aemeasurable
  aemeasurable_iSup_rpow u q hq := (measurable_supPower R hc u hq).aemeasurable
  aemeasurable_absorptionTime_five u := (measurable_absorptionFive R hc u).aemeasurable
  lintegral_zero_cons := lintegral_birthPower_cons R hν hc
  lintegral_iSup_cons u q hq := by
    have hq₀ : 0 < q := by linarith [hq.1]
    let G (z : DLoc) := ⨆ t, ENNReal.ofReal (lamperti γ (R.path z).1 t ^ q)
    have hG : Measurable G := measurable_unitSupPower R hq₀
    have hroot :
        (∫⁻ z, ⨆ t, ENNReal.ofReal (cell γ c (drivers R z) [] t ^ q) ∂productLaw ν) =
          ∫⁻ z, G z ∂ν := by
      calc
        _ = ∫⁻ z, G (z []) ∂productLaw ν := lintegral_congr fun z => by
          rw [cell_supPower R hc, root_birth R, Real.one_rpow, ENNReal.ofReal_one, one_mul]
          rfl
        _ = _ := lintegral_eval hG []
    rw [hroot, ← lintegral_daughter_observable R hν hc u hq hG]
    exact lintegral_congr fun z => tsum_congr fun j => cell_supPower R hc z (j :: u) q
  lintegral_absorptionTime_cons u hγ := by
    simp_rw [cell_absorptionFive R hc]
    rw [lintegral_daughter_observable R hν hc u hγ (measurable_unitAbsorptionFive R c)]
    simp_rw [root_birth R, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    rw [lintegral_eval (measurable_unitAbsorptionFive R c) []]

/-- Every driving family satisfies the generation moment identities in the admissible range. -/
theorem cellGenerationLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (hγ : 0 < γ) (hc : 0 < c) : CellGenerationLaw μ ξ γ c := by
  obtain ⟨ν, hν⟩ := Xi.exists_process
  obtain ⟨Z, hZ, hcoords⟩ := exists_product_realization hξ hν
  obtain ⟨R⟩ := exists_regularPath hν hγ
  have heq := ae_drivers_realization R hZ hcoords
  have hgen := product_generationLaw R hν hc
  have hm {A : Type} [MeasurableSpace A] (F : (Ulam → ℝ≥0 → ℝ) → A)
      (hF : Measurable fun z => F (drivers R z)) : AEMeasurable (fun ω => F (ξ ω)) μ :=
    (hF.comp hZ.measurable).aemeasurable.congr (heq.fun_comp F)
  have hI (F : (Ulam → ℝ≥0 → ℝ) → ℝ≥0∞) (hF : Measurable fun z => F (drivers R z)) :
      (∫⁻ ω, F (ξ ω) ∂μ) = ∫⁻ z, F (drivers R z) ∂productLaw (ν : Measure DLoc) :=
    (lintegral_congr_ae (heq.fun_comp F).symm).trans (hZ.lintegral_comp hF)
  have hb (u : Ulam) (q : ℝ) := hI (fun y => ENNReal.ofReal (cell γ c y u 0 ^ q))
    (measurable_birthPower R hc u q)
  have hs (u : Ulam) {q : ℝ} (hq : 0 < q) :=
    hI (fun y => ⨆ t, ENNReal.ofReal (cell γ c y u t ^ q)) (measurable_supPower R hc u hq)
  have ha (u : Ulam) := hI (fun y =>
    ENNReal.ofReal ((CellScale.absorptionTime (cell γ c y u) : ℝ) ^ 5))
      (measurable_absorptionFive R hc u)
  refine ⟨fun u => hm (fun y => cell γ c y u 0) (measurable_cell_apply R hc u 0),
    fun u q => hm (fun y => ENNReal.ofReal (cell γ c y u 0 ^ q))
      (measurable_birthPower R hc u q),
    fun u q hq => hm (fun y => ⨆ t, ENNReal.ofReal (cell γ c y u t ^ q))
      (measurable_supPower R hc u hq),
    fun u => hm (fun y => ENNReal.ofReal ((CellScale.absorptionTime (cell γ c y u) : ℝ) ^ 5))
      (measurable_absorptionFive R hc u), ?_, ?_, ?_⟩
  · intro u q hq
    rw [hI (fun y => ∑' j, ENNReal.ofReal (cell γ c y (j :: u) 0 ^ q))
      (Measurable.tsum fun j => measurable_birthPower R hc (j :: u) q), hb]
    exact hgen.lintegral_zero_cons u q hq
  · intro u q hq
    have hq₀ : 0 < q := by linarith [hq.1]
    rw [hI (fun y => ∑' j, ⨆ t, ENNReal.ofReal (cell γ c y (j :: u) t ^ q))
      (Measurable.tsum fun j => measurable_supPower R hc (j :: u) hq₀), hb, hs [] hq₀]
    exact hgen.lintegral_iSup_cons u q hq
  · intro u hγ'
    rw [hI (fun y => ∑' j, ENNReal.ofReal
      ((CellScale.absorptionTime (cell γ c y (j :: u)) : ℝ) ^ 5))
        (Measurable.tsum fun j => measurable_absorptionFive R hc (j :: u)), hb, ha]
    exact hgen.lintegral_absorptionTime_cons u hγ'

end PlanarMapsGrowthFragmentations.CellCanonical
