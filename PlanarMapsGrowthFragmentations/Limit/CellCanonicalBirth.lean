/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalCells

/-!
# Atomlessness of non-root birth sizes

Condition on the birth size of the mother. The independent jump size in its unit cell has no atoms,
and scaling by the given mother's size preserves atomlessness at every positive level.
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellCanonical

open CellLaw.Ranked LampertiPath

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

private theorem measurable_unitJumpSize (hc : 0 < c) (j : ℕ) :
    Measurable fun z => jumpSize (unitCell R c z) j := by
  apply measurable_jumpSize (fun z => (unitCell_regular R hc z).2.1)
  · intro t
    have hm : Measurable (fun (z : DLoc) (_ : Ulam) => z) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    exact (measurable_cell_apply R hc [] t).comp hm
  · intro z
    obtain ⟨T, -, -, hT, -⟩ := (unitCell_regular R hc z).2.2.2.1
    exact ⟨T, hT⟩

private theorem ae_unitJumpSize_ne [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c) (j : ℕ) (a : ℝ) :
    ∀ᵐ z ∂ν, jumpSize (unitCell R c z) j ≠ a := by
  filter_upwards [R.ae_eq, Xi.ae_daughterMass_ne_const hν a] with z hz hatom
  let f := unitCell R c z
  let h := R.regular z
  have hf := unitCell_regular R hc z
  obtain ⟨_, -, -, hfabs, -⟩ := hf.2.2.2.1
  obtain ⟨t, ht⟩ := exists_isRankedJump hf.2.1 hfabs hf.2.2.2.2.2 j
  have hdrop : drop f t = drop (lamperti γ (R.path z).1) (c * t) := by
    have hf' : f = scaled γ (R.path z).1 1 c := funext CellScale.cell_nil_eq_scaled
    rw [hf', drop_scaled (h.cadlag []) (h.decay []) zero_lt_one hc]
    simp
  have hpos : 0 < drop (lamperti γ (R.path z).1) (c * t) := hdrop ▸ ht.1
  obtain ⟨s, hs, hspos⟩ := (drop_lamperti_pos_iff_exists (h.cadlag []) (h.decay [])
    (h.lifetime []) (c * t)).mp hpos
  have hmem : s ∈ Xi.jumpTimes (R.path z).1 := by
    refine ⟨pos_of_ne_zero (by rintro rfl; simp [drop, leftLim_eq_of_isBot isBot_zero] at hspos),
      ?_⟩
    rw [Xi.signedJump, sub_ne_zero]
    intro heq
    rw [drop, heq, sub_self] at hspos
    exact (lt_irrefl 0 hspos).elim
  rw [jumpSize_of_isRankedJump hf.2.1 hfabs ht, hdrop, hs,
    drop_lamperti_clock (h.cadlag [])]
  have he : R.path z = z := hz
  have hmem' : s ∈ Xi.jumpTimes z.1 := he ▸ hmem
  rw [he]
  simpa only [Xi.signedJump, Real.exp_sub, mul_sub, mul_one,
    mul_div_cancel₀ _ (Real.exp_ne_zero _)] using hatom ⟨s, hmem'⟩

private theorem ae_birth_cons_ne [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) (hc : 0 < c) (j : ℕ) (u : Ulam)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂productLaw ν, cell γ c (drivers R z) (j :: u) 0 ≠ ε := by
  let B (z : PathFamily) := cell γ c (drivers R z) u 0
  let G (z : DLoc) := jumpSize (unitCell R c z) j
  have hB : Measurable B := measurable_cell_apply R hc u 0
  have hG : Measurable G := measurable_unitJumpSize R hc j
  have hmap : (productLaw ν).map (fun z => (B z, z u)) = ((productLaw ν).map B).prod ν := by
    rw [(indepFun_birth_eval R hc u).map_prod_eq_prod_map_map hB.aemeasurable
      (measurable_pi_apply u).aemeasurable, productLaw, Measure.infinitePi_map_eval]
  have hm : MeasurableSet {p : ℝ × DLoc | p.1 * G p.2 ≠ ε} :=
    (measurableSet_eq_fun (measurable_fst.mul (hG.comp measurable_snd)) measurable_const).compl
  have hp : ∀ᵐ p ∂((productLaw ν).map B).prod ν, p.1 * G p.2 ≠ ε := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards with x
    by_cases hx : x = 0
    · filter_upwards with z
      rw [hx, zero_mul]
      exact hε.ne
    · filter_upwards [ae_unitJumpSize_ne R hν hc j (ε / x)] with z hz
      exact fun he => hz ((eq_div_iff hx).mpr (by rwa [mul_comm]))
  have hpair := (ae_map_iff (hB.prodMk (measurable_pi_apply u)).aemeasurable hm).mp
    (hmap.symm ▸ hp)
  filter_upwards [hpair] with z hz
  rwa [birth_cons R, jumpSize_cell R hc]

/-- Every non-root birth size has zero mass at each positive level, as required in Lemma 21. -/
theorem birth_atomless {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) (hu : u ≠ []) (ε : ℝ) (hε : 0 < ε) :
    μ {ω | cell γ c (ξ ω) u 0 = ε} = 0 := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons j u =>
    obtain ⟨ν, hν⟩ := Xi.exists_process
    obtain ⟨Z, hZ, hcoords⟩ := exists_product_realization hξ hν
    obtain ⟨R⟩ := exists_regularPath hν hγ
    have he := ae_drivers_realization R hZ hcoords
    have h := hZ.quasiMeasurePreserving.ae (ae_birth_cons_ne R hν hc j u hε)
    have hne : ∀ᵐ ω ∂μ, cell γ c (ξ ω) (j :: u) 0 ≠ ε := by
      filter_upwards [he, h] with ω hω h'
      simpa only [hω] using h'
    simpa only [not_not] using ae_iff.mp hne

end PlanarMapsGrowthFragmentations.CellCanonical
