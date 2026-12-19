/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsInputs

/-!
# Moment sums over the generations of a cell system

This file proves the generation recursion used by Lemmas 3 and 20 and Corollary 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

/-- The cells in generation `n`. -/
abbrev generation (n : ℕ) := {u : Ulam // u.length = n}

/-- The nonnegative initial-size `q`-moment of one cell. -/
noncomputable def zeroMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (u : Ulam) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ

/-- The nonnegative supremum `q`-moment of one cell. -/
noncomputable def supMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (u : Ulam) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ

noncomputable def generationSuccEquiv (n : ℕ) : (ℕ × generation n) ≃ generation (n + 1) :=
  Equiv.ofBijective
    (fun p => ⟨p.1 :: p.2.1, by simp only [List.length_cons, p.2.2]⟩) <| by
      constructor
      · rintro ⟨j, u⟩ ⟨k, v⟩ h
        have h' := congrArg Subtype.val h
        simp only at h'
        obtain ⟨hjk, huv⟩ := List.cons.inj h'
        subst k
        have : u = v := Subtype.ext huv
        subst v
        rfl
      · rintro ⟨u, hu⟩
        rw [List.length_eq_succ_iff] at hu
        obtain ⟨j, v, hjv, hv⟩ := hu
        refine ⟨(j, ⟨v, hv⟩), ?_⟩
        exact Subtype.ext hjv

theorem tsum_generation_succ {n : ℕ} (f : Ulam → ℝ≥0∞) :
    (∑' u : generation (n + 1), f u.1) = ∑' u : generation n, ∑' j, f (j :: u.1) := by
  rw [← (generationSuccEquiv n).tsum_eq (fun v : generation (n + 1) => f v.1)]
  change (∑' p : ℕ × generation n, f (p.1 :: p.2.1)) = _
  simpa only using
    (ENNReal.tsum_prod (f := fun j (u : generation n) => f (j :: u.1))).trans
      (ENNReal.tsum_comm (f := fun j (u : generation n) => f (j :: u.1)))

instance uniqueGenerationZero : Unique (generation 0) where
  default := ⟨[], rfl⟩
  uniq u := by
    apply Subtype.ext
    simpa using u.2

/-- Splitting a sum over the Ulam tree according to generation. -/
theorem tsum_ulam_eq_tsum_generation (f : Ulam → ℝ≥0∞) :
    (∑' u, f u) = ∑' n, ∑' u : generation n, f u.1 := by
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq f]
  simpa only [Equiv.sigmaFiberEquiv_apply] using
    ENNReal.tsum_sigma (fun n (u : generation n) => f u.1)

/-- The expectation of the sum of initial-size moments in generation `n` is `m(q)^n`. -/
theorem lintegral_zero_generation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ γ c) (q : ℝ) (n : ℕ)
    (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' u : generation n, ENNReal.ofReal (cell γ c (ξ ω) u.1 0 ^ q) ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment q) ^ n := by
  induction n with
  | zero =>
      calc
        _ = ∑' u : generation 0, zeroMoment μ ξ γ c u.1 q :=
          lintegral_tsum (fun u : generation 0 => hgen.aemeasurable_zero_rpow u.1 q)
        _ = zeroMoment μ ξ γ c [] q := by
          apply tsum_eq_single default
          intro u hu
          exact (hu (Unique.eq_default u)).elim
        _ = _ := by
          have hroot : (fun ω => ENNReal.ofReal (cell γ c (ξ ω) ([] : Ulam) 0 ^ q)) =ᵐ[μ]
              fun _ => 1 := by
            filter_upwards [(hξ.isXi []).cadlag, (hξ.isXi []).zero] with ω hcad hzero
            simp only [cell, mul_zero]
            rw [lamperti_zero hcad hzero, Real.one_rpow, ENNReal.ofReal_one]
          rw [zeroMoment, lintegral_congr_ae hroot]
          simp
  | succ n ih =>
      calc
        _ = ∫⁻ ω, ∑' u : generation n, ∑' j,
            ENNReal.ofReal (cell γ c (ξ ω) (j :: u.1) 0 ^ q) ∂μ :=
          lintegral_congr fun ω => tsum_generation_succ (n := n)
            (fun u => ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q))
        _ = ∑' u : generation n, ∫⁻ ω, ∑' j,
            ENNReal.ofReal (cell γ c (ξ ω) (j :: u.1) 0 ^ q) ∂μ :=
          lintegral_tsum (fun u : generation n => AEMeasurable.tsum fun j =>
            hgen.aemeasurable_zero_rpow (j :: u.1) q)
        _ = ∑' u : generation n, ENNReal.ofReal (CellMoments.daughterMoment q) *
            zeroMoment μ ξ γ c u.1 q := by
          apply tsum_congr
          intro u
          simpa only [zeroMoment] using hgen.lintegral_zero_cons u.1 q hq
        _ = ENNReal.ofReal (CellMoments.daughterMoment q) *
            ∑' u : generation n, zeroMoment μ ξ γ c u.1 q := ENNReal.tsum_mul_left
        _ = _ := by
          simp only [zeroMoment]
          rw [← lintegral_tsum (fun u : generation n => hgen.aemeasurable_zero_rpow u.1 q),
            ih, pow_succ, mul_comm]

private theorem tsum_daughterMoment_ofReal (hκ : KappaNegative) {q : ℝ}
    (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∑' n : ℕ, ENNReal.ofReal (CellMoments.daughterMoment q) ^ n) =
      ENNReal.ofReal (Psi q / (kappa q).toReal) := by
  have hΨ : Psi q < 0 :=
    CellSup.psi_neg_of_pos_of_le_three (by linarith [hq.1]) (by linarith [hq.2])
  have hm0 : 0 ≤ CellMoments.daughterMoment q :=
    div_nonneg ENNReal.toReal_nonneg (neg_pos.mpr hΨ).le
  have hm1 : CellMoments.daughterMoment q < 1 :=
    CellMoments.daughterMoment_lt_one hΨ (hκ q hq)
  have hpow (n : ℕ) : ENNReal.ofReal (CellMoments.daughterMoment q) ^ n =
      ENNReal.ofReal (CellMoments.daughterMoment q ^ n) := (ENNReal.ofReal_pow hm0 n).symm
  simp only [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hm0 n)
    (summable_geometric_of_lt_one hm0 hm1), CellMoments.tsum_daughterMoment hΨ (hκ q hq)]

/-- **Lemma 3**, with the sign of `kappa` and the generation independence identities as
explicit inputs. -/
theorem bertoinLemma3_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' u, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ) =
      ENNReal.ofReal (Psi q / (kappa q).toReal) := by
  calc
    _ = ∑' u, zeroMoment μ ξ γ c u q :=
      lintegral_tsum (fun u => hgen.aemeasurable_zero_rpow u q)
    _ = ∑' n, ∑' u : generation n, zeroMoment μ ξ γ c u.1 q :=
      tsum_ulam_eq_tsum_generation _
    _ = ∑' n, ∫⁻ ω, ∑' u : generation n,
        ENNReal.ofReal (cell γ c (ξ ω) u.1 0 ^ q) ∂μ := by
      apply tsum_congr
      intro n
      exact (lintegral_tsum (fun u : generation n =>
        hgen.aemeasurable_zero_rpow u.1 q)).symm
    _ = ∑' n : ℕ, ENNReal.ofReal (CellMoments.daughterMoment q) ^ n := by
      exact tsum_congr fun n => lintegral_zero_generation hξ hgen q n hq
    _ = _ := tsum_daughterMoment_ofReal hκ hq

theorem bddAbove_rpow_of_cellRegularity {f : ℝ≥0 → ℝ} {q : ℝ}
    (hf : CellPathRegularity f) (hq : 0 ≤ q) : BddAbove (range fun t => f t ^ q) := by
  obtain ⟨T, _, hpos, hzero, _⟩ := hf.2.2.2.1
  obtain ⟨B, hB⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hf.2.1 isCompact_Icc)).2
  refine ⟨max (B ^ q) 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : (t : ℝ) < T
  · apply le_max_of_le_left
    apply Real.rpow_le_rpow (hpos t ht).le _ hq
    exact hB ⟨t, ⟨bot_le, ht.le⟩, rfl⟩
  · apply le_max_of_le_right
    change f t ^ q ≤ 1
    rw [hzero t (le_of_not_gt ht)]
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Real.zero_rpow hq0]
      exact zero_le_one

theorem ofReal_iSup_rpow_of_cellRegularity {f : ℝ≥0 → ℝ} {q : ℝ}
    (hf : CellPathRegularity f) (hq : 0 ≤ q) :
    ENNReal.ofReal (⨆ t, f t ^ q) = ⨆ t, ENNReal.ofReal (f t ^ q) :=
  Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    ENNReal.ofReal_mono (bddAbove_rpow_of_cellRegularity hf hq)


/-- A regular cell path is nonnegative at every age. -/
theorem cell_nonneg_of_cellRegularity {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) (t : ℝ≥0) :
    0 ≤ f t := by
  obtain ⟨T, -, hpos, hzero, -⟩ := hf.2.2.2.1
  by_cases ht : (t : ℝ) < T
  · exact (hpos t ht).le
  · rw [hzero t (le_of_not_gt ht)]

/-- The real supremum of nonnegative powers of a regular cell is nonnegative. -/
theorem iSup_rpow_nonneg_of_cellRegularity {f : ℝ≥0 → ℝ} {q : ℝ}
    (hf : CellPathRegularity f) (hq : 0 ≤ q) : 0 ≤ ⨆ t, f t ^ q := by
  apply le_trans (Real.rpow_nonneg (cell_nonneg_of_cellRegularity hf 0) q)
  exact le_ciSup (bddAbove_rpow_of_cellRegularity hf hq) 0

/-- The one-cell supremum bound in `ENNReal`-supremum form. -/
theorem lintegral_iSup_ancestor_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) [] t ^ q) ∂μ) ≤
      ENNReal.ofReal (3 / (3 - q)) := by
  calc
    _ = ∫⁻ ω, ENNReal.ofReal ((⨆ t, (cell γ c (ξ ω) [] t) ^ q)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hω
      exact (ofReal_iSup_rpow_of_cellRegularity (hω []) (by linarith [hq.1])).symm
    _ ≤ _ := CellSup.lintegral_iSup_ancestor_cell_rpow_le hξ hc (by linarith [hq.1])
      (by linarith [hq.2])

/-- The root generation has the root supremum moment. -/
theorem lintegral_iSup_generation_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hgen : CellGenerationLaw μ ξ γ c) (q : ℝ) (hq : 0 < q) :
    (∫⁻ ω, ∑' u : generation 0, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u.1 t ^ q) ∂μ) =
      supMoment μ ξ γ c [] q := by
  calc
    _ = ∑' u : generation 0, supMoment μ ξ γ c u.1 q :=
      lintegral_tsum (fun u : generation 0 => hgen.aemeasurable_iSup_rpow u.1 q hq)
    _ = _ := by
      apply tsum_eq_single default
      intro u hu
      exact (hu (Unique.eq_default u)).elim

/-- The supremum moment of generation `n + 1` is the `(n + 1)`-st daughter moment times
the root supremum moment. -/
theorem lintegral_iSup_generation_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ γ c) (q : ℝ) (n : ℕ)
    (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' u : generation (n + 1), ⨆ t,
      ENNReal.ofReal (cell γ c (ξ ω) u.1 t ^ q) ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment q) ^ (n + 1) *
        supMoment μ ξ γ c [] q := by
  calc
    _ = ∫⁻ ω, ∑' u : generation n, ∑' j,
        ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) (j :: u.1) t ^ q) ∂μ :=
      lintegral_congr fun ω => tsum_generation_succ (n := n)
        (fun u => ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q))
    _ = ∑' u : generation n, ∫⁻ ω, ∑' j,
        ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) (j :: u.1) t ^ q) ∂μ :=
      lintegral_tsum (fun u : generation n => AEMeasurable.tsum fun j =>
        hgen.aemeasurable_iSup_rpow (j :: u.1) q (by linarith [hq.1]))
    _ = ∑' u : generation n, ENNReal.ofReal (CellMoments.daughterMoment q) *
        zeroMoment μ ξ γ c u.1 q * supMoment μ ξ γ c [] q := by
      apply tsum_congr
      intro u
      simpa only [zeroMoment, supMoment] using hgen.lintegral_iSup_cons u.1 q hq
    _ = ENNReal.ofReal (CellMoments.daughterMoment q) *
        (∑' u : generation n, zeroMoment μ ξ γ c u.1 q) * supMoment μ ξ γ c [] q := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = _ := by
      simp only [zeroMoment]
      rw [← lintegral_tsum (fun u : generation n => hgen.aemeasurable_zero_rpow u.1 q),
        lintegral_zero_generation hξ hgen q n hq, pow_succ]
      ac_rfl

set_option maxHeartbeats 1000000 in
/-- The total expected sum of supremum moments, bounded by the geometric generation series. -/
theorem lintegral_iSup_le_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ) ≤
      supMoment μ ξ γ c [] q +
        ENNReal.ofReal (Psi q / (kappa q).toReal) * supMoment μ ξ γ c [] q := by
  rw [lintegral_tsum (fun u => hgen.aemeasurable_iSup_rpow u q (by linarith [hq.1])),
    tsum_ulam_eq_tsum_generation]
  rw [tsum_eq_zero_add' (ENNReal.summable (f := fun n =>
    ∑' u : generation (n + 1), supMoment μ ξ γ c u.1 q))]
  rw [← lintegral_tsum (fun u : generation 0 =>
      hgen.aemeasurable_iSup_rpow u.1 q (by linarith [hq.1])),
    lintegral_iSup_generation_zero hgen q (by linarith [hq.1])]
  refine add_le_add le_rfl ?_
  calc
    _ = ∑' n : ℕ, ∫⁻ ω, ∑' u : generation (n + 1),
        ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u.1 t ^ q) ∂μ := by
      apply tsum_congr
      intro n
      exact (lintegral_tsum (fun u : generation (n + 1) =>
        hgen.aemeasurable_iSup_rpow u.1 q (by linarith [hq.1]))).symm
    _ = ∑' n : ℕ, ENNReal.ofReal (CellMoments.daughterMoment q) ^ (n + 1) *
        supMoment μ ξ γ c [] q :=
      tsum_congr fun n => lintegral_iSup_generation_succ hξ hgen q n hq
    _ = ENNReal.ofReal (CellMoments.daughterMoment q) *
        (∑' n : ℕ, ENNReal.ofReal (CellMoments.daughterMoment q) ^ n) *
          supMoment μ ξ γ c [] q := by
      apply Eq.trans (tsum_congr fun n => by rw [pow_succ'])
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (CellMoments.daughterMoment q) *
        ENNReal.ofReal (Psi q / (kappa q).toReal) * supMoment μ ξ γ c [] q := by
      rw [tsum_daughterMoment_ofReal hκ hq]
    _ ≤ _ := by
      have hm1 : ENNReal.ofReal (CellMoments.daughterMoment q) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (CellMoments.daughterMoment_lt_one
          (CellSup.psi_neg_of_pos_of_le_three (by linarith [hq.1]) (by linarith [hq.2]))
          (hκ q hq)).le
      have hm : ENNReal.ofReal (CellMoments.daughterMoment q) *
          ENNReal.ofReal (Psi q / (kappa q).toReal) ≤
          ENNReal.ofReal (Psi q / (kappa q).toReal) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1
          (bot_le : 0 ≤ ENNReal.ofReal (Psi q / (kappa q).toReal))
      exact mul_le_mul_of_nonneg_right hm bot_le

/-- In particular, the total expected supremum sum is finite. -/
theorem lintegral_iSup_lt_top_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ) < ⊤ := by
  apply (lintegral_iSup_le_of_inputs hξ hgen hκ hq).trans_lt
  have hroot : supMoment μ ξ γ c [] q < ⊤ :=
    (lintegral_iSup_ancestor_le hξ hγ hc hq).trans_lt ENNReal.ofReal_lt_top
  exact ENNReal.add_lt_top.mpr ⟨hroot, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hroot⟩

end PlanarMapsGrowthFragmentations.Generations
