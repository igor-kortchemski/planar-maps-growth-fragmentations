/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.FixedTimeSquare
public import Mathlib.Probability.Independence.Integration

/-!
# Square compensation on raw-time intervals

The conservation identity for a deterministic interval can be tested against a measurable
weight depending on the path through the left endpoint.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open BGW.Skorokhod
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.FixedTime

open Xi

/-- The square of the raw exponential cell size. -/
noncomputable def rawSquare (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * f s))

/-- The square of the daughter size at a raw jump time. -/
noncomputable def daughterSquare (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (daughterMass f s ^ (2 : ℝ))

/-- The sum of daughter squares over a raw-time interval, excluding its left endpoint. -/
noncomputable def windowSquare (f : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  ∑' s : jumpTimes f, if s.1 ∈ Ioc a b then daughterSquare f s.1 else 0

private theorem daughterSquare_eq_zero {f : ℝ≥0 → ℝ} {s : ℝ≥0}
    (hs : signedJump f s = 0) : daughterSquare f s = 0 := by
  simp [daughterSquare, daughterMass, hs]

private theorem windowSquare_eq_tsum (f : ℝ≥0 → ℝ) (a b : ℝ≥0) :
    windowSquare f a b = ∑' s : Ioc a b, daughterSquare f s.1 := by
  classical
  let e : ↑({s : jumpTimes f | s.1 ∈ Ioc a b} : Set _) ≃
      ↑({s : Ioc a b | signedJump f s.1 ≠ 0} : Set _) :=
    { toFun := fun s => ⟨⟨s.1.1, s.2⟩, s.1.2.2⟩
      invFun := fun s => ⟨⟨s.1.1, zero_le.trans_lt s.1.2.1, s.2⟩, s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' s : ↑({s : jumpTimes f | s.1 ∈ Ioc a b} : Set _), daughterSquare f s.1.1 :=
      by
        simpa only [Set.indicator, Set.mem_ofPred_eq, windowSquare] using
          (tsum_subtype {s : jumpTimes f | s.1 ∈ Ioc a b}
            (fun s => daughterSquare f s.1)).symm
    _ = ∑' s : ↑({s : Ioc a b | signedJump f s.1 ≠ 0} : Set _), daughterSquare f s.1.1 :=
      e.tsum_eq (fun s => daughterSquare f s.1.1)
    _ = _ := by
      change (∑' s : ({s : Ioc a b | signedJump f s.1 ≠ 0} : Set _),
        (fun s : Ioc a b => daughterSquare f s.1) s.1) = _
      rw [tsum_subtype {s : Ioc a b | signedJump f s.1 ≠ 0}
        (fun s : Ioc a b => daughterSquare f s.1)]
      apply tsum_congr
      intro s
      by_cases hs : signedJump f s.1 = 0 <;> simp [hs, daughterSquare_eq_zero]

theorem windowSquare_add (f : ℝ≥0 → ℝ) {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    windowSquare f a c = windowSquare f a b + windowSquare f b c := by
  classical
  rw [windowSquare, windowSquare, windowSquare, ← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  by_cases hs : s.1 ≤ b
  · simp [Set.mem_Ioc, hs, hs.trans hbc, not_lt_of_ge hs]
  · have hb := lt_of_not_ge hs
    simp [Set.mem_Ioc, hs, hb, hab.trans_lt hb]

theorem measurable_rawSquare (a : ℝ≥0) : Measurable fun f : DLoc => rawSquare f.1 a :=
  ((measurable_const.mul (DLoc.measurable_eval a)).exp).ennreal_ofReal

theorem measurable_windowSquare (a b : ℝ≥0) :
    Measurable fun f : DLoc => windowSquare f.1 a b := by
  classical
  let H (p : ℝ≥0 × ℝ × ℝ) :=
    if p.1 ∈ Ioc a b then ENNReal.ofReal
      ((Real.exp p.2.1 * (1 - Real.exp p.2.2)) ^ (2 : ℝ)) else 0
  have hH : Measurable H := by
    apply Measurable.ite (measurable_fst measurableSet_Ioc)
    · fun_prop
    · exact measurable_const
  have hm := (Measure.measurable_lintegral hH).comp measurable_jumpMeasure
  have he : (fun f : DLoc => windowSquare f.1 a b) =
      (fun m => ∫⁻ p, H p ∂m) ∘ jumpMeasure := by
    funext f
    exact (lintegral_jumpMeasure f hH).symm
  rw [he]
  exact hm

private theorem windowSquare_shift (f : DLoc) (a h : ℝ≥0) :
    windowSquare f.1 a (a + h) = rawSquare f.1 a * windowSquare (DLoc.shift a f).1 0 h := by
  let g := DLoc.shift a f
  let e : Ioc (0 : ℝ≥0) h ≃ Ioc a (a + h) :=
    { toFun := fun s => ⟨a + s.1, lt_add_of_pos_right _ s.2.1, add_le_add_right s.2.2 _⟩
      invFun := fun s => ⟨s.1 - a, tsub_pos_of_lt s.2.1, tsub_le_iff_right.mpr
        (by simpa only [add_comm h a] using s.2.2)⟩
      left_inv := fun s => Subtype.ext (add_tsub_cancel_left a s.1)
      right_inv := fun s => Subtype.ext (add_tsub_cancel_of_le s.2.1.le) }
  rw [windowSquare_eq_tsum, windowSquare_eq_tsum, ← e.tsum_eq, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  have he (v : ℝ≥0) : f.1 (a + v) = f.1 a + g.1 v := by
    change _ = _ + (_ - _)
    ring
  have hl := BGW.StableTrees.leftLim_add_time_of_eq f.2 g.2 s.2.1 he
  have hj : signedJump f.1 (a + s.1) = signedJump g.1 s.1 := by
    unfold signedJump
    rw [hl, he]
    ring
  have hd : daughterMass f.1 (a + s.1) = Real.exp (f.1 a) * daughterMass g.1 s.1 := by
    unfold daughterMass
    rw [hl, hj, Real.exp_add, mul_assoc]
  change daughterSquare f.1 (a + s.1) = rawSquare f.1 a * daughterSquare g.1 s.1
  unfold daughterSquare rawSquare
  rw [hd, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), ← Real.exp_nat_mul]

/-- The compensated square at the right endpoint, expressed in centered future coordinates. -/
theorem rawSquare_add_windowSquare_shift (f : DLoc) (a h : ℝ≥0) :
    rawSquare f.1 (a + h) + windowSquare f.1 a (a + h) =
      rawSquare f.1 a * (rawSquare (DLoc.shift a f).1 h +
        windowSquare (DLoc.shift a f).1 0 h) := by
  rw [windowSquare_shift, mul_add]
  congr 1
  unfold rawSquare
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  change _ = _ + 2 * (_ - _)
  ring

/-- The compensated square has mean one in the centered future as well as at the origin. -/
theorem lintegral_rawSquare_add_windowSquare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (T : ℝ≥0) :
    (∫⁻ ω, rawSquare (ξ ω) T + windowSquare (ξ ω) 0 T ∂μ) = 1 := by
  classical
  rw [← lintegral_compensated_sq hξ T]
  apply lintegral_congr
  intro ω
  apply congrArg (rawSquare (ξ ω) T + ·)
  unfold windowSquare
  apply tsum_congr
  intro s
  simp only [Set.mem_Ioc, s.2.1, true_and, daughterSquare, daughterMass]

private def pastPath (r : ℝ≥0) (f : DLoc) : DLoc := extendToDLoc r (DLoc.restrict r f)

private theorem pastPath_eval (r : ℝ≥0) (f : DLoc) (s : ℝ≥0) :
    (pastPath r f).1 s = f.1 (min s r) := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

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

private theorem measurable_pastPath (a : ℝ≥0) : Measurable (pastPath a) :=
  (measurable_extendToDLoc a).comp (DLoc.measurable_restrict a)

private theorem clock_pastPath (f : DLoc) (γ : ℝ) (a : ℝ≥0) :
    clock γ (pastPath a f).1 a = clock γ f.1 a := by
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hh : s.toNNReal ≤ a := by
    simpa using Real.toNNReal_le_toNNReal hs.2
  change ENNReal.ofReal (Real.exp (γ * (pastPath a f).1 s.toNNReal)) = _
  rw [pastPath_eval, min_eq_left hh]

private theorem lintegral_weighted_shift {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (a h : ℝ≥0)
    {w : DLoc → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, w (pastPath a (Z ω)) * (rawSquare (DLoc.shift a (Z ω)).1 h +
      windowSquare (DLoc.shift a (Z ω)).1 0 h) ∂μ) =
      ∫⁻ ω, w (pastPath a (Z ω)) ∂μ := by
  let := Xi.isProbabilityMeasure hξ
  have hp := (measurable_pastPath a).comp hZ
  have hq := (DLoc.measurable_shift_fixed a).comp hZ
  let c (f : DLoc) := rawSquare f.1 h + windowSquare f.1 0 h
  have hc : Measurable c := (measurable_rawSquare h).add (measurable_windowSquare 0 h)
  change (∫⁻ ω, (w ∘ pastPath a ∘ Z) ω * (c ∘ DLoc.shift a ∘ Z) ω ∂μ) = _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hw.comp hp).aemeasurable (hc.comp hq).aemeasurable
    ((indepFun_pastPath_shift hξ a).comp hw hc)]
  have he : (∫⁻ ω, (c ∘ DLoc.shift a ∘ Z) ω ∂μ) = 1 :=
    lintegral_rawSquare_add_windowSquare (isXi_shift hξ a) h
  rw [he, mul_one]
  rfl

/-- Passing from the current square to the next square and interval daughter mass preserves
the mean on the event that the Lamperti clock has not yet reached the observation time. -/
theorem lintegral_clock_gate {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (γ : ℝ) (t a h : ℝ≥0) :
    (∫⁻ ω, if clock γ (Z ω).1 a < (t : ℝ≥0∞) then
      rawSquare (Z ω).1 (a + h) + windowSquare (Z ω).1 a (a + h) else 0 ∂μ) =
      ∫⁻ ω, if clock γ (Z ω).1 a < (t : ℝ≥0∞) then rawSquare (Z ω).1 a else 0 ∂μ := by
  let w (f : DLoc) :=
    if clock γ f.1 a < (t : ℝ≥0∞) then rawSquare f.1 a else 0
  have hc : Measurable fun f : DLoc => clock γ f.1 a :=
    (CellMeasurable.measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval γ).comp
      (measurable_id.prodMk measurable_const)
  have hw : Measurable w :=
    (measurable_rawSquare a).ite (measurableSet_lt hc measurable_const) measurable_const
  have he (f : DLoc) : w (pastPath a f) = w f := by
    unfold w rawSquare
    rw [clock_pastPath, pastPath_eval, min_self]
  calc
    _ = ∫⁻ ω, w (pastPath a (Z ω)) * (rawSquare (DLoc.shift a (Z ω)).1 h +
        windowSquare (DLoc.shift a (Z ω)).1 0 h) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [he, rawSquare_add_windowSquare_shift]
      by_cases hh : clock γ (Z ω).1 a < (t : ℝ≥0∞) <;> simp [w, hh]
    _ = ∫⁻ ω, w (pastPath a (Z ω)) ∂μ := lintegral_weighted_shift hZ hξ a h hw
    _ = _ := lintegral_congr fun ω => he (Z ω)

end PlanarMapsGrowthFragmentations.FixedTime
