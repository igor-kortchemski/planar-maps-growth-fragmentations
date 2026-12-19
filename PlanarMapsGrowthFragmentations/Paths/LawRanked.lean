/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawMapping
public import PlanarMapsGrowthFragmentations.Paths.Ell3Measurable

/-!
# Convergence in law of ranked paths

Let `J` be countable and let `Y n`, `Z` be random families, indexed by `J`, of nonnegative càdlàg
paths, with `TendstoInLawFamily`. If the tails `∑_{j ∉ F} Y n j t ^ 3` are small in probability,
uniformly on compact time intervals and for `n` large, when `F` is large, then the ranked paths
converge in law in `Ell3Dec`.

* `ae_exists_cubeTail_le`, `aePath_ranked`: for one random family, tails that tend to zero in
  probability are almost surely small, and then the ranked path is almost surely càdlàg, with
  measurable evaluations.
* `TendstoInLawFamily.tendstoInLaw_ranked_of_isCadlag`: the truncation lemma, along any family `G k`
  of finite sets for which the errors vanish, with the ranked paths of `Y n` assumed càdlàg.
* `TendstoInLawFamily.tendstoInLaw_ranked`: the same with the càdlàg property deduced, for every
  `n`, from the tails of `Y n`.
* `TendstoInLawFamily.tendstoInLaw_ranked_of_summable`: the same for real tail sums, along all
  finite sets.

The tail `NodeB2.cubeTail F x` is `∑_{j ∉ F} x_j ^ 3` with values in `[0, ∞]`. The sets whose
probability is considered are not assumed to be measurable: the probabilities are outer measures.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

open NodeB2

/-! ## One random family -/

section Single

variable {J Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → J → ℝ≥0 → ℝ} {m : Filter κ}
  {G : κ → Finset J}

/-- If the tails outside `G k` tend to zero in probability, uniformly on compact time intervals,
then almost surely they are uniformly small on every compact time interval, outside some finite
set. -/
theorem ae_exists_cubeTail_le [m.NeBot]
    (htail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => P {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => X ω j t}) m (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ F : Finset J, ∀ t ≤ T,
      cubeTail F (fun j => X ω j t) ≤ ENNReal.ofReal ε := by
  have h (N K : ℕ) : ∀ᵐ ω ∂P, ∃ k, ∀ t ≤ (N : ℝ≥0),
      cubeTail (G k) (fun j => X ω j t) ≤ ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (htail N (1 / ((K : ℝ) + 1)) (by positivity)) fun k =>
      measure_mono fun ω hω => ?_) zero_le
    have h₁ := not_exists.1 hω k
    push Not at h₁
    exact h₁
  filter_upwards [ae_all_iff.2 fun N => ae_all_iff.2 (h N)] with ω hω T ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hω N K
  exact ⟨G k, fun t ht => (hk t (ht.trans hN)).trans (ENNReal.ofReal_le_ofReal hK.le)⟩

/-- The evaluations of a ranked path are measurable up to null sets. -/
theorem aemeasurable_ranked_eval [Countable J] (hX : ∀ j, AEPath P fun ω => X ω j) (t : ℝ≥0) :
    AEMeasurable (fun ω => ranked fun j => X ω j t) P :=
  aemeasurable_ranked (x := fun ω j => X ω j t) fun j => (hX j).1 t

/-- **Ranked paths are almost surely càdlàg**, with measurable evaluations, when the coordinates
are nonnegative and càdlàg and the tails tend to zero in probability, uniformly on compact time
intervals. -/
theorem aePath_ranked [Countable J] [m.NeBot] (hX : ∀ j, AEPath P fun ω => X ω j)
    (hpos : ∀ᵐ ω ∂P, ∀ j t, 0 ≤ X ω j t)
    (htail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => P {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => X ω j t}) m (𝓝 0)) :
    AEPath P fun ω t => ranked fun j => X ω j t := by
  refine ⟨aemeasurable_ranked_eval hX, ?_⟩
  filter_upwards [hpos, ae_all_iff.2 fun j => (hX j).2, ae_exists_cubeTail_le htail]
    with ω h₁ h₂ h₃
  exact isCadlag_ranked (X ω) h₁ h₂ h₃

/-- The distance of the ranked path to its truncation is controlled by the tail. -/
theorem measure_dist_ranked_le (hpos : ∀ᵐ ω ∂P, ∀ j t, 0 ≤ X ω j t) (F : Finset J) (T : ℝ≥0)
    {η : ℝ} (hη : 0 < η) :
    P {ω | ∃ t ≤ T, η < dist (ranked fun j : F => X ω j t) (ranked fun j => X ω j t)} ≤
      P {ω | ∃ t ≤ T, ENNReal.ofReal (η ^ 3) < cubeTail F fun j => X ω j t} := by
  refine measure_mono_ae ?_
  filter_upwards [hpos] with ω hω
  rintro ⟨t, ht, hlt⟩
  refine ⟨t, ht, lt_of_not_ge fun hle => hlt.not_ge ?_⟩
  have h := dist_ranked_indicator_cube_le_of_cubeTail_le F (fun j => X ω j t) (fun j => hω j t)
    (by positivity) hle
  rw [ranked_indicator F _ fun j => hω j t, dist_comm] at h
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hη.le h

/-- For almost surely summable cubes, the tails may be written with real sums. -/
theorem measure_cubeTail_eq (hpos : ∀ᵐ ω ∂P, ∀ j t, 0 ≤ X ω j t)
    (hsum : ∀ᵐ ω ∂P, ∀ t, Summable fun j => X ω j t ^ 3) (F : Finset J) (T : ℝ≥0) {η : ℝ}
    (hη : 0 < η) :
    P {ω | ∃ t ≤ T, ENNReal.ofReal η < cubeTail F fun j => X ω j t} =
      P {ω | ∃ t ≤ T, η < ∑' j : {j // j ∉ F}, X ω j t ^ 3} := by
  refine measure_congr ?_
  filter_upwards [hpos, hsum] with ω h₁ h₂
  refine propext (exists_congr fun t => and_congr_right fun _ => ?_)
  rw [cubeTail_eq_ofReal F _ (fun j => h₁ j t) (h₂ t),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le]

end Single

/-! ## Convergence in law -/

section Ranked

variable {J M ι κ : Type*} [Countable J] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → J → ℝ≥0 → ℝ} {S : ∀ n, Ω n → J → M} {Z : Ω' → J → ℝ≥0 → ℝ} {R : Ω' → J → M}
  {m : Filter κ} [m.NeBot] {G : κ → Finset J}

/-- **Truncation and ranking.** Let the families `Y n` of nonnegative paths converge in law to `Z`,
on every finite set of indices. Let `G k` be finite sets outside which the sums of the cubes of
`Y n` (for `n` large) and of `Z` are small in probability, uniformly on compact time intervals, when
`k` tends to infinity. If the ranked paths of every `Y n` are almost surely càdlàg, then they
converge in law to the ranked path of `Z`, in `ℓ³↓`. -/
theorem TendstoInLawFamily.tendstoInLaw_ranked_of_isCadlag (h : TendstoInLawFamily l μ Y S ν Z R)
    (hYpos : ∀ n, ∀ᵐ ω ∂μ n, ∀ j t, 0 ≤ Y n ω j t) (hZpos : ∀ᵐ ω ∂ν, ∀ j t, 0 ≤ Z ω j t)
    (hYtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => limsup (fun n => μ n {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => Y n ω j t}) l) m (𝓝 0))
    (hZtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => ν {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => Z ω j t}) m (𝓝 0))
    (hYcadlag : ∀ n, ∀ᵐ ω ∂μ n, IsCadlag fun t => ranked fun j => Y n ω j t) :
    TendstoInLaw l μ (fun n ω t => ranked fun j => Y n ω j t) ν
      fun ω t => ranked fun j => Z ω j t := by
  have hY (n : ι) (j : J) : AEPath (μ n) fun ω => Y n ω j := (h.coord j).aePath n
  have hZ (j : J) : AEPath ν fun ω => Z ω j := (h.coord j).aePath_limit
  refine tendstoInLawJoint_of_approx (m := m)
    (Y' := fun k n ω t => ranked fun j : G k => Y n ω j t)
    (S' := fun _ _ _ => ()) (Z' := fun k ω t => ranked fun j : G k => Z ω j t)
    (R' := fun _ _ => ()) (fun n => ⟨aemeasurable_ranked_eval (hY n), hYcadlag n⟩)
    (fun _ => aemeasurable_const) (aePath_ranked hZ hZpos hZtail) aemeasurable_const
    (fun k => (h (G k)).tendstoInLaw.postcomp lipschitzWith_ranked.continuous)
    (fun T η hη => ?_) (fun η hη => ?_) (fun T η hη => ?_) fun η hη => ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hYtail T (η ^ 3) (by positivity)) (fun _ => zero_le) fun k => ?_
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      measure_dist_ranked_le (hYpos n) (G k) T hη)
  · have h₀ : limsup (fun _ : ι => (0 : ℝ≥0∞)) l = 0 := limsup_const_bot
    simp [hη.not_gt, h₀]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hZtail T (η ^ 3) (by positivity)) (fun _ => zero_le) fun k =>
        measure_dist_ranked_le hZpos (G k) T hη
  · simp [hη.not_gt]

/-- **Truncation and ranking**, when for every fixed `n` the tails of `Y n` tend to zero in
probability: then the ranked paths of `Y n` are almost surely càdlàg. -/
theorem TendstoInLawFamily.tendstoInLaw_ranked (h : TendstoInLawFamily l μ Y S ν Z R)
    (hYpos : ∀ n, ∀ᵐ ω ∂μ n, ∀ j t, 0 ≤ Y n ω j t) (hZpos : ∀ᵐ ω ∂ν, ∀ j t, 0 ≤ Z ω j t)
    (hYtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => limsup (fun n => μ n {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => Y n ω j t}) l) m (𝓝 0))
    (hYtail' : ∀ (n : ι) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => μ n {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => Y n ω j t}) m (𝓝 0))
    (hZtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => ν {ω | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (G k) fun j => Z ω j t}) m (𝓝 0)) :
    TendstoInLaw l μ (fun n ω t => ranked fun j => Y n ω j t) ν
      fun ω t => ranked fun j => Z ω j t :=
  h.tendstoInLaw_ranked_of_isCadlag hYpos hZpos hYtail hZtail fun n =>
    (aePath_ranked (fun j => (h.coord j).aePath n) (hYpos n) (hYtail' n)).2

/-- **Truncation and ranking**, with real tail sums along all finite sets: if almost surely the
cubes are summable at all times, and
`lim_F limsup_n μ_n(∃ t ≤ T, ∑_{j ∉ F} Y n j t ^ 3 > η) = 0` for all `T` and `η`, and the same for
each `Y n` and for `Z`, then the ranked paths converge in law. -/
theorem TendstoInLawFamily.tendstoInLaw_ranked_of_summable (h : TendstoInLawFamily l μ Y S ν Z R)
    (hYpos : ∀ n, ∀ᵐ ω ∂μ n, ∀ j t, 0 ≤ Y n ω j t) (hZpos : ∀ᵐ ω ∂ν, ∀ j t, 0 ≤ Z ω j t)
    (hYsum : ∀ n, ∀ᵐ ω ∂μ n, ∀ t, Summable fun j => Y n ω j t ^ 3)
    (hZsum : ∀ᵐ ω ∂ν, ∀ t, Summable fun j => Z ω j t ^ 3)
    (hYtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun F : Finset J => limsup (fun n =>
      μ n {ω | ∃ t ≤ T, η < ∑' j : {j // j ∉ F}, Y n ω j t ^ 3}) l) atTop (𝓝 0))
    (hYtail' : ∀ (n : ι) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun F : Finset J =>
      μ n {ω | ∃ t ≤ T, η < ∑' j : {j // j ∉ F}, Y n ω j t ^ 3}) atTop (𝓝 0))
    (hZtail : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun F : Finset J =>
      ν {ω | ∃ t ≤ T, η < ∑' j : {j // j ∉ F}, Z ω j t ^ 3}) atTop (𝓝 0)) :
    TendstoInLaw l μ (fun n ω t => ranked fun j => Y n ω j t) ν
      fun ω t => ranked fun j => Z ω j t := by
  classical
  refine h.tendstoInLaw_ranked (m := atTop) (G := fun F => F) hYpos hZpos (fun T η hη => ?_)
    (fun n T η hη => ?_) fun T η hη => ?_
  · simpa only [measure_cubeTail_eq (hYpos _) (hYsum _) _ T hη] using hYtail T η hη
  · simpa only [measure_cubeTail_eq (hYpos n) (hYsum n) _ T hη] using hYtail' n T η hη
  · simpa only [measure_cubeTail_eq hZpos hZsum _ T hη] using hZtail T η hη

end Ranked

end PlanarMapsGrowthFragmentations
