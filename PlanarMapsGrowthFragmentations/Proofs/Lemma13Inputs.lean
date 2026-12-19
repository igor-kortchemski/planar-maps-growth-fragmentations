/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.Proposition9
public import PlanarMapsGrowthFragmentations.Results.LocallyLargestChain
public import PlanarMapsGrowthFragmentations.Paths.Entrance
public import PlanarMapsGrowthFragmentations.Paths.StoppedIntegral
public import PlanarMapsGrowthFragmentations.Limit.CellEntrance

/-!
# Inputs to the proof of Lemma 13

These propositions record the inputs from the perimeter convergence and first-entrance
arguments.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

universe u v

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- First lower entrance on the continuous time scale. -/
noncomputable def lowerEntrance (ε : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  entrance ε f fun t => t

/-- The stopped reciprocal integral in Lemma 13. -/
noncomputable def stoppedReciprocal (f : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(min (t : ℝ≥0∞) τ).toReal, 1 / f s.toNNReal

/-- A limit path crosses the threshold strictly, with a uniform gap on compacts before
the first entrance. -/
def StrictPassage (ε : ℝ) (f : ℝ≥0 → ℝ) : Prop :=
  let τ := lowerEntrance ε f
  τ ≠ ⊤ ∧ (∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → ∃ η : ℝ, 0 < η ∧ ∀ s ≤ t, ε + η ≤ f s) ∧
    ∀ t : ℝ≥0, τ < (t : ℝ≥0∞) → ∃ s ≤ t, f s < ε

/-- The strict passage conditions imply continuity of lower entrance under J₁ convergence. -/
theorem tendsto_lowerEntrance {ε : ℝ} {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hg : IsCadlag g) (hp : StrictPassage ε g) (hJ : J1Tendsto f g) :
    Tendsto (fun n => lowerEntrance ε (f n)) atTop (𝓝 (lowerEntrance ε g)) := by
  let s := (lowerEntrance ε g).toNNReal
  have hs : (s : ℝ≥0∞) = lowerEntrance ε g := ENNReal.coe_toNNReal hp.1
  rw [← hs]
  apply K11Entrance.tendsto_entrance hg hJ hs.symm
  constructor
  · intro δ hδ hδs
    have ht : (↑(s - δ) : ℝ≥0∞) < lowerEntrance ε g := by
      rw [← hs, ENNReal.coe_lt_coe]
      exact tsub_lt_self (hδ.trans hδs) hδ
    obtain ⟨η, hη, hgap⟩ := hp.2.1 (s - δ) ht
    apply (lt_add_of_pos_right ε hη).trans_le
    exact le_csInf ⟨g 0, 0, by simp, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact hgap t ht.2)
  · intro δ hδ
    have ht : lowerEntrance ε g < (↑(s + δ) : ℝ≥0∞) := by
      rw [← hs, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right s hδ
    obtain ⟨t, ht, hv⟩ := hp.2.2 (s + δ) ht
    exact (csInf_le (isBounded_image_of_isCadlag_of_isCompact hg isCompact_Icc).bddBelow
      ⟨t, ⟨by simp, ht⟩, rfl⟩).trans_lt hv

/-- The stopped integral at a finite extended entrance agrees with the real-stopped integral. -/
theorem stoppedReciprocal_of_finite (g : ℝ≥0 → ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (t : ℝ≥0) :
    stoppedReciprocal g τ t = K11StoppedIntegral.stoppedIntegral g τ.toNNReal t := by
  rw [stoppedReciprocal, K11StoppedIntegral.stoppedIntegral]
  congr 2
  rw [← ENNReal.coe_toNNReal hτ, ← ENNReal.coe_min, ENNReal.coe_toReal]
  simp [NNReal.coe_min]

/-- At a finite limiting entrance, the reciprocal integrals converge locally uniformly. -/
theorem tendstoUniformlyOn_stoppedReciprocal {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (hJ : J1Tendsto f g)
    (hfin : lowerEntrance ε g ≠ ⊤)
    (htime : Tendsto (fun n => lowerEntrance ε (f n)) atTop (𝓝 (lowerEntrance ε g)))
    (T : ℝ≥0) :
    TendstoUniformlyOn (fun n => stoppedReciprocal (f n) (lowerEntrance ε (f n)))
      (stoppedReciprocal g (lowerEntrance ε g)) atTop (Iic T) := by
  have before {q : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : t < (lowerEntrance ε q).toNNReal) :
      ε < q t := by
    by_contra! h
    have hle : lowerEntrance ε q ≤ (t : ℝ≥0∞) :=
      iInf_le_of_le t (iInf_le _ h)
    exact (not_le_of_gt ht) (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle)
  have hn := K11StoppedIntegral.tendstoUniformlyOn_stoppedIntegral hε hf hg hJ
    ((ENNReal.tendsto_toNNReal hfin).comp htime)
    (fun n _ ht => before (q := f n) ht) (fun _ ht => before ht) T
  rw [show stoppedReciprocal g (lowerEntrance ε g) =
    K11StoppedIntegral.stoppedIntegral g (lowerEntrance ε g).toNNReal from
    funext (stoppedReciprocal_of_finite g hfin)]
  refine hn.congr ?_
  have hfinite : ∀ᶠ n in atTop, lowerEntrance ε (f n) < ⊤ :=
    htime.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hfin))
  filter_upwards [hfinite] with n hn t _
  exact (stoppedReciprocal_of_finite (f n) hn.ne t).symm

/-- The time-changed cell limit has strict passage below each fixed threshold in `(0,1)`. -/
def LimitStrictPassage : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ≥0 → ℝ), IsXi ξ μ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᵐ ω ∂μ, StrictPassage ε (fun t => cellXTilde (ξ ω) (2 * tTri * t))

/-- The limiting cell has strict passage through each fixed interior threshold. -/
theorem limitStrictPassage : LimitStrictPassage.{v} := by
  intro Ω _ μ _ ξ hξ ε hε hε'
  have hc : 0 < 2 * tTri := mul_pos (by norm_num)
    (div_pos (NNReal.sqrt_pos.mpr (by norm_num))
      (mul_pos (by norm_num) (NNReal.sqrt_pos.mpr NNReal.pi_pos)))
  filter_upwards [K11CellEntrance.ae_cell_entranceRegular hξ hε hε' hc, hξ.cadlag,
    Xi.ae_tendsto_atBot hξ] with ω ⟨s, hs, hreg⟩ hcad hdecay
  let f := fun t => cellXTilde (ξ ω) (2 * tTri * t)
  change lowerEntrance ε f = (s : ℝ≥0∞) at hs
  change lowerEntrance ε f ≠ ⊤ ∧ _ ∧ _
  rw [hs]
  refine ⟨ENNReal.coe_ne_top, ?_, ?_⟩
  · intro t ht
    have hts : t < s := ENNReal.coe_lt_coe.mp ht
    let d := (s - t) / 2
    have hd : 0 < d := div_pos (tsub_pos_of_lt hts) (by norm_num)
    have hdt : d ≤ s - t := by dsimp [d]; exact half_le_self bot_le
    have htd : t ≤ s - d := by
      exact le_tsub_of_add_le_left (add_comm t d ▸ (le_tsub_iff_right hts.le).mp hdt)
    have hds : d < s := by
      calc
        d < s - t := by dsimp [d]; exact div_lt_self (tsub_pos_of_lt hts) (by norm_num)
        _ ≤ s := tsub_le_self
    let m := sInf (f '' Icc 0 (s - d))
    have hm : ε < m := hreg.before d hd hds
    refine ⟨(m - ε) / 2, by positivity, fun u hu => ?_⟩
    have hf : IsCadlag f := by
      have heq : f = LampertiPath.scaled (3 / 2) (ξ ω) 1 (2 * tTri) := by
        funext t
        simp [f, cellXTilde, LampertiPath.scaled]
      rw [heq]
      exact LampertiPath.isCadlag_scaled hcad hdecay zero_lt_one hc
    have hmu : m ≤ f u := csInf_le
      (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddBelow
      ⟨u, ⟨zero_le, hu.trans htd⟩, rfl⟩
    linarith
  · intro t ht
    have hst : s < t := ENNReal.coe_lt_coe.mp ht
    let d := t - s
    have hd : 0 < d := tsub_pos_of_lt hst
    have htd : s + d = t := add_tsub_cancel_of_le hst.le
    have hn : (f '' Icc 0 (s + d)).Nonempty := ⟨f 0, 0, by simp, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hlu⟩ := exists_lt_of_csInf_lt hn (hreg.after d hd)
    exact ⟨u, htd ▸ hu.2, hlu⟩

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
