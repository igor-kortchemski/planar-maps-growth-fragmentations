/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19CareerEvents
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitLateTail
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# Late tails of deterministic peeling careers on the Boltzmann coupling
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node K4InverseSampling D61

/-- A coupled finite family of deterministic peeling careers with absorbing limits
has uniform late tails along a further subsequence of the original map samples. -/
theorem exists_subseq_mapCareer_uniform_late_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    {T : ℕ → Ω → Triangulation} (hT : ∀ n, MeasurePreserving (T n) μ (boltzmann (p n)))
    {x : Ω → Ulam → ℝ≥0 → ℝ} (F : Finset Ulam)
    (hpath : ∀ᵐ w ∂μ, ∀ u ∈ F, J1Tendsto
      (fun n => meshPath (twigRate (p n))
        (fun k => ((mapCareers A (T n w) u k).1 : ℝ) / p n)) (x w u) ∧
      ∃ V : ℝ≥0, ∀ t ≥ V, x w u t = 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂μ, ∀ u ∈ F,
      ∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
        |meshPath (twigRate (p (r n)))
          (fun k => ((mapCareers A (T (r n) w) u k).1 : ℝ) / p (r n)) t| ≤ δ := by
  let L (n : ℕ) (u : Ulam) (w : Ω) (k : ℕ) := (mapCareers A (T n w) u k).1
  let Y (n : ℕ) (u : Ulam) (w : Ω) := meshPath (twigRate (p n))
    (fun k => (L n u w k : ℝ) / p n)
  have hm (n : ℕ) (u : Ulam) :
      AEMeasurable (fun R k => (mapCareers A R u k).1) (boltzmann (p n)) := by
    refine AEMeasurable.of_eval fun k => ?_
    have he : Measurable (fun z : Ulam → ℕ → ℕ × ℕ => z u k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply u)
    exact he.fst.comp_aemeasurable (aemeasurable_mapCareers A hA (p n))
  have hL (n : ℕ) (u : Ulam) : AEMeasurable (L n u) μ :=
    (hm n u).comp_quasiMeasurePreserving (hT n).quasiMeasurePreserving
  have hone (r : ℕ → ℕ) (u : Ulam)
      (hx : ∀ᵐ w ∂μ, J1Tendsto (fun n => Y (r n) u w) (x w u) ∧
        ∃ V : ℝ≥0, ∀ t ≥ V, x w u t = 0) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ w ∂μ, ∀ δ > (0 : ℝ), ∃ V : ℝ≥0,
        ∀ᶠ n in atTop, ∀ t ≥ V, |Y (r (s n)) u w t| ≤ δ := by
    let W (n : ℕ) := (hL (r n) u).mk (L (r n) u)
    let Z (n : ℕ) (w : Ω) := meshPath (twigRate (p (r n)))
      (fun k => (W n w k : ℝ) / p (r n))
    have hW : ∀ᵐ w ∂μ, ∀ n, L (r n) u w = W n w :=
      ae_all_iff.mpr fun n => (hL (r n) u).ae_eq_mk
    have hz (n k : ℕ) : Measurable (fun w => Z n w k) := by
      exact (measurable_of_countable (fun j : ℕ => (j : ℝ) / p (r n))).comp
        ((measurable_pi_apply _).comp (hL (r n) u).measurable_mk)
    have hJ : ∀ᵐ w ∂μ, J1Tendsto (fun n => Z n w) (x w u) ∧
        ∃ V : ℝ≥0, ∀ t ≥ V, x w u t = 0 := by
      filter_upwards [hW, hx] with w hw hx
      simpa only [Y, hw] using hx
    have hbound (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) :
        μ {w | ∃ s t : ℝ≥0, s ≤ t ∧ Z n w s ≤ ε ∧ δ ≤ Z n w t} ≤
          ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
      let S := lowThenHigh ⌊ε * (p (r n) : ℝ)⌋₊ (δ * p (r n))
      let B := {R | (fun k => (mapCareers A R u k).1) ∈ S}
      have hB : NullMeasurableSet B (boltzmann (p (r n))) :=
        (hm (r n) u).nullMeasurableSet_preimage (measurableSet_lowThenHigh _ _)
      calc
        _ ≤ μ (T (r n) ⁻¹' B) := by
          apply measure_mono_ae
          filter_upwards [hW] with w hw
          rintro ⟨s, t, hst, hs, ht⟩
          simp only [Z, meshPath, ← hw n] at hs ht
          have hpn : (0 : ℝ) < p (r n) := by exact_mod_cast hp (r n)
          have hmul := mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ twigRate (p (r n)))
          exact ⟨_, _, Nat.floor_mono hmul,
            (Nat.le_floor_iff (mul_nonneg hε hpn.le)).mpr ((div_le_iff₀ hpn).mp hs),
            (le_div_iff₀ hpn).mp ht⟩
        _ = boltzmann (p (r n)) B := (hT (r n)).measure_preimage hB
        _ ≤ _ := measure_mapCareer_excursion_le A hA (hp (r n)) u hε hδ
    obtain ⟨s, hs, htail⟩ := exists_subseq_uniform_late_tail_of_cubic hz
      (ae_of_all _ fun w n t => by unfold Z meshPath; positivity) hJ hbound
    refine ⟨s, hs, ?_⟩
    filter_upwards [hW, htail] with w hw ht
    simpa only [Y, hw] using ht
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, ae_of_all _ (by simp)⟩
  | insert u F _ ih =>
    obtain ⟨r, hr, htail⟩ := ih (hpath.mono fun _ hw v hv => hw v (Finset.mem_insert_of_mem hv))
    have hx : ∀ᵐ w ∂μ, J1Tendsto (fun n => Y (r n) u w) (x w u) ∧
        ∃ V : ℝ≥0, ∀ t ≥ V, x w u t = 0 := by
      filter_upwards [hpath] with w hw
      obtain ⟨hj, ha⟩ := hw u (Finset.mem_insert_self _ _)
      exact ⟨hj.subseq hr, ha⟩
    obtain ⟨s, hs, hu⟩ := hone r u hx
    refine ⟨r ∘ s, hr.comp hs, ?_⟩
    filter_upwards [htail, hu] with w hw hu v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hu
    · intro δ hδ
      obtain ⟨V, hV⟩ := hw v hv δ hδ
      exact ⟨V, hs.tendsto_atTop.eventually hV⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
