/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Core
public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSuperTail

/-!
# Uniform tail estimates for the discrete cubic mass
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Lemma22Proof

/-- The discrete supremum of the cubic mass outside a block of twig labels. -/
noncomputable def discreteTail (A : PeelingAlgorithm) (p k : ℕ) (T : Triangulation) : ℝ≥0∞ :=
  ⨆ r, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)

/-- The bad-twig estimate and Lemma 21 give the iterated upper limit in Lemma 22. -/
theorem tendsto_limsup_discreteTail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => limsup (fun p =>
      boltzmann p {T | ENNReal.ofReal δ < discreteTail A p k T}) atTop) atTop (𝓝 0) := by
  have esc (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
      ∃ b : ℕ → ℝ≥0∞, (∀ k, 1 ≤ k → Tendsto
        (fun p => boltzmann p {T | ¬good A ε p T ⊆ ulamBlock k}) atTop (𝓝 (b k))) ∧
        Tendsto b atTop (𝓝 0) := by
    obtain ⟨l, hl, hlim⟩ := lemma21_of_inputs h A hA ε hε
    have hc := ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top
    refine ⟨fun k => 1 - l k, fun k hk =>
      ((hc.tendsto _).comp (hl k hk)).congr' ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
      let := boltzmannProbability p hp
      have ha := measure_add_measure_compl₀ (Lemma21Proof.nullMeasurable_stay_event h hA hε'
        (by omega : 0 < p) k)
      rw [measure_univ] at ha
      change 1 - boltzmann p {T | good A ε p T ⊆ ulamBlock k} =
        boltzmann p ({T | good A ε p T ⊆ ulamBlock k}ᶜ)
      rw [← ha, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    · simpa only [tsub_self, Function.comp_def] using (hc.tendsto (1 : ℝ≥0∞)).comp hlim
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  obtain ⟨b, hb, hba⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b < a := by
    obtain ⟨x, hx, hxa⟩ := exists_between ha
    refine ⟨x.toReal, ENNReal.toReal_pos hx.ne' (hxa.trans_le le_top).ne, ?_⟩
    rwa [ENNReal.ofReal_toReal (hxa.trans_le le_top).ne]
  let ε := min (1 / 2) (b * δ / 72)
  have hε : 0 < ε := by positivity
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : 18 * ε / δ ≤ b / 4 := by
    apply (div_le_iff₀ hδ).2
    have he : ε ≤ b * δ / 72 := min_le_right _ _
    linarith
  obtain ⟨c, hc, hclim⟩ := esc ε hε hε'
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hclim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hb)))] with k hk hck
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hba
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hc k hk).eventually (gt_mem_nhds hck)] with p hp he
  refine (BadTwigs.outside_block_tail_le hA k hp hε hε' hδ).trans ?_
  calc
    _ ≤ ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 4) :=
      add_le_add he.le (ENNReal.ofReal_le_ofReal hsmall)
    _ ≤ ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end PlanarMapsGrowthFragmentations.Lemma22Proof
