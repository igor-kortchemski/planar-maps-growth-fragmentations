/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockPostcomp
public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.Continuous

/-!
# Reparametrizations fixing the large jumps

A sequence of near-identity time changes fixing every jump above `ε` moves a càdlàg path by
less than any `δ > ε`, eventually and uniformly. The proof takes time-convergent subsequences
and classifies their limiting values by left limits or right values.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

private lemma value_leftLim_or_value {Z : BGW.Skorokhod.D 1 ℝ}
    {u : ℕ → unitInterval} {s : unitInterval} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q)) :
    q = Function.leftLim Z s ∨ q = Z s := by
  by_cases hleft : ∃ᶠ n in atTop, u n < s
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hleft
    apply Or.inl
    apply tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    have ht : Tendsto (u ∘ φ) atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    simpa only [Function.comp_def] using
      (BGW.Skorokhod.isCadlag Z).tendsto_nhdsLT_leftLim s |>.comp ht
  by_cases hright : ∃ᶠ n in atTop, s < u n
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hright
    apply Or.inr
    apply tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    have ht : Tendsto (u ∘ φ) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    simpa only [Function.comp_def] using
      (BGW.Skorokhod.isCadlag Z).isRightContinuous s |>.tendsto.comp ht
  apply Or.inr
  have hge : ∀ᶠ n in atTop, s ≤ u n := by simpa only [not_frequently, not_lt] using hleft
  have hle : ∀ᶠ n in atTop, u n ≤ s := by simpa only [not_frequently, not_lt] using hright
  have heq : ∀ᶠ n in atTop, u n = s := hge.and hle |>.mono fun n hn => le_antisymm hn.2 hn.1
  have hlim : Tendsto (fun n => Z (u n)) atTop (𝓝 (Z s)) :=
    tendsto_const_nhds.congr' (heq.mono fun n hn => by
      change Z s = Z (u n)
      rw [hn])
  exact tendsto_nhds_unique hq hlim

private lemma eventually_lt_of_ne_value {Z : BGW.Skorokhod.D 1 ℝ}
    {u : ℕ → unitInterval} {s : unitInterval} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q)) (hne : q ≠ Z s) :
    ∀ᶠ n in atTop, u n < s := by
  by_contra! hf
  by_cases hright : ∃ᶠ n in atTop, s < u n
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hright
    have ht : Tendsto (u ∘ φ) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
      (by simpa only [Function.comp_def] using
        (BGW.Skorokhod.isCadlag Z).isRightContinuous s |>.tendsto.comp ht))
  have hle : ∀ᶠ n in atTop, u n ≤ s := by simpa only [not_frequently, not_lt] using hright
  have heq : ∃ᶠ n in atTop, u n = s := (hf.and_eventually hle).mono fun n hn =>
    le_antisymm hn.2 hn.1
  obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop heq
  have hlim : Tendsto (fun n => Z (u (φ n))) atTop (𝓝 (Z s)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      change Z s = Z (u (φ n))
      rw [hside n])
  exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop) hlim)

private lemma not_frequently_lt_of_ne_leftLim {Z : BGW.Skorokhod.D 1 ℝ}
    {u : ℕ → unitInterval} {s : unitInterval} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q))
    (hne : q ≠ Function.leftLim Z s) : ¬ ∃ᶠ n in atTop, u n < s := by
  intro hleft
  obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hleft
  have ht : Tendsto (u ∘ φ) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
  exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    ((BGW.Skorokhod.isCadlag Z).tendsto_nhdsLT_leftLim s |>.comp ht))

private lemma tendsto_timeChange_apply {σ : ℕ → BGW.Skorokhod.TimeChange 1}
    (hσ : Tendsto (fun n => ⨆ t : unitInterval, |((σ n t : ℝ) - (t : ℝ))|)
      atTop (𝓝 0))
    {u : ℕ → unitInterval} {s : unitInterval} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => σ n (u n)) atTop (𝓝 s) := by
  have habs : Tendsto (fun n => |((σ n (u n) : ℝ) - (u n : ℝ))|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hσ
    exact le_ciSup (BGW.Skorokhod.bddAbove_displacement zero_le_one (σ n)) (u n)
  have hdiff : Tendsto (fun n => ((σ n (u n) : ℝ) - (u n : ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact habs
  apply tendsto_subtype_rng.mpr
  have hsum := hdiff.add (tendsto_subtype_rng.mp hu)
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Near-identity time changes fixing every jump larger than `ε` move a real càdlàg path
by less than every `δ > ε`, eventually and uniformly in time. -/
theorem eventually_dist_comp_lt_of_fixed_large_jumps {ε : ℝ} (hε : 0 < ε)
    {Z : BGW.Skorokhod.D 1 ℝ} {σ : ℕ → BGW.Skorokhod.TimeChange 1}
    (hσ : Tendsto (fun n => ⨆ t : unitInterval, |((σ n t : ℝ) - (t : ℝ))|)
      atTop (𝓝 0))
    (hfix : ∀ t : unitInterval, ε < |BGW.Skorokhod.pathJump Z t| → ∀ n, σ n t = t)
    {δ : ℝ} (hδ : ε < δ) : ∀ᶠ n in atTop, ∀ t : unitInterval,
      |Z (σ n t) - Z t| < δ := by
  by_contra! hbad
  obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop hbad
  choose a hbadEval using hbadφ
  obtain ⟨s, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq
    (fun n => Set.mem_univ (a n))
  let b : ℕ → unitInterval := fun n => σ (φ (ψ n)) (a (ψ n))
  have hb : Tendsto b atTop (𝓝 s) := tendsto_timeChange_apply
    (hσ.comp (hφ.comp hψ).tendsto_atTop) ha
  have hK := isCompact_closure_range_D Z
  obtain ⟨q₁, -, χ, hχ, hq₁⟩ := hK.isSeqCompact
    (fun n => subset_closure ⟨a (ψ n), rfl⟩)
  obtain ⟨q₂, -, ξ, hξ, hq₂⟩ := hK.isSeqCompact
    (fun n => subset_closure ⟨b (χ n), rfl⟩)
  let A : ℕ → unitInterval := fun n => a (ψ (χ (ξ n)))
  let B : ℕ → unitInterval := fun n => b (χ (ξ n))
  have hA : Tendsto A atTop (𝓝 s) := ha.comp (hχ.comp hξ).tendsto_atTop
  have hB : Tendsto B atTop (𝓝 s) := hb.comp (hχ.comp hξ).tendsto_atTop
  have hQA : Tendsto (fun n => Z (A n)) atTop (𝓝 q₁) := hq₁.comp hξ.tendsto_atTop
  have hQB : Tendsto (fun n => Z (B n)) atTop (𝓝 q₂) := hq₂
  have hq₁' := value_leftLim_or_value hA hQA
  have hq₂' := value_leftLim_or_value hB hQB
  have hbad' (n : ℕ) : δ ≤ |Z (B n) - Z (A n)| := hbadEval (ψ (χ (ξ n)))
  have hdiff : Tendsto (fun n => |Z (B n) - Z (A n)|) atTop (𝓝 |q₂ - q₁|) :=
    (hQB.sub hQA).abs
  have hbound : δ ≤ |q₂ - q₁| := ge_of_tendsto hdiff (Eventually.of_forall hbad')
  by_cases hne : q₁ = q₂
  · rw [← hne] at hbound
    simp only [sub_self, abs_zero] at hbound
    linarith
  rcases hq₁' with hq1 | hq1 <;> rcases hq₂' with hq2 | hq2
  · exact hne (hq1.trans hq2.symm)
  · have hq1v : q₁ ≠ Z s := fun hv => hne (hv.trans hq2.symm)
    have hq2l : q₂ ≠ Function.leftLim Z s :=
      fun hl => hne (hq1.trans hl.symm)
    have hjump : ε < |BGW.Skorokhod.pathJump Z s| := by
      rw [hq1, hq2] at hbound
      have hbound' : δ ≤ |Z s - Function.leftLim Z s| := by
        simpa only [BGW.Skorokhod.pathJump] using hbound
      exact hδ.trans_le hbound' 
    have hleftA := eventually_lt_of_ne_value hA hQA hq1v
    have hnotleftB := not_frequently_lt_of_ne_leftLim hB hQB hq2l
    apply hnotleftB
    apply hleftA.frequently.mono
    intro n hn
    change σ (φ (ψ (χ (ξ n)))) (A n) < s
    calc
      _ < σ (φ (ψ (χ (ξ n)))) s := (σ _).strictMono hn
      _ = s := hfix s hjump _
  · have hq2v : q₂ ≠ Z s := fun hv => hne (hq1.trans hv.symm)
    have hq1l : q₁ ≠ Function.leftLim Z s :=
      fun hl => hne (hl.trans hq2.symm)
    have hjump : ε < |BGW.Skorokhod.pathJump Z s| := by
      rw [hq1, hq2, abs_sub_comm] at hbound
      have hbound' : δ ≤ |Z s - Function.leftLim Z s| := by
        simpa only [BGW.Skorokhod.pathJump] using hbound
      exact hδ.trans_le hbound' 
    have hleftB := eventually_lt_of_ne_value hB hQB hq2v
    have hnotleftA := not_frequently_lt_of_ne_leftLim hA hQA hq1l
    apply hnotleftA
    apply hleftB.frequently.mono
    intro n hn
    by_contra! hnot
    have hnle : s ≤ B n := by
      change s ≤ σ (φ (ψ (χ (ξ n)))) (A n)
      calc
        s = σ (φ (ψ (χ (ξ n)))) s := (hfix s hjump _).symm
        _ ≤ σ (φ (ψ (χ (ξ n)))) (A n) := (σ _).monotone hnot
    exact (not_le_of_gt hn) hnle
  · exact hne (hq1.trans hq2.symm)

end PlanarMapsGrowthFragmentations.K4Clocks
