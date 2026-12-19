/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRoundWitness

/-!
# Uniform probability of a volume certificate from a certified restart
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- Fixed scale-independent choices of budgets for a complete trial. -/
structure RoundParameters where
  growthPeels : ℕ
  growthLayers : ℕ
  displacement : ℕ
  searchTime : ℝ
  searchLayers : ℕ
  fillingLayers : ℝ

/-- The restarted policy's local depth and continuing-peel budgets. -/
noncomputable def RoundParameters.limits (r : RoundParameters) (s barrier : ℕ) : TrialLimits :=
  ⟨s, 16 * s ^ 2, r.growthPeels * s ^ 3, ⌈r.searchTime * (s : ℝ) ^ 3⌉₊,
    r.growthLayers * s, r.growthLayers * s + 1 + r.searchLayers * s, barrier⟩

/-- From a singleton restart with the indicated perimeter margins, a complete
round certifies volume with a probability bounded below uniformly in the scale
and the preceding explored history. -/
theorem boltzmann_roundWitness_of_restart :
    ∃ r : RoundParameters, ∃ ε : ℝ,
      0 < r.growthPeels ∧ 0 < r.growthLayers ∧ 0 < r.searchTime ∧
      0 < r.searchLayers ∧ 0 < r.fillingLayers ∧ 0 < ε ∧
      ∀ {s barrier : ℕ}, 1 ≤ s → 3 ≤ barrier →
      ∀ (T : Triangulation) [Finite T.Dart] (i total rounds base n radius : ℕ),
      let limits := r.limits s barrier
      let P := repeatedTrialPolicy limits i total
      let S := {U | P.SameHistory T U n}
      i < T.perimeter → barrier ≤ T.perimeter → 0 < rounds →
      (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
      base + limits.searchDepth + ⌈r.fillingLayers * (s : ℝ)⌉₊ ≤ radius →
      ∀ x : IntervalState,
        x.depth = base →
        RefinesTrial limits rounds base ⟨x, .grow 0⟩ (P.run T n).2 →
        ((P.run T n).1.holes.map List.length)[x.hole]? = some x.labels.length →
        EncodesInterval x.labels [false] →
        (16 + 5 * r.displacement + 2) * s ^ 2 ≤ x.labels.length →
        barrier + (r.displacement + 1) * s ^ 2 ≤ x.labels.length →
        boltzmann T.perimeter S * ENNReal.ofReal ε ≤
          boltzmann T.perimeter (S ∩ roundWitness limits T.perimeter i total rounds radius) := by
  obtain ⟨K, J, M, hK, hJ, hM, hgrowth⟩ := phaseOne_scaled_probability
  obtain ⟨c, hc, hphase₁⟩ := boltzmann_repeated_growth_cylinders
  obtain ⟨a, η, ha, hη, hphase₂⟩ := boltzmann_repeated_search_cylinders
  obtain ⟨A, δ, hA, hδ, hfill⟩ := boltzmann_repeated_mark_witness
  let Q := ⌈a⌉₊ + 1
  let r : RoundParameters := ⟨K, J, M, a, Q, A⟩
  let ε₁ := ENNReal.ofReal c * (1 / 2 : ℝ≥0∞)
  let ε₂ := ENNReal.ofReal η * ENNReal.ofReal δ
  refine ⟨r, c / 2 * (η * δ), hK, hJ, ha, Nat.succ_pos _, hA, by positivity, ?_⟩
  intro s b hs hb T _ i total rounds base n radius limits P S hi hstart hr hsteps hrad
    x hx hR hper hxenc hlarge hmargin
  let B := limits.atDepth base
  let W := roundWitness limits T.perimeter i total rounds radius
  let N := K * s ^ 3
  let shift := (M : ℝ) * (s : ℝ) ^ 2
  let W₁ := phaseOneLeaves B x N shift
  let C₁ := cycleCylinderUnion P T n x.labels.length W₁
  have hMs : 0 < shift := by dsimp [shift]; positivity
  have hss : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast Nat.one_le_pow 2 s hs
  have hlarge' : (limits.target : ℝ) + 5 * shift + 1 < x.labels.length := by
    have hh : (((16 + 5 * M + 2) * s ^ 2 : ℕ) : ℝ) ≤ x.labels.length := by exact_mod_cast hlarge
    push_cast at hh
    change ((16 * s ^ 2 : ℕ) : ℝ) + 5 * ((M : ℝ) * (s : ℝ) ^ 2) + 1 < _
    push_cast
    nlinarith
  have hmargin' : (b : ℝ) + ((M : ℝ) + 1) * (s : ℝ) ^ 2 ≤ x.labels.length := by
    exact_mod_cast hmargin
  have hb' : (limits.barrier : ℝ) ≤ x.labels.length - shift := by
    change (b : ℝ) ≤ _
    dsimp only [shift]
    nlinarith
  have hd : x.depth + J * s ≤ B.growthDepth := by rw [hx]; exact le_rfl
  by_cases hS : boltzmann T.perimeter S = 0
  · rw [hS, zero_mul]
    exact zero_le
  have hC₁ : boltzmann T.perimeter S * ε₁ ≤ boltzmann T.perimeter C₁ := by
    have h₁ := hphase₁ limits i total rounds base T (n := n) (N := N) (J := J * s)
      hr hR hper hxenc hMs hlarge' hb' le_rfl hd hsteps hS
    exact (show _ ≤ boltzmann T.perimeter S * ENNReal.ofReal c *
        (idealTraceLaw N).toMeasure (phaseOneGood limits.target N (J * s) shift x) by
      rw [← mul_assoc]
      gcongr
      exact hgrowth hs x).trans h₁
  have hW : NullMeasurableSet W (boltzmann T.perimeter) :=
    (measurableSet_roundWitness ..).nullMeasurableSet
  have hcompose₁ : boltzmann T.perimeter C₁ * ε₂ ≤ boltzmann T.perimeter (C₁ ∩ W) := by
    apply cycleCylinderUnion_inter_lower P T hsteps
      (fun u hu => hu.1.cycle_trace (by omega) hxenc)
      (fun _ hu _ hv hpre => PhaseOneReady.prefix_eq hu.1 hv.1 hpre) hW
    intro u hu D
    by_cases hD : boltzmann T.perimeter D = 0
    · rw [hD, zero_mul]
      exact zero_le
    obtain ⟨U, hF, hL, hU, hobs, hUsteps, hDu⟩ := exists_cycleCylinder_reference P T hsteps hD
    let := hF
    let j := n + (cycleEvents x.labels.length u).length
    have hconf := P.sameHistory_config hsteps hU
    have hRU : RefinesTrial limits rounds base ⟨x, .grow 0⟩ (P.run U n).2 :=
      hconf.1 ▸ hR
    have hperU : ((P.run U n).1.holes.map List.length)[x.hole]? = some x.labels.length := by
      rwa [← hconf.2]
    have hne : u ≠ [] := by
      intro he
      have hh := hu.1
      rw [he] at hh
      change 16 * s ^ 2 ≤ 1 at hh
      have hsc := Nat.one_le_pow 2 s hs
      omega
    obtain ⟨y, f, hy, hq, hylen, htarget, hyenc, hhigh, hydepth⟩ :=
      repeated_growth_endpoint hr hRU hperU hxenc hu.1 hne hobs
    have hactive : 8 * s ^ 2 ≤ y.labels.countP Label.active := by
      rw [hyenc.active_count, List.length_replicate]
      change 16 * s ^ 2 ≤ f.length at htarget
      omega
    have hyp : 8 * s ^ 2 ≤ y.labels.length :=
      hactive.trans List.countP_le_length
    have hybar : b + s ^ 2 ≤ y.labels.length := by
      have hh := hu.2.2.2
      rw [← hylen] at hh
      exact_mod_cast (show (b : ℝ) + (s : ℝ) ^ 2 ≤ y.labels.length by
        dsimp only [shift] at hh
        nlinarith [hmargin'])
    let N₂ := ⌈a * (s : ℝ) ^ 3⌉₊
    have hn₂ : N₂ ≤ Q * s ^ 3 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right ((Nat.le_ceil a).trans
        (by exact_mod_cast Nat.le_succ (⌈a⌉₊))) (by positivity)
    have hclock : 4 * limits.scale ^ 2 * y.depth + y.labels.count .high + N₂ ≤
        4 * limits.scale ^ 2 * B.searchDepth := by
      rw [hhigh, Nat.add_zero]
      have hcap : B.searchDepth = base + limits.growthDepth + 1 + Q * s := by
        change base + (J * s + 1 + Q * s) = _
        change base + (J * s + 1 + Q * s) = base + J * s + 1 + Q * s
        omega
      rw [hcap, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hydepth)
        (hn₂.trans (by change Q * s ^ 3 ≤ 4 * s ^ 2 * (Q * s); nlinarith))
    have hlow : false ∈ List.replicate f.length false := by
      have hsc := Nat.one_le_pow 2 s hs
      change 16 * s ^ 2 ≤ f.length at htarget
      simp [show f.length ≠ 0 by omega]
    have hS' : boltzmann U.perimeter {V | P.SameHistory U V j} ≠ 0 := by
      rw [hL, ← hDu]
      exact hD
    have h₂ := hphase₂ limits i total rounds base U (n := j) hr (Or.inl hy) hq hs hyp hybar
      hyenc hlow hactive hclock le_rfl hUsteps hS'
    let W₂ := phaseTwoLeaves B y N₂
    let C₂ := cycleCylinderUnion P U j y.labels.length W₂
    have hW' : NullMeasurableSet W (boltzmann U.perimeter) := hL.symm ▸ hW
    have hcompose₂ : boltzmann U.perimeter C₂ * ENNReal.ofReal δ ≤
        boltzmann U.perimeter (C₂ ∩ W) := by
      apply cycleCylinderUnion_inter_lower P U hUsteps (fun _ hv => hv.1.cycle_trace)
        (fun _ hv _ hv' hpre => PhaseTwoReady.prefix_eq hv.1 hv'.1 hpre) hW'
      intro v hv D₂
      by_cases hD₂ : boltzmann U.perimeter D₂ = 0
      · rw [hD₂, zero_mul]
        exact zero_le
      obtain ⟨V, hVF, hVL, hUV, hobs₂, hVsteps, hDV⟩ :=
        exists_cycleCylinder_reference P U hUsteps hD₂
      let := hVF
      have hconf₂ := P.sameHistory_config hUsteps hUV
      have hqV : ((P.run V j).1.holes.map List.length)[y.hole]? = some y.labels.length := by
        rwa [← hconf₂.2]
      have hyV : (P.run V j).2 = embedTrial rounds base ⟨y, .search 0⟩ :=
        hconf₂.1 ▸ hy
      obtain ⟨k, side, t, pos, a', d, hk, hmarkMem, htry, hdepth, hchoose, hpos, hmark⟩ :=
        repeated_search_mark_at_step hr (Or.inl hyV) hqV hv.1 hobs₂
      have hVsteps' (l : ℕ) (hl : l < k + 1) :
          (P.selected (P.run V l).1 (P.run V l).2).isSome := hVsteps l (hk ▸ hl)
      change base + limits.searchDepth + ⌈A * (s : ℝ)⌉₊ ≤ radius at hrad
      have hd' : t.contour.depth + 1 + ⌈A * (s : ℝ)⌉₊ ≤ radius := by omega
      have hEq : V.perimeter = T.perimeter := hVL.trans hL
      have hmass := hfill hb hs V (hEq.symm ▸ hi) (hEq.symm ▸ hstart) hr
        (congrArg RepeatedTrialState.rounds htry) (congrArg RepeatedTrialState.base htry)
        hVsteps' (congrArg RepeatedTrialState.current htry) hchoose hpos hmark hd'
      have hDV' : D₂ = {V' | P.SameHistory V V' (k + 1)} := by
        rw [hk]
        exact hDV
      dsimp only at hmass
      rw [hVL, ← hDV'] at hmass
      rw [hL] at hmass ⊢
      exact hmass
    have hDu' : D = {V | P.SameHistory U V j} := hDu
    have hstep : boltzmann U.perimeter D * ENNReal.ofReal η ≤ boltzmann U.perimeter C₂ := by
      rw [hDu']
      exact h₂
    have hstep' : boltzmann U.perimeter D * ENNReal.ofReal η * ENNReal.ofReal δ ≤
        boltzmann U.perimeter C₂ * ENNReal.ofReal δ := by gcongr
    have hsub₂ : C₂ ∩ W ⊆ D ∩ W := by
      rw [hDu']
      exact fun _ h => ⟨h.1.1, h.2⟩
    rw [← mul_assoc, ← hL]
    exact (hstep'.trans hcompose₂).trans (measure_mono hsub₂)
  have hsub : C₁ ∩ W ⊆ S ∩ W := fun _ h => ⟨h.1.1, h.2⟩
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hη.le,
    show ENNReal.ofReal (c / 2) = ε₁ by
      unfold ε₁
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num [div_eq_mul_inv]]
  rw [show ENNReal.ofReal η * ENNReal.ofReal δ = ε₂ from rfl, ← mul_assoc]
  have hh : boltzmann T.perimeter S * ε₁ * ε₂ ≤ boltzmann T.perimeter C₁ * ε₂ := by gcongr
  exact (hh.trans hcompose₁).trans (measure_mono hsub)

end LemmaF
end PlanarMapsGrowthFragmentations
