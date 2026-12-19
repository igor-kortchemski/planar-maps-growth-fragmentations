/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTerminalFailure
public import PlanarMapsGrowthFragmentations.StageB.LemmaFReservoirTail

/-!
# Lemma F from the repeated trial and its terminal certificate
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

private theorem checkpoint_start_state {limits : TrialLimits} {T : Triangulation}
    {i total R m j n : ℕ} (hbar : 3 ≤ limits.barrier) (hstart : limits.barrier ≤ T.perimeter)
    (hi : i < T.perimeter) (hbarrier : limits.barrier ≤ m) (hj : j < total)
    (hsteps : 0 < limits.growthSteps) (hdepth : 0 < limits.growthDepth)
    (hc : TrialCheckpoint limits i total R m T j n) :
    let P := repeatedTrialPolicy limits i total
    ∃ x : IntervalState,
      x.depth ≤ j * limits.depthBudget ∧ m < x.labels.length ∧
      RefinesTrial limits (total - j) x.depth ⟨x, .grow 0⟩ (P.run T n).2 ∧
      ((P.run T n).1.holes.map List.length)[x.hole]? = some x.labels.length ∧
      EncodesInterval x.labels [false] := by
  let P := repeatedTrialPolicy limits i total
  let d := T.boundary[i]'(by simpa only [length_boundary] using hi)
  have hd : T.boundary[i]? = some d := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  have hp := hc.2.1 n le_rfl
  rcases hc.2.2.2 with ⟨rfl, rfl⟩ | ⟨_, _, hround, hstop⟩
  · let t := (twoPhasePolicy limits i).initial T.perimeter
    have hlen : t.contour.labels.length = T.perimeter := by simp [t, twoPhasePolicy]
    refine ⟨t.contour, Nat.zero_le _, hp, Or.inl ?_, ?_, singleton_encoding hi⟩
    · simp [Policy.run, repeatedTrialPolicy, embedTrial, t, twoPhasePolicy, beginFilling]
    · have hholes : (WithHoles.start T.toRootedMap).holes = [T.boundary] := rfl
      simp [Policy.run, t, twoPhasePolicy, hholes, length_boundary]
  · have hr' : 1 < (P.run T n).2.rounds := by
      change (P.run T n).2.rounds = total + 1 - j at hround
      omega
    obtain ⟨x, hx, hlen, hper, he, _, _⟩ := checkpoint_restart hbar hstart hd hsteps hdepth
      hstop hr' (hbarrier.trans hp.le)
    have hR : (P.run T n).2.resume limits = embedTrial (total - j) x.depth ⟨x, .grow 0⟩ := by
      rw [hx]
      change _ = (⟨total - j, x.depth, .trying ⟨x, .grow 0⟩⟩ : RepeatedTrialState)
      congr 1
      change (P.run T n).2.rounds = total + 1 - j at hround
      change (P.run T n).2.rounds - 1 = total - j
      omega
    have hh := repeated_resume_depth (repeatedTrialPolicy_depth limits i total
      (show 0 < total by omega) T n)
    rw [hR] at hh
    have hbase := hh.2.2.1
    change x.depth ≤ (total - (total - j)) * limits.depthBudget at hbase
    rw [show total - (total - j) = j by omega] at hbase
    exact ⟨x, hbase, hlen.symm ▸ hp, Or.inr hR, hper, he⟩

private theorem phase_budget_bounds (r : RoundParameters) {s b : ℕ}
    (hs : 1 ≤ s) (_hQ : 0 < r.searchLayers) :
    let limits := r.limits s b
    limits.searchDepth = limits.depthBudget ∧
      limits.depthBudget ≤ (r.growthLayers + r.searchLayers + 1) * s ∧
      limits.peelBudget ≤ (r.growthPeels + ⌈r.searchTime⌉₊) * s ^ 3 := by
  let limits := r.limits s b
  have hd : limits.growthDepth + 1 ≤ limits.searchDepth := by
    change r.growthLayers * s + 1 ≤ r.growthLayers * s + 1 + r.searchLayers * s
    omega
  have he : limits.searchDepth = limits.depthBudget := (Nat.max_eq_right hd).symm
  have hceil : limits.searchSteps ≤ ⌈r.searchTime⌉₊ * s ^ 3 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  refine ⟨he, ?_, ?_⟩
  · rw [← he]
    change r.growthLayers * s + 1 + r.searchLayers * s ≤
      (r.growthLayers + r.searchLayers + 1) * s
    simp only [Nat.add_mul, one_mul]
    omega
  · rw [Nat.add_mul]
    exact Nat.add_le_add (by rfl) hceil

private theorem scale_floor_bounds {B : ℕ} {t : ℝ} {s : ℕ}
    (hB : 1 ≤ B) (_hs : 1 ≤ s) (ht : (B : ℝ) ^ 2 ≤ t) :
    B * s ^ 2 ≤ ⌊t ^ (3 / 4 : ℝ) * (s : ℝ) ^ 2⌋₊ ∧
      (⌊t ^ (3 / 4 : ℝ) * (s : ℝ) ^ 2⌋₊ : ℝ) ≤ t * (s : ℝ) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ht₁ : 1 ≤ t := (by nlinarith : (1 : ℝ) ≤ (B : ℝ) ^ 2).trans ht
  have hpow : (B : ℝ) ≤ t ^ (3 / 4 : ℝ) := by
    have hsqrt : (B : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ht
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt.trans (Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num))
  refine ⟨Nat.le_floor ?_, (Nat.floor_le (by positivity)).trans ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num : (3 / 4 : ℝ) ≤ 1))

/-- The boundary small-ball estimate with an unexposed reservoir. -/
theorem boundarySmallBallWithReservoir : BoundarySmallBallWithReservoir := by
  obtain ⟨r, ε₀, hK, hJ, htime, hQ, hA, hε₀, hsuccess⟩ := boltzmann_roundWitness_of_restart
  let D := r.growthLayers + r.searchLayers + 1
  let A := ⌈r.fillingLayers⌉₊
  let K := r.growthPeels + ⌈r.searchTime⌉₊
  let B := max (16 + 5 * r.displacement + 2) (max (2 * (r.displacement + 1)) 8)
  let a : ℝ := ((D + A + 1 : ℕ) : ℝ)⁻¹
  let ε := min ε₀ (1 / 2)
  let t₀ : ℝ := max ((B : ℝ) ^ 2) ((D + A + 1 : ℕ) : ℝ)
  have hB : 8 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have ha₁ : a ≤ 1 := by
    dsimp only [a]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ D + A + 1 by omega))
  have ht₀ : 1 ≤ t₀ := (show (1 : ℝ) ≤ ((D + A + 1 : ℕ) : ℝ) by
    exact_mod_cast (show 1 ≤ D + A + 1 by omega)).trans (le_max_right _ _)
  refine boundarySmallBallWithReservoir_of_restarted_trials (C₀ := 1) (c := 1)
    (K := K) (a := a) (ε := ε) (t₀ := t₀) le_rfl zero_lt_one le_rfl ha hε hε₁
    (by positivity) ht₀ ?_
  intro R s L hR hs hRs hL i t ht m
  have hBscale := scale_floor_bounds (show 1 ≤ B by omega) hs ((le_max_left _ _).trans ht)
  have hm₀ : B * s ^ 2 ≤ m := hBscale.1
  have hmL : m ≤ L := by
    have hh : t * (s : ℝ) ^ 2 = (R : ℝ) * (s : ℝ) := by
      dsimp only [t]
      field_simp
    have hl : t * (s : ℝ) ^ 2 ≤ L := by
      rw [hh]
      exact_mod_cast hL
    have hm' : (m : ℝ) ≤ L := hBscale.2.trans hl
    exact_mod_cast hm'
  have hs₂ : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  have hm8 : 8 * s ^ 2 ≤ m := (Nat.mul_le_mul_right _ hB).trans hm₀
  let b := m / 2
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hbL : b ≤ L := (Nat.div_le_self _ _).trans hmL
  have hbm : b ≤ m := Nat.div_le_self _ _
  have hcs : 2 * s ^ 2 ≤ b := by dsimp [b]; omega
  have hslack : b + (r.displacement + 1) * s ^ 2 ≤ m := by
    have hB' : 2 * (r.displacement + 1) ≤ B :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hh := (Nat.mul_le_mul_right (s ^ 2) hB').trans hm₀
    rw [Nat.mul_assoc] at hh
    dsimp only [b]
    omega
  let limits := r.limits s b
  let total := ⌊a * t⌋₊
  have htotal : 0 < total := by
    apply Nat.floor_pos.mpr
    have hh : ((D + A + 1 : ℕ) : ℝ) ≤ t := (le_max_right _ _).trans ht
    dsimp only [a]
    rw [inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hh
  have hgrowth : 0 < limits.growthSteps := Nat.mul_pos hK (by positivity)
  have hdepth : 0 < limits.growthDepth := Nat.mul_pos hJ (by omega)
  have hcert : 2 * (1 * (limits.scale : ℝ) ^ 2) ≤ limits.barrier := by
    change 2 * (1 * (s : ℝ) ^ 2) ≤ b
    simpa only [one_mul] using (show (2 : ℝ) * (s : ℝ) ^ 2 ≤ b by exact_mod_cast hcs)
  let E := repeatedTrialReservoir_of_barrier limits L i R total 1 htotal hgrowth hdepth
    i.isLt hbL hb hcert
  let N := total * limits.peelBudget
  let barrier := repeatedTrialBarrier limits L i total m
  let survive := trialSurvives limits L i total R m
  have hbudgets := phase_budget_bounds r (b := b) hs hQ
  change limits.searchDepth = limits.depthBudget ∧
    limits.depthBudget ≤ D * s ∧ limits.peelBudget ≤ K * s ^ 3 at hbudgets
  have htotal' : (total : ℝ) ≤ a * t := Nat.floor_le (by positivity)
  have htpos : 0 ≤ t := by dsimp [t]; positivity
  have hN : (N : ℝ) ≤ (K : ℝ) * t * (s : ℝ) ^ 3 := by
    have hh : ((limits.peelBudget : ℕ) : ℝ) ≤ (K : ℝ) * (s : ℝ) ^ 3 := by
      exact_mod_cast hbudgets.2.2
    have htot : (total : ℝ) ≤ t := htotal'.trans (mul_le_of_le_one_left htpos ha₁)
    simpa [N, Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul htot hh (by positivity) htpos
  have hRbudget : total * limits.depthBudget + ⌈r.fillingLayers * (s : ℝ)⌉₊ ≤ R := by
    have hfill : ⌈r.fillingLayers * (s : ℝ)⌉₊ ≤ A * s := by
      apply Nat.ceil_le.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hrd : (↑(total * (D + A + 1) * s) : ℝ) ≤ R := by
      have hh := mul_le_mul_of_nonneg_right htotal'
        (show (0 : ℝ) ≤ ((D + A + 1 : ℕ) : ℝ) * s by positivity)
      have hd' : (((D + A + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have he : a * t * (((D + A + 1 : ℕ) : ℝ) * s) = R := by
        dsimp only [a, t]
        field_simp
      rw [he] at hh
      simpa only [Nat.cast_mul, mul_assoc] using hh
    have hrd' : total * (D + A + 1) * s ≤ R := by exact_mod_cast hrd
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ hbudgets.2.1) hfill).trans ?_
    have hA' : A * s ≤ total * (A * s) := by
      have ht₁ : 1 ≤ total := htotal
      simpa only [one_mul] using Nat.mul_le_mul_right (A * s) ht₁
    calc
      _ ≤ total * (D * s) + total * (A * s) := Nat.add_le_add_left hA' _
      _ ≤ total * (D + A + 1) * s := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        omega
      _ ≤ R := hrd'
  refine ⟨E, N, barrier, survive, by omega, hN,
    boltzmann_repeatedTrialBarrier limits L i total m hb (by omega) hbL htotal, ?_, ?_⟩
  · intro j
    by_cases hj : j < total
    · apply boltzmann_survival_step hε.le hε₁ hj
      intro T _ n hp hcheck S
      have hi' : (i : ℕ) < T.perimeter := hp.symm ▸ i.isLt
      have hp' : limits.barrier ≤ T.perimeter := hp.symm ▸ hbL
      obtain ⟨x, hx, hxm, hrx, hlookup, he⟩ :=
        checkpoint_start_state hb hp' hi' hbm hj hgrowth hdepth hcheck
      have hlarge : (16 + 5 * r.displacement + 2) * s ^ 2 ≤ x.labels.length :=
        ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hm₀).trans hxm.le
      have hrad : x.depth + limits.searchDepth + ⌈r.fillingLayers * (s : ℝ)⌉₊ ≤ R := by
        rw [hbudgets.1]
        apply le_trans _ hRbudget
        have hprod := Nat.mul_le_mul_right limits.depthBudget (show j + 1 ≤ total by omega)
        rw [Nat.add_mul, one_mul] at hprod
        omega
      have hh := hsuccess hs hb T i total (total - j) x.depth n R hi' hp' (by omega)
        hcheck.1 hrad x rfl hrx hlookup he hlarge (hslack.trans hxm.le)
      rw [hp] at hh
      exact (show _ ≤ boltzmann L S * ENNReal.ofReal ε₀ by gcongr; exact min_le_left _ _).trans hh
    · have hzero : survive (j + 1) = ∅ := by
        ext T
        refine iff_false_intro ?_
        rintro ⟨_, _, n, hn⟩
        rcases hn.2.2.2 with ⟨hz, _⟩ | ⟨_, hj', _, _⟩ <;> omega
      rw [hzero, measure_empty]
      exact zero_le
  · exact repeatedTrialReservoir_failure_subset limits L i R total m 1 htotal
      hgrowth hdepth i.isLt hbL hb hcert hbm

end LemmaF
end PlanarMapsGrowthFragmentations
