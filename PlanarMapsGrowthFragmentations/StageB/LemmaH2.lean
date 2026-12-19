/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Restart
public import PlanarMapsGrowthFragmentations.StageB.LemmaGPeeling

/-!
# The root-volume lower tail for the UIPT of the monogon
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations

/-- Polynomial lower-tail bounds, uniform in the law of the UIPT of the monogon. -/
def H2 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure Triangulation), IsUIPT 1 μ → ∀ (R s : ℕ), 1 ≤ s → C₀ * s ≤ R →
      μ (LemmaH2.rootSmallBall R s) ≤ ENNReal.ofReal (C * ((s : ℝ) / R) ^ D)

namespace LemmaH2

open PeelingD2

private theorem exp_le_inverse_rpow {a : ℝ} (ha : 0 < a) (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (-(a * x)) ≤ B * (x⁻¹) ^ D := by
  let n : ℕ := ⌈D⌉₊
  let B : ℝ := (n.factorial : ℝ) / a ^ n
  have haN : 0 < a ^ n := pow_pos ha _
  have hB : 0 < B := div_pos (by exact_mod_cast Nat.factorial_pos n) haN
  refine ⟨B, hB, fun x hx => ?_⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hnx : x ^ D ≤ x ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)
  have he := Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx₀.le) n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hbound : x ^ D ≤ B * Real.exp (a * x) := by
    apply hnx.trans
    dsimp [B]
    rw [div_mul_eq_mul_div, le_div_iff₀ haN, ← mul_pow, mul_comm x]
    simpa only [mul_comm (Real.exp (a * x))] using (div_le_iff₀ hn).mp he
  rw [Real.exp_neg, Real.inv_rpow hx₀.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  exact hbound

/-- An exponential bound at the scale `R / s` gives the polynomial tails of H2. -/
theorem of_exponential
    (h : ∃ K a C₀ : ℝ, 0 < K ∧ 0 < a ∧ 0 < C₀ ∧
      ∀ (μ : Measure Triangulation), IsUIPT 1 μ → ∀ (R s : ℕ), 1 ≤ s → C₀ * s ≤ R →
        μ (rootSmallBall R s) ≤ ENNReal.ofReal (K * Real.exp (-(a * ((R : ℝ) / s))))) :
    H2 := by
  obtain ⟨K, a, C₀, hK, ha, hC₀, hμbound⟩ := h
  refine ⟨max C₀ 1, hC₀.trans_le (le_max_left ..), fun D _ => ?_⟩
  obtain ⟨B, hB, hb⟩ := exp_le_inverse_rpow ha D
  refine ⟨K * B, mul_pos hK hB, fun μ hμ R s hs hrs => ?_⟩
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hsR : (s : ℝ) ≤ R :=
    (le_mul_of_one_le_left hs₀.le (le_max_right ..)).trans hrs
  have hscale : C₀ * (s : ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hs₀.le).trans hrs
  refine (hμbound μ hμ R s hs hscale).trans (ENNReal.ofReal_le_ofReal ?_)
  have he := hb ((R : ℝ) / s) ((one_le_div hs₀).mpr hsR)
  rw [inv_div] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he hK.le

/-- Trials of radius budget `L * s` with uniformly positive success probability give H2
if a small root ball forces all trials within its radius budget to fail. -/
theorem of_restarts {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (htrials : ∀ (μ : Measure Triangulation), IsUIPT 1 μ → ∀ s : ℕ, 1 ≤ s →
      ∃ E : ℕ → Set Triangulation,
        (∀ k, μ (E (k + 1)) ≤ ENNReal.ofReal (1 - δ) * μ (E k)) ∧
        ∀ R : ℕ, rootSmallBall R s ≤ᵐ[μ] E (R / (L * s))) :
    H2 := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  apply of_exponential
  refine ⟨1, δ / (2 * L), 2 * L, by norm_num, by positivity, by positivity, ?_⟩
  intro μ hμ R s hs hrs
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨E, hstep, hcover⟩ := htrials μ hμ s hs
  have hpow (k : ℕ) : μ (E k) ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
    induction k with
    | zero => simpa using (prob_le_one (μ := μ) (s := E 0))
    | succ k ih =>
      refine (hstep k).trans ?_
      rw [pow_succ', ENNReal.ofReal_mul (sub_nonneg.mpr hδ₁)]
      gcongr
  let n := R / (L * s)
  have hsep : 2 * L * s ≤ R := by exact_mod_cast hrs
  have hLs : 0 < L * s := Nat.mul_pos hL hs
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hLs).mpr (by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (by simpa only [mul_assoc] using hsep))
  have hrem : R % (L * s) < L * s := Nat.mod_lt _ hLs
  have hnR : R ≤ 2 * n * (L * s) := by
    calc
      R = n * (L * s) + R % (L * s) := by
        dsimp [n]
        rw [mul_comm]
        exact (Nat.div_add_mod _ _).symm
      _ ≤ n * (L * s) + n * (L * s) :=
        Nat.add_le_add_left (hrem.le.trans (Nat.le_mul_of_pos_left _ hn)) _
      _ = _ := by ring
  have hnR' : (R : ℝ) ≤ (2 * L * s) * n := by
    have h' : (R : ℝ) ≤ 2 * n * ((L : ℝ) * s) := by exact_mod_cast hnR
    convert h' using 1
    ring
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hratio : (R : ℝ) / s / (2 * L) ≤ n := by
    rw [div_div, div_le_iff₀ (by positivity)]
    convert hnR' using 1
    ring
  refine (measure_mono_ae (hcover R)).trans ((hpow n).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [one_mul]
  calc
    _ ≤ Real.exp (-δ) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hδ₁)
      (Real.one_sub_le_exp_neg δ) n
    _ = Real.exp (-(δ * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hratio hδ.le
      rw [neg_le_neg_iff, div_mul_eq_mul_div]
      simpa only [mul_div_assoc] using h

end LemmaH2

/-- The UIPT of perimeter one has polynomial lower tails of every order for its root-ball volume. -/
theorem h2 : H2 := by
  classical
  obtain ⟨L, hL, δ, hδ, hδ₁, hblock⟩ := LemmaH2.uniform_boundary_volume
  apply LemmaH2.of_restarts hL hδ hδ₁.le
  intro μ hμ s hs
  let U (q : ℕ) : Measure Triangulation :=
    if q = 1 then μ else if h : 1 ≤ q then (uiptExists q h).choose else 0
  have hU₁ : U 1 = μ := by simp [U]
  have hU (q : ℕ) (hq : 1 ≤ q) : IsUIPT q (U q) := by
    by_cases h : q = 1
    · subst q
      rwa [hU₁]
    · simpa only [U, ite_eq_right h, dite_eq_left hq] using (uiptExists q hq).choose_spec
  obtain ⟨E, hstep, hcover, _⟩ := LemmaH2.boundary_restarts U hU
    (fun p hp => hblock U hU p s hp hs)
  refine ⟨fun k => E k 1, fun k => ?_, fun R => ?_⟩
  · simpa only [hU₁] using hstep k 1 le_rfl
  · have hper := MartingaleNode.ae_uipt_perimeter MartingaleNode.measurableSet_history
      MartingaleNode.uipt_history (PeelingD2.layersAlgorithm PeelingD2.reachableRegions 0)
      1 le_rfl μ hμ
    have hc := hcover (R / (L * s)) 1 le_rfl
    rw [hU₁] at hc
    filter_upwards [hper, hc] with T ht hball hroot
    apply hball
    have height_eq (x : T.Vertex) : T.height x = T.graph.dist (T.origin T.root) x := by
      unfold RootedMap.height
      rw [StageB.LemmaG.boundaryVertices_monogon T ht]
      simp [SimpleGraph.dist_comm]
    have hb : T ∈ LemmaH2.boundaryVolumeSmall R s := by
      change {x : T.Vertex | T.height x ≤ R}.ncard ≤ s ^ 4
      change {x : T.Vertex | T.graph.dist (T.origin T.root) x ≤ R}.ncard ≤ s ^ 4 at hroot
      simpa only [height_eq] using hroot
    exact LemmaH2.boundaryVolumeSmall_antitone s
      (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _) hb

end PlanarMapsGrowthFragmentations
