/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Corollary26ContactAssembly
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3AdaptiveCount

/-!
# First-contact mass from finite prefix censuses

The uniform spine bound passes from the accepted finite censuses to the
normalized mass of all first-contact annuli.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26

open Annulus K1Weights Lemma25Node

/-- Coverage of each finite truncation by an initial prefix state. -/
def ContactPrefixCoverage : Prop :=
  ∀ p R s : ℕ, 1 ≤ p → 6 ≤ R → 1 ≤ s →
    ∃ P : PrefixCensus p (R / 2) (2 * s), ∀ m,
      ∃ q : P.State m 1, ∀ a : BoundedAnnuli m 1 p,
        a.2.1 ∈ contactCensus a.1.val p R s → a ∈ P.accepted q

private theorem sum_contact_le_prefix {p R s N : ℕ}
    {P : PrefixCensus p (R / 2) (2 * s)} {q : P.State (6 * N + 4 * (p + 1)) 1}
    (hq : ∀ a, a.2.1 ∈ contactCensus a.1.val p R s → a ∈ P.accepted q) :
    (∑ n ∈ Finset.range N, criticalWeight ^ n * (contactCensus n p R s).ncard) ≤
      P.mass q := by
  let m := 6 * N + 4 * (p + 1)
  let X (i : Fin N) := {a : census i.val 1 p // a ∈ contactCensus i.val p R s}
  have (i : Fin N) : Fintype (X i) := Fintype.ofFinite _
  let e : (Σ i, X i) → BoundedAnnuli m 1 p := fun a =>
    ⟨⟨a.1.val, by have := a.1.isLt; dsimp [m]; omega⟩,
      ⟨a.2.val, by have := a.1.isLt; dsimp [m]; omega⟩⟩
  have hinj : Function.Injective e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hij := congrArg (fun x : BoundedAnnuli m 1 p => x.1.val) he
    obtain rfl : i = j := Fin.ext hij
    have he' := congrArg (fun x : BoundedAnnuli m 1 p => x.2.1.val) he
    cases a
    cases b
    congr 1
    exact Subtype.ext (Subtype.ext he')
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  calc
    _ = ∑ a : Σ i, X i, criticalWeight ^ a.1.val := by
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      change _ = ∑ _ : X i, criticalWeight ^ i.val
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ = ∑ a ∈ Finset.univ.image e, criticalWeight ^ a.1.val := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ P.mass q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · rintro a ha
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
        exact hq _ b.2.property
      · exact fun a _ _ => pow_nonneg hw _

/-- A prefix census covering every finite truncation suffices for the
first-contact estimate with exponent 12. -/
theorem contactMassBound_of_prefixCoverage (h : ContactPrefixCoverage) : ContactMassBound := by
  obtain ⟨C₀, _, hspine⟩ := earlyContact_spine_bound
  obtain ⟨K, hK, hbound⟩ := hspine 12 (by norm_num)
  refine ⟨max 6 C₀, C 1 * K, mul_pos (C_pos (by decide)) hK, ?_⟩
  intro p R s hp hs hR hscale
  have hscale' : C₀ * (s : ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right 6 C₀) (Nat.cast_nonneg s)).trans hscale
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR' : 6 ≤ R := by
    have h₁ := (mul_le_mul_of_nonneg_right (le_max_left 6 C₀) (Nat.cast_nonneg s)).trans hscale
    exact_mod_cast (show (6 : ℝ) ≤ R by linarith)
  obtain ⟨P, hP⟩ := h p R s hp hR' hs
  let w (n : ℕ) := criticalWeight ^ n * (contactCensus n p R s).ncard
  let B := C 1 * K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ (12 : ℝ)
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  have hw' (n : ℕ) : 0 ≤ w n := mul_nonneg (pow_nonneg hw _) (Nat.cast_nonneg _)
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, w n) ≤ B := by
    let m := 6 * N + 4 * (p + 1)
    obtain ⟨q, hq⟩ := hP m
    refine (sum_contact_le_prefix hq).trans ((P.mass_le_spineReward q (by decide)).trans ?_)
    calc
      _ ≤ C 1 * (K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ (12 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound p R s m 1 hp hs (by decide) hR hscale')
          (C_pos (by decide)).le
      _ = B := by dsimp [B]; ring
  have htsum := Real.tsum_le_of_sum_range_le hw' hsum
  have hzs : 0 < Z p := Z_pos partitionFunction hp
  have hme : (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (contactCensus n p R s).ncard) =
      ENNReal.ofReal (∑' n, w n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hw' (summable_of_sum_range_le hw' hsum)]
    congr 1
    funext n
    rw [show w n = criticalWeight ^ n * (contactCensus n p R s).ncard from rfl,
      ENNReal.ofReal_mul (pow_nonneg hw _), ENNReal.ofReal_natCast]
  rw [hme, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1 / Z p) * B := mul_le_mul_of_nonneg_left htsum (by positivity)
    _ = _ := by dsimp [B]; field_simp

/-- Corollary 26 follows once the actual layer prefixes cover the finite
first-contact censuses. -/
theorem corollary26_of_prefixCoverage (h : ContactPrefixCoverage) :
    PlanarMapsGrowthFragmentations.Corollary26 :=
  corollary26_of_h2_of_contact_mass h2 (contactMassBound_of_prefixCoverage h)

end PlanarMapsGrowthFragmentations.StageB.Corollary26
