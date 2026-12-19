/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Transitions
public import PlanarMapsGrowthFragmentations.Weights.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The potential of the peeling branching kernel

This file proves the real potential identity used in Proposition 5. The argument only uses
nonnegativity and linearity of the one-step operator, together with the two exact mean identities.
-/

@[expose] public section

open Filter Finset Function Topology
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition5Potential

/-- The positive one-step branching operator, before subtracting the creation cost. -/
noncomputable def branchingStep (a : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  a m * F (m + 1) + ∑ k ∈ range m, c m k * (F (k + 1) + F (m - k))

variable {a b g U : ℕ → ℝ} {c : ℕ → ℕ → ℝ}

lemma branchingStep_nonneg (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    {F : ℕ → ℝ} (hF : ∀ m, 1 ≤ m → 0 ≤ F m) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ branchingStep a c F m := by
  apply add_nonneg (mul_nonneg (ha m hm) (hF _ (by omega)))
  exact sum_nonneg fun k hk => mul_nonneg (hc m k (mem_range.mp hk))
    (add_nonneg (hF _ (by omega)) (hF _ (by have := mem_range.mp hk; omega)))

private lemma branchingStep_mono (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    {F G : ℕ → ℝ} (hFG : ∀ m, 1 ≤ m → F m ≤ G m) {m : ℕ} (hm : 1 ≤ m) :
    branchingStep a c F m ≤ branchingStep a c G m := by
  apply add_le_add (mul_le_mul_of_nonneg_left (hFG _ (by omega)) (ha m hm))
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (add_le_add (hFG _ (by omega)) (hFG _ (by have := mem_range.mp hk; omega)))
    (hc m k (mem_range.mp hk))

lemma branchingStep_add (F G : ℕ → ℝ) (m : ℕ) :
    branchingStep a c (F + G) m = branchingStep a c F m + branchingStep a c G m := by
  simp only [branchingStep, Pi.add_apply, mul_add, sum_add_distrib]
  ring

lemma branchingStep_const_mul (r : ℝ) (F : ℕ → ℝ) (m : ℕ) :
    branchingStep a c (fun q => r * F q) m = r * branchingStep a c F m := by
  simp only [branchingStep, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k hk
    ring

private lemma branchingStep_sum (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (m : ℕ) :
    branchingStep a c (fun q => ∑ j ∈ s, F j q) m =
      ∑ j ∈ s, branchingStep a c (F j) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [branchingStep]
  | @insert j s hj ih =>
      simp only [sum_insert hj]
      rw [show (fun q => F j q + ∑ x ∈ s, F x q) = F j + fun q => ∑ x ∈ s, F x q by rfl,
        branchingStep_add, ih]

lemma iterate_nonneg (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    {F : ℕ → ℝ} (hF : ∀ m, 1 ≤ m → 0 ≤ F m) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (branchingStep a c)^[j] F m := by
  induction j generalizing m with
  | zero => exact hF m hm
  | succ j ih =>
      rw [iterate_succ_apply']
      exact branchingStep_nonneg ha hc (fun q hq => ih hq) hm

private lemma iterate_mono (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    {F G : ℕ → ℝ} (hFG : ∀ m, 1 ≤ m → F m ≤ G m) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (branchingStep a c)^[j] F m ≤ (branchingStep a c)^[j] G m := by
  induction j generalizing m with
  | zero => exact hFG m hm
  | succ j ih =>
      simp only [iterate_succ_apply']
      exact branchingStep_mono ha hc (fun q hq => ih hq) hm

private lemma iterate_add (j : ℕ) (F G : ℕ → ℝ) (m : ℕ) :
    (branchingStep a c)^[j] (F + G) m =
      (branchingStep a c)^[j] F m + (branchingStep a c)^[j] G m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
      simp only [iterate_succ_apply']
      rw [show (branchingStep a c)^[j] (F + G) =
        (branchingStep a c)^[j] F + (branchingStep a c)^[j] G from funext ih,
        branchingStep_add]

private lemma iterate_const_mul (j : ℕ) (r : ℝ) (F : ℕ → ℝ) (m : ℕ) :
    (branchingStep a c)^[j] (fun q => r * F q) m =
      r * (branchingStep a c)^[j] F m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
      simp only [iterate_succ_apply']
      rw [show (branchingStep a c)^[j] (fun q => r * F q) =
        (fun q => r * (branchingStep a c)^[j] F q) from funext ih,
        branchingStep_const_mul]

lemma branchingStep_congr {F G : ℕ → ℝ}
    (h : ∀ q, 1 ≤ q → F q = G q) {m : ℕ} (hm : 1 ≤ m) :
    branchingStep a c F m = branchingStep a c G m := by
  unfold branchingStep
  rw [h (m + 1) (by omega)]
  apply congrArg (a m * G (m + 1) + ·)
  apply sum_congr rfl
  intro k hk
  rw [h (k + 1) (by omega), h (m - k) (by have := mem_range.mp hk; omega)]

private lemma expansion (hg : ∀ m, 1 ≤ m → branchingStep a c g m = g m - b m)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    g m = (∑ j ∈ range n, (branchingStep a c)^[j] b m) + (branchingStep a c)^[n] g m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      calc
        g m = branchingStep a c g m + b m := by rw [hg m hm]; ring
        _ = branchingStep a c (fun q => (∑ j ∈ range n, (branchingStep a c)^[j] b q) +
            (branchingStep a c)^[n] g q) m + b m := by
              exact congrArg (· + b m) (branchingStep_congr (fun q hq => ih hq) hm)
        _ = ((∑ j ∈ range n, branchingStep a c ((branchingStep a c)^[j] b) m) +
            branchingStep a c ((branchingStep a c)^[n] g) m) + b m := by
              rw [show (fun q => (∑ j ∈ range n, (branchingStep a c)^[j] b q) +
                (branchingStep a c)^[n] g q) = (fun q => ∑ j ∈ range n,
                (branchingStep a c)^[j] b q) + (branchingStep a c)^[n] g by rfl,
                branchingStep_add, branchingStep_sum]
        _ = (∑ j ∈ range n, (branchingStep a c)^[j + 1] b m +
            (branchingStep a c)^[n + 1] g m) + b m := by
              simp only [iterate_succ_apply']
        _ = (∑ j ∈ range (n + 1), (branchingStep a c)^[j] b m) +
            (branchingStep a c)^[n + 1] g m := by
              rw [sum_range_succ']
              simp only [iterate_zero_apply]
              ring

private lemma iterate_harmonic (hU : ∀ m, 1 ≤ m → branchingStep a c U m = U m)
    (j : ℕ) {m : ℕ} (hm : 1 ≤ m) : (branchingStep a c)^[j] U m = U m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
      simp only [iterate_succ_apply']
      exact (branchingStep_congr (fun q hq => ih hq) hm).trans (hU m hm)

private lemma residual_bound (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    (hb : ∀ m, 1 ≤ m → 0 < b m) (hg0 : ∀ m, 1 ≤ m → 0 ≤ g m)
    (hU0 : ∀ m, 1 ≤ m → 0 ≤ U m) (hUg : ∀ m, 1 ≤ m → U m = m * g m)
    (hU : ∀ m, 1 ≤ m → branchingStep a c U m = U m) (j M : ℕ) (hM : 1 ≤ M)
    {m : ℕ} (hm : 1 ≤ m) :
    (branchingStep a c)^[j] g m ≤
      (∑ q ∈ Icc 1 M, g q / b q) * (branchingStep a c)^[j] b m + U m / M := by
  let C : ℝ := ∑ q ∈ Icc 1 M, g q / b q
  have hC : 0 ≤ C := sum_nonneg fun q hq => div_nonneg (hg0 q (mem_Icc.mp hq).1)
    (hb q (mem_Icc.mp hq).1).le
  have hpoint (q : ℕ) (hq : 1 ≤ q) : g q ≤ C * b q + U q / M := by
    by_cases hqM : q ≤ M
    · have hratio : g q / b q ≤ C := single_le_sum
        (fun r hr => div_nonneg (hg0 r (mem_Icc.mp hr).1) (hb r (mem_Icc.mp hr).1).le)
        (mem_Icc.mpr ⟨hq, hqM⟩)
      calc
        g q = (g q / b q) * b q := (div_mul_cancel₀ _ (hb q hq).ne').symm
        _ ≤ C * b q := mul_le_mul_of_nonneg_right hratio (hb q hq).le
        _ ≤ C * b q + U q / M := le_add_of_nonneg_right (div_nonneg (hU0 q hq) (by positivity))
    · have hMq : (M : ℝ) ≤ q := by exact_mod_cast (show M ≤ q by omega)
      have hqR : (0 : ℝ) < q := by positivity
      have hMp : (0 : ℝ) < M := by positivity
      calc
        g q ≤ g q * q / M := by
          rw [le_div_iff₀ hMp]
          have : 0 ≤ g q := hg0 q hq
          nlinarith
        _ = U q / M := by rw [hUg q hq]; ring
        _ ≤ C * b q + U q / M := le_add_of_nonneg_left (mul_nonneg hC (hb q hq).le)
  have hmono := iterate_mono ha hc hpoint j hm
  rw [show (fun q => C * b q + U q / M) = (fun q => C * b q) + fun q => (M : ℝ)⁻¹ * U q by
    funext q
    change C * b q + U q / M = C * b q + (M : ℝ)⁻¹ * U q
    ring] at hmono
  rw [iterate_add, iterate_const_mul, iterate_const_mul j ((M : ℝ)⁻¹) U m,
    iterate_harmonic hU j hm] at hmono
  change (branchingStep a c)^[j] g m ≤ C * (branchingStep a c)^[j] b m + U m / M
  simpa only [div_eq_mul_inv, mul_comm ((M : ℝ)⁻¹)] using hmono

private lemma summable_iterates (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    (hb0 : ∀ m, 1 ≤ m → 0 ≤ b m) (hg0 : ∀ m, 1 ≤ m → 0 ≤ g m)
    (hg : ∀ m, 1 ≤ m → branchingStep a c g m = g m - b m) {m : ℕ} (hm : 1 ≤ m) :
    Summable fun j => (branchingStep a c)^[j] b m := by
  apply summable_of_sum_range_le (fun j => iterate_nonneg ha hc hb0 j hm) (c := g m)
  intro n
  have h := expansion hg n hm
  have hn := iterate_nonneg ha hc hg0 n hm
  linarith

private lemma residual_tendsto_zero (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    (hb : ∀ m, 1 ≤ m → 0 < b m) (hg0 : ∀ m, 1 ≤ m → 0 ≤ g m)
    (hU0 : ∀ m, 1 ≤ m → 0 ≤ U m) (hUg : ∀ m, 1 ≤ m → U m = m * g m)
    (hg : ∀ m, 1 ≤ m → branchingStep a c g m = g m - b m)
    (hU : ∀ m, 1 ≤ m → branchingStep a c U m = U m) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun j => (branchingStep a c)^[j] g m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * U m / ε)
  let N := max 1 M
  have hN : 1 ≤ N := le_max_left _ _
  have hUN : U m / N < ε / 2 := by
    have hε0 : 0 < ε := hε
    have hM0 : 0 < M := by
      by_contra h
      have : M = 0 := by omega
      subst M
      simp only [Nat.cast_zero] at hM
      have hn : 0 ≤ 2 * U m / ε := div_nonneg (mul_nonneg (by positivity) (hU0 m hm)) hε0.le
      linarith
    have hMN : M ≤ N := le_max_right _ _
    have hu : U m / N < ε / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      have hcast : 2 * U m / ε < M := by exact_mod_cast hM
      have hle : (M : ℝ) ≤ N := by exact_mod_cast hMN
      have heq : 2 * U m = (2 * U m / ε) * ε := by field_simp
      nlinarith
    exact hu
  have hb0 := (summable_iterates ha hc (fun q hq => (hb q hq).le) hg0 hg hm).tendsto_atTop_zero
  have hCb : Tendsto (fun j => (∑ q ∈ Icc 1 N, g q / b q) *
      (branchingStep a c)^[j] b m) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hb0 : Tendsto (fun j =>
      (∑ q ∈ Icc 1 N, g q / b q) * (branchingStep a c)^[j] b m) atTop
        (𝓝 ((∑ q ∈ Icc 1 N, g q / b q) * 0)))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hCb (ε / 2) (by positivity)
  refine ⟨N₀, fun j hj => ?_⟩
  have hj' := hN₀ j hj
  have hbound := residual_bound ha hc hb hg0 hU0 hUg hU j N hN hm
  have hnonneg := iterate_nonneg ha hc hg0 j hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hmul : |(∑ q ∈ Icc 1 N, g q / b q) * (branchingStep a c)^[j] b m| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hj' 
  have hbnonneg := iterate_nonneg ha hc (fun q hq => (hb q hq).le) j hm
  have hCnonneg : 0 ≤ ∑ q ∈ Icc 1 N, g q / b q := sum_nonneg fun q hq =>
    div_nonneg (hg0 q (mem_Icc.mp hq).1) (hb q (mem_Icc.mp hq).1).le
  rw [abs_of_nonneg (mul_nonneg hCnonneg hbnonneg)] at hmul
  linarith

/-- The harmonic majorant makes the potential series equal to the unique finite solution. -/
theorem hasSum_potential (ha : ∀ m, 1 ≤ m → 0 ≤ a m) (hc : ∀ m k, k < m → 0 ≤ c m k)
    (hb : ∀ m, 1 ≤ m → 0 < b m) (hg0 : ∀ m, 1 ≤ m → 0 ≤ g m)
    (hU0 : ∀ m, 1 ≤ m → 0 ≤ U m) (hUg : ∀ m, 1 ≤ m → U m = m * g m)
    (hg : ∀ m, 1 ≤ m → branchingStep a c g m = g m - b m)
    (hU : ∀ m, 1 ≤ m → branchingStep a c U m = U m) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun j => (branchingStep a c)^[j] b m) (g m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => iterate_nonneg ha hc
    (fun q hq => (hb q hq).le) j hm)]
  have heq (n : ℕ) : (∑ j ∈ range n, (branchingStep a c)^[j] b m) =
      g m - (branchingStep a c)^[n] g m := by
    have h := expansion hg n hm
    linarith
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub
    (residual_tendsto_zero ha hc hb hg0 hU0 hUg hg hU hm)

open scoped Real
open K1Weights

/-- Proposition 5's potential series, evaluated from `volumeWeight_mean` and `cycleWeight_mean`. -/
theorem hasSum_volumeWeight (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun j => (branchingStep bNew bSplit)^[j] bNew m) (volumeWeight m) := by
  let U : ℕ → ℝ := fun q => q * volumeWeight q
  let r : ℝ := √6 / (3 * √Real.pi)
  have hr : 0 < r := by dsimp [r]; positivity
  have hU : ∀ q, 1 ≤ q → branchingStep bNew bSplit U q = U q := by
    intro q hq
    have hmean := cycleWeight_mean hZ hq
    change branchingStep bNew bSplit cycleWeight q = cycleWeight q at hmean
    apply mul_left_cancel₀ hr.ne'
    calc
      r * branchingStep bNew bSplit U q =
          branchingStep bNew bSplit (fun n => r * U n) q :=
        (branchingStep_const_mul r U q).symm
      _ = branchingStep bNew bSplit cycleWeight q :=
        branchingStep_congr (fun n hn => (cycleWeight_eq_sqrt hZ hn).symm) hq
      _ = cycleWeight q := hmean
      _ = r * U q := cycleWeight_eq_sqrt hZ hq
  apply hasSum_potential (a := bNew) (c := bSplit) (b := bNew) (g := volumeWeight) (U := U)
  · exact fun q hq => (K1Weights.bNew_pos hZ hq).le
  · exact fun q k hk => K1Weights.bSplit_nonneg hZ (by omega) hk
  · exact fun q hq => K1Weights.bNew_pos hZ hq
  · exact fun q hq => (volumeWeight_pos hq).le
  · exact fun q hq => mul_nonneg (by positivity) (volumeWeight_pos hq).le
  · exact fun q hq => rfl
  · intro q hq
    have hmean := volumeWeight_mean hZ hq
    change branchingStep bNew bSplit volumeWeight q = volumeWeight q - bNew q
    unfold branchingStep
    rw [mul_add, mul_one] at hmean
    linarith
  · exact hU
  · exact hm


/-- The finite expansion of the volume weight along the real peeling operator. -/
theorem volume_expansion (hZ : PartitionFunction) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    volumeWeight m = (∑ j ∈ range n, (branchingStep bNew bSplit)^[j] bNew m) +
      (branchingStep bNew bSplit)^[n] volumeWeight m := by
  apply expansion (a := bNew) (c := bSplit) (b := bNew) (g := volumeWeight) _ n hm
  intro q hq
  have hmean := volumeWeight_mean hZ hq
  change branchingStep bNew bSplit volumeWeight q = volumeWeight q - bNew q
  unfold branchingStep
  rw [mul_add, mul_one] at hmean
  linarith

/-- The residual term in the finite potential expansion tends to zero. -/
theorem volume_residual_tendsto_zero (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n => (branchingStep bNew bSplit)^[n] volumeWeight m) atTop (𝓝 0) := by
  have hs := (hasSum_volumeWeight hZ hm).tendsto_sum_nat
  have heq (n : ℕ) : (∑ j ∈ range n, (branchingStep bNew bSplit)^[j] bNew m) =
      volumeWeight m - (branchingStep bNew bSplit)^[n] volumeWeight m := by
    have h := volume_expansion hZ n hm
    linarith
  simp_rw [heq] at hs
  have ht := (tendsto_const_nhds (x := volumeWeight m)).sub hs
  simpa using ht

end Proposition5Potential
end PlanarMapsGrowthFragmentations
