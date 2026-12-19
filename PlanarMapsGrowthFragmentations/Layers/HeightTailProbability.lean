/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import PlanarMapsGrowthFragmentations.Layers.HeightTail
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability
public import PlanarMapsGrowthFragmentations.Results.LayersExist

/-!
# From a one-step peeling identity to the height tail

The product of the survival probabilities of the holes is a supermartingale, stopped when a hole
reaches the height at which the survival probability vanishes. The one-step identity for this
product is the sole probabilistic input. It is the specialization to the stopped product of the
history identity of Proposition 3, whose general form is
```
∫ H(T) Φ(children(T)) dP = ∫ H(T) stepMean (mother(T)) Φ dP.
```
Here `H` is bounded and measurable for the history at the current step (in particular, invariant
under `WithHoles.Same` of that history). Measurability of the stopped events and integrability of
the two bounded products are included in `PeelingStepAssumptions`, so that no unfinished
measurability result is used implicitly.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations

namespace HeightTail

open PeelingD2 PeelingAlgorithm

variable {A : PeelingAlgorithm}

/-- The product of the unpeeled holes times the mean product of the children of the peeled hole.
At a terminal state it is the current product. -/
noncomputable def meanNextCostProd (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ) (n : ℕ)
    (T : Triangulation) : ℝ :=
  match A.next T (A.explore T n) with
  | none => A.costProd F n T
  | some d =>
    match (A.costPairs T n)[peeledIndex (A.explore T n) d]? with
    | none => 0
    | some (m, y) =>
      ((A.costPairs T n).eraseIdx (peeledIndex (A.explore T n) d) |>.map fun x =>
        F x.1 x.2).prod *
        stepMean m (fun l => (l.map fun k => F k (y + stepCost m k)).prod)

/-- The one-step conditional mean, stopped after a cost has reached `a`. -/
noncomputable def stoppedMeanNextCostProd (A : PeelingAlgorithm) (a : ℝ) (F : ℕ → ℝ → ℝ)
    (n : ℕ) (T : Triangulation) : ℝ :=
  if A.CostsBelow a n T then meanNextCostProd A F n T else 0

/-- The precise one-step input for the product estimate. The one-step identity uses survival
factors in `[0,1]` which vanish whenever a cost reaches the horizon. -/
structure PeelingStepAssumptions (p : ℕ) : Prop where
  measurable_not_costsBelow : ∀ (A : PeelingAlgorithm) (a : ℝ) (n : ℕ),
    MeasurableSet {T : Triangulation | ¬A.CostsBelow a n T}
  integrable_costProdBelow : ∀ (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ) (a : ℝ) (n : ℕ),
    (∀ m y, F m y ∈ Icc (0 : ℝ) 1) →
    Integrable (fun T => A.costProdBelow a F n T) (boltzmann p)
  integrable_stoppedMean : ∀ (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ) (a : ℝ) (n : ℕ),
    (∀ m y, F m y ∈ Icc (0 : ℝ) 1) →
    Integrable (fun T => stoppedMeanNextCostProd A a F n T) (boltzmann p)
  one_step : ∀ (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ) (a : ℝ) (n : ℕ),
    (∀ m y, F m y ∈ Icc (0 : ℝ) 1) → (∀ m y, a ≤ y → F m y = 0) →
    ∫ T, A.costProdBelow a F (n + 1) T ∂boltzmann p =
      ∫ T, stoppedMeanNextCostProd A a F n T ∂boltzmann p

/-- Pointwise one-step inequality for the stopped product, supplied by the analytic barrier. -/
theorem stoppedMeanNextCostProd_ge (hR : ReachableRegions) {A : PeelingAlgorithm} {C : ℝ}
    (hC : 0 ≤ C) (hW : ∀ m, 0 ≤ weight m) (hbar : BarrierStep C) {a : ℝ} (ha : 0 < a) {n : ℕ}
    {T : Triangulation} :
    stoppedMeanNextCostProd A a (fun m y => 1 - barrier C a m y) n T ≥
      A.costProdBelow a (fun m y => 1 - barrier C a m y) n T := by
  by_cases hb : A.CostsBelow a n T
  · simp only [stoppedMeanNextCostProd, PeelingAlgorithm.costProdBelow, hb, ite_true]
    by_cases hn : A.next T (A.explore T n) = none
    · simp [meanNextCostProd, hn]
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨c, y, hc, hdc, hy, hget, hx, he⟩ := exists_peeled_pair hR hd
      have hm : 1 ≤ c.length := (costPairs_pos (List.mem_of_getElem? hx)).1
      have hprod := costProd_succ (F := fun m y => 1 - barrier C a m y) hR hd hx
      simp only [meanNextCostProd, hd]
      rw [hx, hprod.1]
      dsimp only
      have hrest : 0 ≤ (((A.costPairs T n).eraseIdx
          (peeledIndex (A.explore T n) d)).map fun x => 1 - barrier C a x.1 x.2).prod :=
        List.prod_nonneg fun z hz => by
          obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hz
          exact (one_sub_barrier_mem_Icc (a := a) (m := x.1) hC hW
            (costPairs_pos (A := A) (T := T) (n := n)
              (List.mem_of_mem_eraseIdx hx')).2).1
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hbar hm ha hy) hrest
  · simp [stoppedMeanNextCostProd, PeelingAlgorithm.costProdBelow, hb]

private theorem barrier_survival_mem_Icc {C a : ℝ} (hC : 0 ≤ C) (hW : ∀ m, 0 ≤ weight m)
    (m : ℕ) (y : ℝ) : 1 - barrier C a m y ∈ Icc (0 : ℝ) 1 := by
  by_cases hy : 0 ≤ y
  · exact one_sub_barrier_mem_Icc hC hW hy
  · unfold barrier
    split
    · simp
    · constructor
      · linarith [min_le_left (1 : ℝ) (C * weight m / (a - y) ^ 5)]
      · have hb : 0 ≤ min 1 (C * weight m / (a - y) ^ 5) :=
          le_min zero_le_one (div_nonneg (mul_nonneg hC (hW m)) (by
            rename_i h
            exact pow_nonneg (sub_nonneg.mpr (le_of_not_ge h)) _))
        linarith

/-- The stopped product is bounded below in expectation by its value at the root. -/
theorem integral_costProdBelow_ge (hR : ReachableRegions) {p : ℕ} (hp : 1 ≤ p)
    (hstep : PeelingStepAssumptions p) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ m, 0 ≤ weight m)
    (hbar : BarrierStep C) {a : ℝ} (ha : 0 < a) :
    ∀ (A : PeelingAlgorithm) (n : ℕ),
      1 - barrier C a p 0 ≤
        ∫ T, A.costProdBelow a (fun m y => 1 - barrier C a m y) n T ∂boltzmann p := by
  let _ := boltzmannProbability p hp
  have hint (A : PeelingAlgorithm) (n : ℕ) :
      1 - barrier C a p 0 ≤
        ∫ T, A.costProdBelow a (fun m y => 1 - barrier C a m y) n T ∂boltzmann p := by
    induction n with
    | zero =>
      have heq : (fun T : Triangulation =>
          A.costProdBelow a (fun m y => 1 - barrier C a m y) 0 T) =ᵐ[boltzmann p]
          fun _ => 1 - barrier C a p 0 := by
        filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
        have hb : A.CostsBelow a 0 T := by
          intro i hi z hz
          obtain rfl := Nat.le_zero.mp hi
          rw [costs_zero, List.mem_singleton] at hz
          simpa [hz] using ha
        simp [PeelingAlgorithm.costProdBelow, costProd_zero, hb, hT.2]
      -- The constant is a deterministic initial value.
      rw [integral_congr_ae heq]
      simp
    | succ n ih =>
      have hF := barrier_survival_mem_Icc (a := a) hC hW
      have hz (m : ℕ) (y : ℝ) (hy : a ≤ y) : 1 - barrier C a m y = 0 := by
        simp [barrier, hy]
      rw [hstep.one_step A _ a n hF hz]
      exact ih.trans (integral_mono
        (hstep.integrable_costProdBelow A (fun m y => 1 - barrier C a m y) a n hF)
        (hstep.integrable_stoppedMean A (fun m y => 1 - barrier C a m y) a n hF) fun T =>
          stoppedMeanNextCostProd_ge hR hC hW hbar ha)
  exact hint

/-- At any fixed time, the event that a cost has reached `a` has measure at most the root
barrier. -/
theorem measure_not_costsBelow_le (hR : ReachableRegions) {p : ℕ} (hp : 1 ≤ p)
    (hstep : PeelingStepAssumptions p) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ m, 0 ≤ weight m)
    (hbar : BarrierStep C) {a : ℝ} (ha : 0 < a)
    (A : PeelingAlgorithm) (n : ℕ) :
    boltzmann p {T | ¬A.CostsBelow a n T} ≤ ENNReal.ofReal (barrier C a p 0) := by
  let _ := boltzmannProbability p hp
  let E : Set Triangulation := {T | ¬A.CostsBelow a n T}
  let P : Triangulation → ℝ := fun T =>
    A.costProdBelow a (fun m y => 1 - barrier C a m y) n T
  have hE : MeasurableSet E := hstep.measurable_not_costsBelow A a n
  have hPi : Integrable P (boltzmann p) :=
    hstep.integrable_costProdBelow A (fun m y => 1 - barrier C a m y) a n
      (barrier_survival_mem_Icc hC hW)
  have hpoint (T : Triangulation) : E.indicator 1 T + P T ≤ (1 : ℝ) := by
    by_cases hT : T ∈ E
    · have hn : ¬A.CostsBelow a n T := hT
      have hz : P T = 0 := by simp [P, PeelingAlgorithm.costProdBelow, hn]
      simp [Set.indicator_of_mem hT, hz]
    · have hb : A.CostsBelow a n T := by simpa [E] using hT
      have hone := costProdBelow_le_indicator (a := a) (A := A) (n := n) (T := T)
        (fun k hk y hy => (one_sub_barrier_mem_Icc (a := a) (m := k) hC hW hy).1)
        (fun k hk y hy => (one_sub_barrier_mem_Icc (a := a) (m := k) hC hW hy).2)
      have hp1 : P T ≤ 1 := by simpa [hb] using hone
      simp [Set.indicator_of_notMem hT, hp1]
  have hadd := integral_mono (((integrable_const (1 : ℝ)).indicator hE).add hPi)
    (integrable_const (1 : ℝ)) hpoint
  have hlo : 1 - barrier C a p 0 ≤ ∫ T, P T ∂boltzmann p :=
    integral_costProdBelow_ge hR hp hstep hC hW hbar ha A n
  have hreal : (boltzmann p).real E ≤ barrier C a p 0 := by
    simp only [Pi.add_apply] at hadd
    rw [integral_add ((integrable_const (1 : ℝ)).indicator hE) hPi] at hadd
    have hconst : (∫ _ : Triangulation, (1 : ℝ) ∂boltzmann p) = 1 := by simp
    have hrealint : ∫ x, E.indicator (fun _ : Triangulation => (1 : ℝ)) x ∂boltzmann p ≤
        barrier C a p 0 := by linarith [hadd, hconst]
    rwa [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] at hrealint
  rw [← ENNReal.ofReal_toReal (measure_ne_top (boltzmann p) E)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Height tail from a multiplicative barrier**, for every peeling algorithm by layers. -/
theorem measure_height_le_barrier (hR : ReachableRegions) {p : ℕ} (hp : 1 ≤ p)
    (hstep : PeelingStepAssumptions p) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ m, 0 ≤ weight m)
    (hbar : BarrierStep C) {a : ℝ} (ha : 0 < a)
    (A : PeelingAlgorithm) (hA : A.IsLayers) :
    boltzmann p {T | 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
      ENNReal.ofReal (barrier C a p 0) := by
  let s : ℕ → Set Triangulation := fun n => {T | ¬A.CostsBelow a n T}
  have hmono : Monotone s := by
    intro i j hij T hT hb
    exact hT fun k hk => hb k (hk.trans hij)
  calc
    boltzmann p {T | 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤ boltzmann p (⋃ n, s n) := by
      apply measure_mono
      intro T hT
      obtain ⟨n, hn⟩ := exists_not_costsBelow_of_height hR hA hT
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    _ ≤ ENNReal.ofReal (barrier C a p 0) := by
      exact le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
        (Eventually.of_forall fun n => measure_not_costsBelow_le hR hp hstep hC hW hbar ha A n)

/-- The root barrier is the promised fifth-power tail bound. -/
theorem measure_height_le_fifth (w : WeightAssumptions)
    (hstep : ∀ p, 1 ≤ p → PeelingStepAssumptions p)
    {C : ℝ} (hC : 0 ≤ C) (hbar : BarrierStep C) {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a)
    (A : PeelingAlgorithm) (hA : A.IsLayers) :
    boltzmann p {T | 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
      ENNReal.ofReal (C * w.C₀ * (p : ℝ) ^ 2 * √p / a ^ 5) := by
  have hW (m : ℕ) : 0 ≤ weight m := by
    by_cases hm : m = 0
    · simp [weight, hm]
    · have hlow := (w.weight_bounds (Nat.one_le_iff_ne_zero.mpr hm)).1
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hpos : 0 < w.c₀ * (m : ℝ) ^ 2 * √m :=
        mul_pos (mul_pos w.c₀_pos (pow_pos hmpos 2)) (Real.sqrt_pos.mpr hmpos)
      exact hpos.le.trans hlow
  calc
    boltzmann p {T | 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
        ENNReal.ofReal (barrier C a p 0) :=
      measure_height_le_barrier PeelingD2.reachableRegions hp (hstep p hp) hC hW hbar ha A hA
    _ ≤ ENNReal.ofReal (C * weight p / a ^ 5) := by
      apply ENNReal.ofReal_le_ofReal
      simp [barrier, not_le_of_gt ha]
    _ ≤ ENNReal.ofReal (C * w.C₀ * (p : ℝ) ^ 2 * √p / a ^ 5) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (pow_nonneg ha.le 5)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (w.weight_bounds hp).2 hC

/-- The same tail bound after choosing a peeling algorithm by layers. -/
theorem measure_height_le_fifth_exists (w : WeightAssumptions)
    (hstep : ∀ p, 1 ≤ p → PeelingStepAssumptions p) {C : ℝ} (hC : 0 ≤ C)
    (hbar : BarrierStep C) {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) :
    boltzmann p {T | 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
      ENNReal.ofReal (C * w.C₀ * (p : ℝ) ^ 2 * √p / a ^ 5) := by
  obtain ⟨A, hA⟩ := layersExist 0
  exact measure_height_le_fifth w hstep hC hbar hp ha A hA

/-- **Height tail in terms of `h`**, with no mention of a peeling algorithm. For `h ≤ 2` the
bound is absorbed into the constant; for `h > 2` put `a = h - 1` in the previous theorem. -/
theorem measure_height_ge_le_fifth (w : WeightAssumptions)
    (hstep : ∀ p, 1 ≤ p → PeelingStepAssumptions p) {C : ℝ} (hC : 0 ≤ C)
    (hbar : BarrierStep C) {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    boltzmann p {T | h ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
      ENNReal.ofReal (32 * max 1 (C * w.C₀) * (p : ℝ) ^ 2 * √p / h ^ 5) := by
  let _ := boltzmannProbability p hp
  let K : ℝ := C * w.C₀
  have hK : 0 ≤ K := mul_nonneg hC w.C₀_pos.le
  have hp2 : 1 ≤ (p : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hps : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr hp1
  have hpp : 1 ≤ (p : ℝ) ^ 2 * √p := by
    have := mul_le_mul hp2 hps (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ (p : ℝ) ^ 2)
    simpa using this
  by_cases h2 : h ≤ 2
  · have hh5 : h ^ 5 ≤ 32 := by
      calc h ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ hh.le h2 5
        _ = 32 := by norm_num
    have hnum : 1 ≤ max 1 K * ((p : ℝ) ^ 2 * √p) := by
      calc 1 ≤ (p : ℝ) ^ 2 * √p := hpp
        _ ≤ max 1 K * ((p : ℝ) ^ 2 * √p) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    calc
      boltzmann p {T | h ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (32 * max 1 K * (p : ℝ) ^ 2 * √p / h ^ 5) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (pow_pos hh 5)]
        calc
          1 * h ^ 5 = h ^ 5 := one_mul _
          _ ≤ 32 := hh5
          _ ≤ 32 * max 1 K * (p : ℝ) ^ 2 * √p := by nlinarith [hnum]
  · have ha : 0 < h - 1 := by linarith
    have hev : boltzmann p {T | h ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
        ENNReal.ofReal (K * (p : ℝ) ^ 2 * √p / (h - 1) ^ 5) := by
      have hbase := measure_height_le_fifth_exists w hstep hC hbar hp ha
      rw [show 1 + (h - 1) = h by ring] at hbase
      exact hbase
    apply hev.trans (ENNReal.ofReal_le_ofReal _)
    rw [div_le_div_iff₀ (pow_pos ha 5) (pow_pos hh 5)]
    have hpows : h ^ 5 ≤ 32 * (h - 1) ^ 5 := by
      calc h ^ 5 ≤ (2 * (h - 1)) ^ 5 := pow_le_pow_left₀ hh.le (by linarith) 5
        _ = 32 * (h - 1) ^ 5 := by ring
    have hX : 0 ≤ K * (p : ℝ) ^ 2 * √p := by positivity
    have hKmax : K ≤ max 1 K := le_max_right _ _
    have hXle : K * (p : ℝ) ^ 2 * √p ≤ max 1 K * (p : ℝ) ^ 2 * √p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmax (sq_nonneg _))
        (Real.sqrt_nonneg _)
    have hfirst : K * (p : ℝ) ^ 2 * √p * h ^ 5 ≤
        K * (p : ℝ) ^ 2 * √p * (32 * (h - 1) ^ 5) :=
      mul_le_mul_of_nonneg_left hpows hX
    exact hfirst.trans (by nlinarith [mul_le_mul_of_nonneg_right hXle (pow_nonneg ha.le 5)])

end HeightTail
end PlanarMapsGrowthFragmentations
