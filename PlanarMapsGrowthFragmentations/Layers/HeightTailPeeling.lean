/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTailBarrier
public import PlanarMapsGrowthFragmentations.Layers.HeightTailProbability
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals

/-!
# The one-step Boltzmann identity for the stopped survival product
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace HeightTail
namespace T2b

open PeelingD2 PeelingAlgorithm WithHoles Proposition3Finite MartingaleNode

private theorem costsBelow_congr {A : PeelingAlgorithm} {T U : Triangulation} {a : ℝ} {n : ℕ}
    (h : (A.explore T n).Same (A.explore U n)) :
    A.CostsBelow a n T ↔ A.CostsBelow a n U := by
  apply forall_congr' fun i => forall_congr' fun hi => ?_
  have he := costPairs_eq_of_same reachableRegions (explore_same_of_le reachableRegions A h i hi)
  rw [← costPairs_map_snd, ← costPairs_map_snd, he]

private theorem meanNext_congr {A : PeelingAlgorithm} {T U : Triangulation} {n : ℕ}
    (F : ℕ → ℝ → ℝ) (h : (A.explore T n).Same (A.explore U n)) :
    meanNextCostProd A F n T = meanNextCostProd A F n U := by
  have hp := costPairs_eq_of_same reachableRegions h
  obtain ⟨f, hf⟩ := h
  have hn := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf
  cases hd : A.next T (A.explore T n) with
  | none => simp [meanNextCostProd, hd, hn, costProd, hp]
  | some d =>
    have hd' : A.next U (A.explore U n) = some (across f d) := by simpa [hd] using hn
    obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
    obtain ⟨R, hr⟩ := reachableRegions T _ (explore_reachable A T n)
    obtain ⟨R', hr'⟩ := reachableRegions U _ (explore_reachable A U n)
    obtain ⟨L, Q, hh⟩ := List.append_of_mem hc
    have hh' : (A.explore U n).holes = L.map (List.map (across f)) ++
        c.map (across f) :: Q.map (List.map (across f)) := by
      rw [hf.holes, hh, List.map_append, List.map_cons]
    have hi : peeledIndex (A.explore U n) (across f d) = peeledIndex (A.explore T n) d := by
      rw [peeledIndex_eq hr hh hdc, peeledIndex_eq hr' hh' (List.mem_map_of_mem hdc),
        List.length_map]
    simp [meanNextCostProd, hd, hd', hi, hp]

private theorem factors_prod_mem_Icc {X : Type*} (L : List X) {f : X → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : (L.map f).prod ∈ Icc (0 : ℝ) 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (hf x).1 ih.1, by
      simpa using mul_le_mul (hf x).2 ih.2 ih.1 zero_le_one⟩

private theorem costBelow_mem_Icc (A : PeelingAlgorithm) {F : ℕ → ℝ → ℝ}
    (hF : ∀ m y, F m y ∈ Icc (0 : ℝ) 1) (a : ℝ) (n : ℕ) (T : Triangulation) :
    A.costProdBelow a F n T ∈ Icc (0 : ℝ) 1 := by
  unfold costProdBelow
  split
  · exact factors_prod_mem_Icc _ (fun x : ℕ × ℝ => hF x.1 x.2)
  · simp

private theorem stoppedMean_mem_Icc (A : PeelingAlgorithm) {F : ℕ → ℝ → ℝ}
    (hF : ∀ m y, F m y ∈ Icc (0 : ℝ) 1) (a : ℝ) (n : ℕ) (T : Triangulation) :
    stoppedMeanNextCostProd A a F n T ∈ Icc (0 : ℝ) 1 := by
  unfold stoppedMeanNextCostProd
  split
  · unfold meanNextCostProd
    split
    · exact factors_prod_mem_Icc _ (fun x : ℕ × ℝ => hF x.1 x.2)
    · rename_i d hd
      obtain ⟨c, y, _, _, _, _, hx, _⟩ := exists_peeled_pair reachableRegions hd
      rw [hx]
      have h := factors_prod_mem_Icc
        ((A.costPairs T n).eraseIdx (peeledIndex (A.explore T n) d))
        (fun x : ℕ × ℝ => hF x.1 x.2)
      have hm := (costPairs_pos (List.mem_of_getElem? hx)).1
      have hΦ (l : List ℕ) := factors_prod_mem_Icc l (fun k => hF k (y + stepCost c.length k))
      have h0 := stepMean_nonneg weights hm fun l => (hΦ l).1
      have h1 := (stepMean_mono weights hm fun l => (hΦ l).2).trans_eq (weights.mean_one hm)
      exact ⟨mul_nonneg h.1 h0, by simpa using mul_le_mul h.2 h1 h0 zero_le_one⟩
  · simp

private theorem stronglyMeasurable_costBelow (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ)
    (a : ℝ) (n : ℕ) : StronglyMeasurable (fun T => A.costProdBelow a F n T) := by
  apply StronglyMeasurable.mono _ (A.filtration.le n)
  apply stronglyMeasurable_history measurableSet_history A n
  intro T U h
  have hh := costsBelow_congr (a := a) h
  by_cases ht : A.CostsBelow a n T
  · simp [costProdBelow, costProd, ht, hh.mp ht, costPairs_eq_of_same reachableRegions h]
  · have hu : ¬ A.CostsBelow a n U := fun hu => ht (hh.mpr hu)
    simp [costProdBelow, ht, hu]

private theorem stronglyMeasurable_stoppedMean (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ)
    (a : ℝ) (n : ℕ) : StronglyMeasurable (fun T => stoppedMeanNextCostProd A a F n T) := by
  apply StronglyMeasurable.mono _ (A.filtration.le n)
  apply stronglyMeasurable_history measurableSet_history A n
  intro T U h
  have hh := costsBelow_congr (a := a) h
  by_cases ht : A.CostsBelow a n T
  · simp [stoppedMeanNextCostProd, ht, hh.mp ht, meanNext_congr F h]
  · have hu : ¬ A.CostsBelow a n U := fun hu => ht (hh.mpr hu)
    simp [stoppedMeanNextCostProd, ht, hu]

private def eventEquiv (m : ℕ) :
    {e // Admissible m e} ≃ ({_u : Unit // m = 2} ⊕ (Unit ⊕ Fin m)) where
  toFun
    | ⟨.close, h⟩ => .inl ⟨(), h⟩
    | ⟨.grow, _⟩ => .inr (.inl ())
    | ⟨.split k, h⟩ => .inr (.inr ⟨k, h⟩)
  invFun
    | .inl u => ⟨.close, u.property⟩
    | .inr (.inl _) => ⟨.grow, trivial⟩
    | .inr (.inr k) => ⟨.split k, k.isLt⟩
  left_inv := by rintro ⟨e, he⟩; cases e <;> rfl
  right_inv := by rintro (⟨⟨⟩, _⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (m : ℕ) (F : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible m e}, F e.val) =
      F .grow + (∑ k ∈ Finset.range m, F (.split k)) + (if m = 2 then F .close else 0) := by
  classical
  rw [← (eventEquiv m).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [eventEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_unique,
    Fin.sum_univ_eq_sum_range (fun k => F (.split k)) m]
  rw [add_comm]
  congr 1
  split_ifs with h
  · let : Unique {_u : Unit // m = 2} := ⟨⟨(), h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.sum_unique _
  · let : IsEmpty {_u : Unit // m = 2} := ⟨fun u => h u.property⟩
    exact Finset.sum_of_isEmpty _

private theorem childLengths_eq (m : ℕ) (e : Event) :
    childLengths m e = replacementPerimeters m e := by cases e <;> rfl

private theorem mean_eq_tsum (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 ≤ r)
    (Φ : List ℕ → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) :
    (∑' e : {e // Admissible m e}, ENNReal.ofReal (eventWeight m e.val) *
      ENNReal.ofReal (Φ (replacementPerimeters m e.val) * r)) =
      ENNReal.ofReal (r * stepMean m Φ) := by
  classical
  rw [tsum_events m (fun e => ENNReal.ofReal (eventWeight m e) *
    ENNReal.ofReal (Φ (replacementPerimeters m e) * r))]
  have hg (b : ℝ) (hb : 0 ≤ b) (l : List ℕ) :
      ENNReal.ofReal b * ENNReal.ofReal (Φ l * r) =
        ENNReal.ofReal (b * Φ l) * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul (hΦ _), ENNReal.ofReal_mul hb, mul_assoc]
  have hsplit (k : ℕ) (hk : k ∈ Finset.range m) :=
    hg (bSplit m k) (weights.bSplit_nonneg hm (Finset.mem_range.mp hk)) [k + 1, m - k]
  simp only [eventWeight, replacementPerimeters]
  rw [hg _ (weights.bNew_nonneg hm), Finset.sum_congr rfl hsplit, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun k hk =>
      mul_nonneg (weights.bSplit_nonneg hm (Finset.mem_range.mp hk)) (hΦ _)),
    ← add_mul, ← ENNReal.ofReal_add (mul_nonneg (weights.bNew_nonneg hm) (hΦ _))
      (Finset.sum_nonneg fun k hk =>
        mul_nonneg (weights.bSplit_nonneg hm (Finset.mem_range.mp hk)) (hΦ _)),
    ENNReal.ofReal_mul hr, stepMean, mul_comm (ENNReal.ofReal r)]
  split_ifs with he
  · rw [hg _ weights.bClose_nonneg, ← add_mul, ← ENNReal.ofReal_add]
    · exact add_nonneg (mul_nonneg (weights.bNew_nonneg hm) (hΦ _))
        (Finset.sum_nonneg fun k hk =>
          mul_nonneg (weights.bSplit_nonneg hm (Finset.mem_range.mp hk)) (hΦ _))
    · exact mul_nonneg weights.bClose_nonneg (hΦ _)
  · simp

private theorem middle_append (L M R : List ℕ) :
    ((L ++ M ++ R).drop L.length).take ((L ++ M ++ R).length - L.length - R.length) = M := by
  have he : (L ++ M ++ R).length - L.length - R.length = M.length := by
    simp only [List.length_append]
    omega
  rw [he, List.append_assoc]
  simp

private theorem local_step (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ m y, F m y ∈ Icc (0 : ℝ) 1)
    (a : ℝ) (hz : ∀ m y, a ≤ y → F m y = 0) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (A.costProdBelow a F (n + 1) U) ∂boltzmann T.perimeter) =
      ∫⁻ U in S, ENNReal.ofReal (stoppedMeanNextCostProd A a F n U) ∂boltzmann T.perimeter := by
  classical
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  have hm := nullMeasurableSet_history T.perimeter A T n
  change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
  have hmean : (fun U => ENNReal.ofReal (stoppedMeanNextCostProd A a F n U)) =ᵐ[
      (boltzmann T.perimeter).restrict S]
      fun _ => ENNReal.ofReal (stoppedMeanNextCostProd A a F n T) := by
    apply (ae_restrict_iff'₀ hm).mpr
    exact Filter.Eventually.of_forall fun U hU => by
      simp only [stoppedMeanNextCostProd, costsBelow_congr (a := a) hU, meanNext_congr F hU]
  rw [lintegral_congr_ae hmean, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  by_cases hb : A.CostsBelow a n T
  · rw [stoppedMeanNextCostProd, ite_eq_left hb]
    cases hn : A.next T (A.explore T n) with
    | none =>
      have he : (fun U => ENNReal.ofReal (A.costProdBelow a F (n + 1) U)) =ᵐ[
          (boltzmann T.perimeter).restrict S] fun _ => ENNReal.ofReal (A.costProd F n T) := by
        apply (ae_restrict_iff'₀ hm).mpr
        refine Filter.Eventually.of_forall fun U hU => ?_
        have hbelow := (costsBelow_congr hU).mp hb
        have hp := costPairs_eq_of_same reachableRegions hU
        obtain ⟨f, hf⟩ := hU
        have hnone : A.next U (A.explore U n) = none := by
          rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
          rfl
        change ENNReal.ofReal (A.costProdBelow a F (n + 1) U) =
          ENNReal.ofReal (A.costProd F n T)
        rw [costProdBelow_succ (fun k _ z => hz k z), ite_eq_left hbelow,
          costProd_succ_of_none hnone]
        simp [costProd, hp]
      rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ,
        meanNextCostProd, hn, mul_comm]
    | some d =>
      obtain ⟨c, y, hc, hd, _, _, hx, _⟩ := exists_peeled_pair reachableRegions hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      let i := peeledIndex (A.explore T n) c[k]
      let r := (((A.costPairs T n).eraseIdx i).map fun x => F x.1 x.2).prod
      let Φ (l : List ℕ) := (l.map fun k => F k (y + stepCost c.length k)).prod
      let G (q : List ℕ) :=
        ENNReal.ofReal (Φ ((q.drop L.length).take (q.length - L.length - R.length)) * r)
      have hG : (fun U => ENNReal.ofReal (A.costProdBelow a F (n + 1) U)) =ᵐ[
          (boltzmann T.perimeter).restrict S]
          fun U => G ((A.explore U (n + 1)).holes.map List.length) := by
        apply (ae_restrict_iff'₀ hm).mpr
        refine Filter.Eventually.of_forall fun U hU => ?_
        have hbelow := (costsBelow_congr hU).mp hb
        have hp := costPairs_eq_of_same reachableRegions hU
        obtain ⟨f, hf⟩ := hU
        let b := across f
        let c' := c.map b
        let L' := L.map (List.map b)
        let R' := R.map (List.map b)
        have hnext : A.next U (A.explore U n) = some (b c[k]) := by
          rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
          rfl
        obtain ⟨regions, hr⟩ := reachableRegions U _ (explore_reachable A U n)
        obtain ⟨regionsT, hrT⟩ := reachableRegions T _ (explore_reachable A T n)
        have hh' : (A.explore U n).holes = L' ++ c' :: R' := by
          simp [hf.holes, hh, L', c', R', b]
        have hd' : b c[k] ∈ c' := List.mem_map_of_mem hd
        have hc' : c' ∈ (A.explore U n).holes := by simp [hh']
        have hi : peeledIndex (A.explore U n) (b c[k]) = i := by
          rw [peeledIndex_eq hr hh' hd', show i = L.length from peeledIndex_eq hrT hh hd]
          exact List.length_map _
        have hx' : (A.costPairs U n)[peeledIndex (A.explore U n) (b c[k])]? =
            some (c.length, y) := by rwa [hi, ← hp]
        change ENNReal.ofReal (A.costProdBelow a F (n + 1) U) =
          G ((A.explore U (n + 1)).holes.map List.length)
        rw [costProdBelow_succ (fun k _ z => hz k z), ite_eq_left hbelow,
          (costProd_succ reachableRegions hnext hx').2, hi, ← hp,
          explore_succ_of_next A U n hnext, peel_holes_append hr hh' hd',
          peeledEvent_eq hr hc' hd', List.map_append, List.map_append,
          peelHole_lengths hd']
        simp only [G, Φ, r, L', R', c', List.map_map, List.length_map]
        rw [show (L.map (List.length ∘ List.map b)) = L.map List.length by simp,
          show (R.map (List.length ∘ List.map b)) = R.map List.length by simp]
        simpa only [List.length_map] using congrArg (fun l =>
          ENNReal.ofReal (Φ l * r))
          (middle_append (L.map List.length) (childLengths c.length (event (b c[k])
            (after (b c[k]) c'))) (R.map List.length)).symm
      rw [lintegral_congr_ae hG, one_step_lintegral reachableRegions A hh hk hn G]
      simp only [meanNextCostProd, hn, hx]
      have hsub (l : List ℕ) : G (L.map List.length ++ l ++ R.map List.length) =
          ENNReal.ofReal (Φ l * r) := by
        simpa only [G, List.length_map] using congrArg (fun l => ENNReal.ofReal (Φ l * r))
          (middle_append (L.map List.length) l (R.map List.length))
      simp only [hsub]
      rw [mean_eq_tsum _ (Nat.zero_lt_of_lt hk) r
        (factors_prod_mem_Icc _ (fun x : ℕ × ℝ => hF x.1 x.2)).1 Φ
        (fun l => (factors_prod_mem_Icc l (fun k => hF k (y + stepCost c.length k))).1)]
  · rw [stoppedMeanNextCostProd, ite_eq_right hb, ENNReal.ofReal_zero, mul_zero]
    have he : (fun U => ENNReal.ofReal (A.costProdBelow a F (n + 1) U)) =ᵐ[
        (boltzmann T.perimeter).restrict S] fun _ => 0 := by
      apply (ae_restrict_iff'₀ hm).mpr
      refine Filter.Eventually.of_forall fun U hU => ?_
      change ENNReal.ofReal (A.costProdBelow a F (n + 1) U) = 0
      rw [costProdBelow_succ (fun k _ z => hz k z),
        ite_eq_right (fun h => hb ((costsBelow_congr hU).mpr h)), ENNReal.ofReal_zero]
    rw [lintegral_congr_ae he, lintegral_zero]

/-- The stopped survival product obeys the Boltzmann one-step identity. -/
theorem peelingStepAssumptions (p : ℕ) (hp : 1 ≤ p) : PeelingStepAssumptions p := by
  let := boltzmannProbability p hp
  have hi {F : Triangulation → ℝ} (hm : StronglyMeasurable F)
      (hF : ∀ T, F T ∈ Icc (0 : ℝ) 1) : Integrable F (boltzmann p) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun T => by
      rw [Real.norm_of_nonneg (hF T).1]
      exact (hF T).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A a n
    obtain ⟨I, hI, U, he⟩ := eq_iUnion_history A n
      {T | ¬ A.CostsBelow a n T} fun _ _ h => not_congr (costsBelow_congr h)
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_history A (U i) n
  · intro A F a n hF
    exact hi (stronglyMeasurable_costBelow A F a n) (costBelow_mem_Icc A hF a n)
  · intro A F a n hF
    exact hi (stronglyMeasurable_stoppedMean A F a n) (stoppedMean_mem_Icc A hF a n)
  · intro A F a n hF hz
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun T => (costBelow_mem_Icc A hF a (n + 1) T).1)
      (stronglyMeasurable_costBelow A F a (n + 1)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun T => (stoppedMean_mem_Icc A hF a n T).1)
        (stronglyMeasurable_stoppedMean A F a n).aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    have hu : MeasurableSet[A.filtration n] (univ : Set Triangulation) := MeasurableSet.univ
    simpa only [Measure.restrict_univ] using setLIntegral_eq_of_history A n p
      (fun T => ENNReal.ofReal (A.costProdBelow a F (n + 1) T))
      (fun T => ENNReal.ofReal (stoppedMeanNextCostProd A a F n T))
      (fun T _ hT => by simpa only [hT] using local_step A T n F hF a hz) hu

/-- Uniform fifth-power height tail for finite Boltzmann triangulations. -/
theorem boltzmann_height_tail : ∃ K : ℝ, 0 ≤ K ∧
    ∀ p : ℕ, 1 ≤ p → ∀ h : ℝ, 0 < h →
      boltzmann p {T | h ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
        ENNReal.ofReal (K * (p : ℝ) ^ 2 * √(p : ℝ) / h ^ 5) := by
  obtain ⟨A, hA, hs⟩ := exists_barrierStep weights
  refine ⟨32 * max 1 (A * weights.C₀), by positivity, fun p hp h hh => ?_⟩
  exact measure_height_ge_le_fifth weights peelingStepAssumptions hA hs hp hh

end T2b
end HeightTail
end PlanarMapsGrowthFragmentations
