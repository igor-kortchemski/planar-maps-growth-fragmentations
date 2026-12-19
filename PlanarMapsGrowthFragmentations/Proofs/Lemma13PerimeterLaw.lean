/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Filtration
public import PlanarMapsGrowthFragmentations.Results.LocallyLargestChain
public import PlanarMapsGrowthFragmentations.Results.Proposition9
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Marginal law of the root-twig perimeter
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 LocallyLargestChainNode MartingaleNode

/-- The daughter mark is measurable, by stabilization of the finite trace. -/
theorem measurable_daughterSize {A : PeelingAlgorithm} (hA : A.IsLayers) (i : ℕ) :
    Measurable fun T => A.daughterSize T [] i := by
  let F (n : ℕ) (T : Triangulation) := (((trace A T n).2[i]?).map Prod.snd).getD 0
  have hm (n : ℕ) : Measurable (F n) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.mono _ (A.filtration.le n)
    apply stronglyMeasurable_history measurableSet_history A n
    rintro T U ⟨f, hf⟩
    simp [F, trace_iso A hf]
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro T
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_trace_index hA T).eventually (eventually_gt_atTop i)] with n hn
  change i < (trace A T n).2.length at hn
  simp [F, (trace_spec A T n).2.2 i hn, rootMark]

private theorem markedKernel_zero_of_ge {p q d : ℕ} (h : p + 2 ≤ d) :
    markedKernel p (q, d) = 0 := by
  have hd : d ≠ 0 := by omega
  by_cases hp : p = 0
  · simp [markedKernel, hp, hd]
  rw [markedKernel, ite_eq_right hp]
  simp only [Prod.mk.injEq, hd, and_false, ite_false, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  rw [ite_eq_right]
  rintro h
  have hh := h.2
  have hk' := Finset.mem_range.mp hk
  omega

/-- Marginalizing the daughter marks in the marked root-twig law gives the perimeter kernel. -/
theorem isLargestCycleChain_root {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ} (hp : 1 ≤ p) :
    IsLargestCycleChain (boltzmann p) p (fun T i => (A.cycle T [] i).length) := by
  refine ⟨fun i => (measurable_rootState hA i).fst, ?_⟩
  intro n x hx
  let extend (y : Fin n → ℕ) (i : ℕ) : ℕ := if hi : i < n then y ⟨i, hi⟩ else 0
  let B : Set Triangulation := {T | ∀ i ≤ n, (A.cycle T [] i).length = x i}
  let E (y : Fin n → ℕ) : Set Triangulation :=
    B ∩ {T | ∀ i : Fin n, A.daughterSize T [] i = y i}
  have hB : MeasurableSet B := by
    change MeasurableSet {T | ∀ i : ℕ, i ≤ n → (A.cycle T [] i).length = x i}
    rw [show {T : Triangulation | ∀ i : ℕ, i ≤ n → (A.cycle T [] i).length = x i} =
      ⋂ i : Fin (n + 1), {T | (A.cycle T [] i).length = x i} by
        ext T
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h i => h i (by have := i.isLt; omega),
          fun h i hi => h ⟨i, by omega⟩⟩]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((measurable_rootState hA i).fst) measurable_const
  have hm (y : Fin n → ℕ) : MeasurableSet (E y) := by
    refine hB.inter ?_
    rw [show {T : Triangulation | ∀ i : Fin n, A.daughterSize T [] i = y i} =
      ⋂ i : Fin n, {T | A.daughterSize T [] i = y i} by ext T; simp]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_daughterSize hA i)
      measurable_const
  have hd : Pairwise fun y z => Disjoint (E y) (E z) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro T hy hz
    exact hyz (funext fun i => (hy.2 i).symm.trans (hz.2 i))
  have hu : B = ⋃ y : Fin n → ℕ, E y := by
    ext T
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨fun i => A.daughterSize T [] i, h, fun _ => rfl⟩, fun ⟨_, hy, _⟩ => hy⟩
  have he (y : Fin n → ℕ) : boltzmann p (E y) =
      ENNReal.ofReal (∏ i : Fin n, markedKernel (x i) (x (i + 1), y i)) := by
    have H := locallyLargestChain A (fun T _ hn => IsLayers.holes_of_next_none hA hn)
      p hp n x (extend y) hx
    have hset : E y = {T | (∀ i ≤ n, (A.cycle T [] i).length = x i) ∧
        ∀ i < n, A.daughterSize T [] i = extend y i} := by
      ext T
      change (_ ∧ _) ↔ (_ ∧ _)
      refine and_congr_right fun _ => ?_
      exact ⟨fun h i hi => by simpa [extend, hi] using h ⟨i, hi⟩,
        fun h i => by simpa [extend, i.isLt] using h i i.isLt⟩
    rw [hset, H, ← Fin.prod_univ_eq_prod_range]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [extend, i.isLt]
  let e : (∀ i : Fin n, Fin (x i + 2)) ↪ (Fin n → ℕ) :=
    ⟨fun y i => y i, fun y z h => funext fun i => Fin.ext (congrFun h i)⟩
  have hsupport (y : Fin n → ℕ) (hy : y ∉ Finset.univ.map e) :
      ENNReal.ofReal (∏ i : Fin n, markedKernel (x i) (x (i + 1), y i)) = 0 := by
    have hex : ∃ i : Fin n, x i + 2 ≤ y i := by
      by_contra! h
      exact hy (Finset.mem_map.mpr ⟨fun i => ⟨y i, h i⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (markedKernel_zero_of_ge hi), ENNReal.ofReal_zero]
  change boltzmann p B = _
  rw [hu, measure_iUnion hd hm]
  simp_rw [he]
  rw [tsum_eq_sum hsupport, Finset.sum_map, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    change (∑ y : (i : Fin n) → Fin (x i + 2),
      ∏ i : Fin n, markedKernel (x i) (x ((i : ℕ) + 1), y i)) = _
    rw [← Fintype.prod_sum (fun (i : Fin n) (d : Fin (x i + 2)) =>
      markedKernel (x i) (x (i + 1), d))]
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp only [kernel]
    exact Fin.sum_univ_eq_sum_range (fun d => markedKernel (x i) (x ((i : ℕ) + 1), d)) _
  · intro y _
    exact Finset.prod_nonneg fun i _ => K1Weights.markedKernel_nonneg partitionFunction _ _

/-- The normalized perimeter path used in Proposition 9 and Lemma 13. -/
noncomputable def rootPerimeterPath (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation)
    (t : ℝ≥0) : ℝ :=
  ((A.cycle T [] ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊).length : ℝ) / p

/-- The normalized root-perimeter paths are measurable and càdlàg. -/
theorem aePath_rootPerimeterPath {A : PeelingAlgorithm} (hA : A.IsLayers) (p : ℕ) :
    AEPath (boltzmann p) (rootPerimeterPath A p) := by
  refine ⟨fun t => ?_, ae_of_all _ fun T => ?_⟩
  · exact ((measurable_of_countable (fun k : ℕ => (k : ℝ) / p)).comp
      (measurable_rootState hA ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊).fst).aemeasurable
  · exact SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ (3 / 2 : ℝ))
      (fun i => ((A.cycle T [] i).length : ℝ) / p)

private theorem constant_zero_chain {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsLargestCycleChain μ 0 (fun _ _ => 0) := by
  refine ⟨fun _ => measurable_const, fun n x hx => ?_⟩
  have hk (q : ℕ) : kernel 0 q = if q = 0 then 1 else 0 := by
    by_cases hq : q = 0
    · subst q
      norm_num [kernel, markedKernel]
    · simp [kernel, markedKernel, hq, Prod.ext_iff]
  by_cases hx' : ∀ i ≤ n, x i = 0
  · have hprod : ∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hh := Finset.mem_range.mp hi
      simp [hx' i hh.le, hx' (i + 1) (by omega), hk]
    have hu : {ω : Ω | ∀ i ≤ n, 0 = x i} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun i hi => (hx' i hi).symm
    rw [hu, hprod, measure_univ, ENNReal.ofReal_one]
  · have he : ∃ i : ℕ, i ≤ n ∧ x i ≠ 0 := by push Not at hx'; exact hx'
    let j := Nat.find he
    have hj : j ≤ n ∧ x j ≠ 0 := Nat.find_spec he
    have hjpos : 0 < j := by by_contra! h; exact hj.2 (by simpa [show j = 0 by omega] using hx)
    have hprev : x (j - 1) = 0 := by
      by_contra h
      exact Nat.find_min he (show j - 1 < j by omega) ⟨by omega, h⟩
    have hh : kernel (x (j - 1)) (x ((j - 1) + 1)) = 0 := by
      simp [hprev, show j - 1 + 1 = j by omega, hk, hj.2]
    have he : {ω : Ω | ∀ i ≤ n, 0 = x i} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hj.2 (h j hj.1).symm
    have hprod : ∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)) = 0 :=
      Finset.prod_eq_zero (f := fun i => kernel (x i) (x (i + 1)))
        (Finset.mem_range.mpr (by omega : j - 1 < n)) hh
    rw [he, measure_empty, hprod,
      ENNReal.ofReal_zero]

/-- Proposition 9 applied to the unmarked root-twig chain. -/
theorem tendstoInLaw_rootPerimeterPath {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    TendstoInLaw atTop boltzmann (rootPerimeterPath A) μ
      (fun ω t => cellXTilde (ξ ω) (2 * tTri * t)) := by
  have hnon : Nonempty Triangulation := by
    let := boltzmannProbability 1 (by omega)
    by_contra! h
    have he : (univ : Set Triangulation) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun T _ => (h.false T).elim)
    have hh := measure_univ (μ := boltzmann 1)
    rw [he, measure_empty] at hh
    exact zero_ne_one hh
  let T₀ := Classical.choice hnon
  let P (p : ℕ) : Measure Triangulation := if p = 0 then Measure.dirac T₀ else boltzmann p
  let L (p : ℕ) (T : Triangulation) (i : ℕ) : ℕ :=
    if p = 0 then 0 else (A.cycle T [] i).length
  let (p : ℕ) : IsProbabilityMeasure (P p) := by
    by_cases hp : p = 0
    · change IsProbabilityMeasure (if p = 0 then Measure.dirac T₀ else boltzmann p)
      rw [ite_eq_left hp]
      infer_instance
    · simpa [P, hp] using boltzmannProbability p (by omega)
  have hc (p : ℕ) : IsLargestCycleChain (P p) p (L p) := by
    by_cases hp : p = 0
    · subst p
      simpa only [L, ite_true] using constant_zero_chain (P 0)
    · simpa only [P, L, hp, ite_false] using isLargestCycleChain_root hA
        (show 1 ≤ p by omega)
  have h := proposition9 (fun _ => Triangulation) P L hc Ω μ ξ hξ
  apply tendstoInLawJoint_of_nat_add (fun p => aePath_rootPerimeterPath hA p)
    (fun _ => aemeasurable_const) 1
  unfold rootPerimeterPath
  simpa only [P, L, Nat.succ_ne_zero, ite_false, Function.comp_apply] using
    h.comp_tendsto (tendsto_add_atTop_nat 1)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
