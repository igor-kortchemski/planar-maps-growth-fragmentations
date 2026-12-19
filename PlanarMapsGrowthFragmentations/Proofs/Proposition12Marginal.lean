/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.LocallyLargestChain
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Tail
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Marginalizing the daughter marks of the root-twig chain
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open LocallyLargestChainNode PeelingD2

private theorem markedKernel_nonneg (m q d : ℕ) : 0 ≤ markedKernel m (q, d) := by
  by_cases hm : m = 0
  · subst m
    simp [markedKernel, apply_ite]
  · rw [markedKernel, ite_eq_right hm]
    apply add_nonneg
    · apply add_nonneg
      · split
        · exact Proposition3Finite.eventWeight_nonneg (Nat.pos_of_ne_zero hm)
            (E := .grow) trivial
        · exact le_rfl
      · split
        · rename_i h
          exact Proposition3Finite.eventWeight_nonneg (Nat.pos_of_ne_zero hm)
            (E := .close) h.1
        · exact le_rfl
    · apply Finset.sum_nonneg
      intro k hk
      split
      · exact Proposition3Finite.eventWeight_nonneg (Nat.pos_of_ne_zero hm)
          (E := .split k) (Finset.mem_range.mp hk)
      · exact le_rfl

private theorem markedKernel_eq_zero_of_large (m q d : ℕ) (hd : m + 2 ≤ d) :
    markedKernel m (q, d) = 0 := by
  have hd0 : d ≠ 0 := by omega
  unfold markedKernel
  simp only [Prod.mk.injEq, hd0, and_false, ite_false, add_zero, zero_add]
  split
  · rfl
  · apply Finset.sum_eq_zero
    intro k hk
    have hne : d ≠ min (k + 1) (m - k) := by
      have := min_le_right (k + 1) (m - k)
      omega
    simp [hne]

private theorem tsum_markedKernel (m q : ℕ) :
    ∑' d : ℕ, ENNReal.ofReal (markedKernel m (q, d)) = ENNReal.ofReal (kernel m q) := by
  rw [tsum_eq_sum (s := Finset.range (m + 2)), kernel,
    ENNReal.ofReal_sum_of_nonneg (fun d _ => markedKernel_nonneg m q d)]
  intro d hd
  rw [markedKernel_eq_zero_of_large m q d (Nat.le_of_not_gt (fun h => hd (Finset.mem_range.mpr h))),
    ENNReal.ofReal_zero]

private theorem tsum_prod_fin {n : ℕ} (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' v : Fin n → ℕ, ∏ i : Fin n, f i (v i)) = ∏ i : Fin n, ∑' d : ℕ, f i d := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

/-- Cylinder laws for the unmarked root perimeter follow from the marked root-twig law. -/
theorem measure_root_cylinder {A : PeelingAlgorithm}
    (hA : ∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = [])
    {p : ℕ} (hp : 1 ≤ p)
    (hL : ∀ i, AEMeasurable (fun T => (A.cycle T [] i).length) (boltzmann p))
    (hD : ∀ i, AEMeasurable (fun T => A.daughterSize T [] i) (boltzmann p))
    (n : ℕ) (x : ℕ → ℕ) (hx : x 0 = p) :
    boltzmann p {T | ∀ i ≤ n, (A.cycle T [] i).length = x i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, kernel (x i) (x (i + 1))) := by
  let S (v : Fin n → ℕ) : Set Triangulation := {T |
    (∀ i ≤ n, (A.cycle T [] i).length = x i) ∧ ∀ i : Fin n, A.daughterSize T [] i = v i}
  have he : {T | ∀ i ≤ n, (A.cycle T [] i).length = x i} = ⋃ v, S v := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨fun i => A.daughterSize T [] i, h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hm (v : Fin n → ℕ) : NullMeasurableSet (S v) (boltzmann p) := by
    have hs : S v = (⋂ i : ℕ, ⋂ _ : i ≤ n, (fun T => (A.cycle T [] i).length) ⁻¹' {x i}) ∩
        ⋂ i : Fin n, (fun T => A.daughterSize T [] i) ⁻¹' {v i} := by
      ext T
      simp [S]
    rw [hs]
    exact (NullMeasurableSet.iInter fun i => NullMeasurableSet.iInter fun _ =>
      (hL i).nullMeasurable (measurableSet_singleton _)).inter
        (NullMeasurableSet.iInter fun i => (hD i).nullMeasurable (measurableSet_singleton _))
  have hd : Pairwise (fun v w => Disjoint (S v) (S w)) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro T hv hw
    exact hvw (funext fun i => (hv.2 i).symm.trans (hw.2 i))
  have hmass (v : Fin n → ℕ) : boltzmann p (S v) =
      ∏ i : Fin n, ENNReal.ofReal (markedKernel (x i) (x (i + 1), v i)) := by
    let y (i : ℕ) := if hi : i < n then v ⟨i, hi⟩ else 0
    have hy : S v = {T | (∀ i ≤ n, (A.cycle T [] i).length = x i) ∧
        ∀ i < n, A.daughterSize T [] i = y i} := by
      ext T
      simp only [S, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h i hi => by simpa [y, hi] using h ⟨i, hi⟩,
        fun h i => by simpa [y, i.isLt] using h i i.isLt⟩
    rw [hy, locallyLargestChain A hA p hp n x y hx, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => markedKernel_nonneg _ _ _), ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [y, i.isLt]
  rw [he, measure_iUnion₀ (hd.mono fun _ _ h => h.aedisjoint) hm]
  simp_rw [hmass]
  rw [tsum_prod_fin (fun i d => ENNReal.ofReal (markedKernel (x i) (x (i + 1), d)))]
  simp_rw [tsum_markedKernel]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by
    exact Finset.sum_nonneg fun d _ => markedKernel_nonneg _ _ d)]
  exact Fin.prod_univ_eq_prod_range (fun i => ENNReal.ofReal (kernel (x i) (x (i + 1)))) n


private theorem aemeasurable_rootMark {A : PeelingAlgorithm}
    (hA : ∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = [])
    (p i : ℕ) : AEMeasurable (fun T => rootMark A T i) (boltzmann p) := by
  let f (n : ℕ) (T : Triangulation) := ((trace A T n).2[i]?).getD (0, 0)
  have hm (n : ℕ) : Measurable (f n) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.mono _ (A.filtration.le n)
    apply MartingaleNode.stronglyMeasurable_history MartingaleNode.measurableSet_history A n
    rintro T U ⟨e, he⟩
    dsimp only [f]
    rw [trace_iso A he]
  apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hm n).aemeasurable)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
  let := ht.1
  obtain ⟨k, hk⟩ : ∃ k, A.next T (A.explore T k) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using PeelingD2.stopTime_lt_top A T
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k + i + 1)] with m hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  have hl := trace_grows_after_exhaustion A (hA T k hk) hk l
  have he := (trace_spec A T (k + l)).2.2 i (show i < (trace A T (k + l)).2.length by omega)
  simp [f, he]

private theorem exhaustive_of_layers {A : PeelingAlgorithm} (hA : A.IsLayers) :
    ∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = [] := by
  intro T n hn
  have h := hA T n
  dsimp only at h
  rw [hn] at h
  simpa using h

/-- Under the Boltzmann law, the root perimeter has a measurable version with the
unmarked largest-cycle chain law. -/
theorem exists_rootCycleChain {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ} (hp : 1 ≤ p) :
    ∃ L : Triangulation → ℕ → ℕ, IsLargestCycleChain (boltzmann p) p L ∧
      ∀ᵐ T ∂boltzmann p, ∀ i, L T i = (A.cycle T [] i).length := by
  have he := exhaustive_of_layers hA
  have hL : ∀ i, AEMeasurable (fun T => (A.cycle T [] i).length) (boltzmann p) := by
    intro i
    cases i with
    | zero =>
      apply (aemeasurable_const (b := p)).congr
      filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
      change p = T.boundary.length
      rw [PeelingD2.length_boundary, hT.2]
    | succ i => exact measurable_fst.comp_aemeasurable (aemeasurable_rootMark he p i)
  have hD (i : ℕ) : AEMeasurable (fun T => A.daughterSize T [] i) (boltzmann p) :=
    measurable_snd.comp_aemeasurable (aemeasurable_rootMark he p i)
  let L (T : Triangulation) (i : ℕ) := (hL i).mk (fun U => (A.cycle U [] i).length) T
  have hmod : ∀ᵐ T ∂boltzmann p, ∀ i, L T i = (A.cycle T [] i).length :=
    ae_all_iff.2 fun i => (hL i).ae_eq_mk.symm
  refine ⟨L, ⟨fun i => (hL i).measurable_mk, ?_⟩, hmod⟩
  intro n x hx
  have heq : boltzmann p {T | ∀ i ≤ n, L T i = x i} =
      boltzmann p {T | ∀ i ≤ n, (A.cycle T [] i).length = x i} := by
    apply measure_congr
    filter_upwards [hmod] with T hT
    simp [hT]
  rw [heq, measure_root_cylinder he hp hL hD n x hx]

/-- The probability of a macroscopic excursion after a small root perimeter is cubic in
the ratio of the two thresholds. -/
theorem boltzmann_root_excursion_le {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ}
    (hp : 1 ≤ p) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    boltzmann p {T | (fun i => (A.cycle T [] i).length) ∈ lowThenHigh z y} ≤
      ENNReal.ofReal (18 * (z / y) ^ 3) := by
  let : IsProbabilityMeasure (boltzmann p) := boltzmannProbability p hp
  obtain ⟨L, hL, heq⟩ := exists_rootCycleChain hA hp
  have hm : boltzmann p {T | (fun i => (A.cycle T [] i).length) ∈ lowThenHigh z y} =
      boltzmann p (L ⁻¹' lowThenHigh z y) := by
    apply measure_congr
    filter_upwards [heq] with T hT
    change ((fun i => (A.cycle T [] i).length) ∈ lowThenHigh z y) = (L T ∈ lowThenHigh z y)
    rw [funext hT]
  rw [hm]
  exact chain_measure_lowThenHigh_cubic hL hz hy


/-- After sufficiently small entrances, the coupled root perimeters stay small almost surely,
provided the cubic bounds for the chosen cutoffs are summable at each positive target size. -/
theorem ae_smallRootExcursions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    {T : ℕ → Ω → Triangulation} (hT : ∀ n, Measurable (T n))
    (hlaw : ∀ n, μ.map (T n) = boltzmann (p n))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hs : Summable (fun n => (ε n) ^ 3)) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ i j : ℕ, i ≤ j → ((A.cycle (T n ω) [] i).length : ℝ) ≤ ε n * p n →
        ((A.cycle (T n ω) [] j).length : ℝ) / p n ≤ δ := by
  have hh (m : ℕ) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        (fun i => (A.cycle (T n ω) [] i).length) ∉
          lowThenHigh (ε n * p n) ((1 / ((m : ℝ) + 1)) * p n) := by
    let d : ℝ := 1 / ((m : ℝ) + 1)
    have hd : 0 < d := by dsimp [d]; positivity
    let B (n : ℕ) := {ω | (fun i => (A.cycle (T n ω) [] i).length) ∈
      lowThenHigh (ε n * p n) (d * p n)}
    have hb (n : ℕ) : μ (B n) ≤ ENNReal.ofReal ((18 / d ^ 3) * ε n ^ 3) := by
      obtain ⟨L, hL, heq⟩ := exists_rootCycleChain hA (hp n)
      have hbad : NullMeasurableSet {U | (fun i => (A.cycle U [] i).length) ∈
          lowThenHigh (ε n * p n) (d * p n)} (boltzmann (p n)) := by
        have hm : MeasurableSet (L ⁻¹' lowThenHigh (ε n * p n) (d * p n)) :=
          (measurableSet_lowThenHigh _ _).preimage (Measurable.of_eval hL.1)
        apply hm.nullMeasurableSet.congr
        filter_upwards [heq] with U hU
        change (L U ∈ lowThenHigh _ _) = ((fun i => (A.cycle U [] i).length) ∈ lowThenHigh _ _)
        rw [funext hU]
      rw [← hlaw n] at hbad
      change μ (T n ⁻¹' {U | (fun i => (A.cycle U [] i).length) ∈
        lowThenHigh (ε n * p n) (d * p n)}) ≤ _
      rw [← Measure.map_apply₀ (hT n).aemeasurable hbad, hlaw n]
      have hp0 : 0 < (p n : ℝ) := by exact_mod_cast hp n
      refine (boltzmann_root_excursion_le hA (hp n)
        (mul_nonneg (hε n) hp0.le) (mul_pos hd hp0)).trans_eq ?_
      congr 1
      rw [mul_div_mul_right _ _ hp0.ne', div_pow]
      ring
    have hsum : (∑' n, μ (B n)) ≠ ⊤ :=
      ne_of_lt ((ENNReal.tsum_le_tsum hb).trans_lt
        (lt_top_iff_ne_top.mpr (hs.mul_left (18 / d ^ 3)).tsum_ofReal_ne_top))
    exact ae_eventually_notMem hsum
  filter_upwards [ae_all_iff.2 hh] with ω hω δ hδ
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
  have he : 1 / ((m : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ (show 0 < (m : ℝ) + 1 by positivity)]
    have h := (div_le_iff₀ hδ).mp hm
    nlinarith
  filter_upwards [hω m] with n hn i j hij hi
  have hp0 : 0 < (p n : ℝ) := by exact_mod_cast hp n
  apply (div_le_iff₀ hp0).mpr
  exact (le_of_lt (by
    by_contra! h
    exact hn ⟨i, j, hij, hi, h⟩ :
    ((A.cycle (T n ω) [] j).length : ℝ) < (1 / ((m : ℝ) + 1)) * p n)).trans
      (mul_le_mul_of_nonneg_right he hp0.le)

end PlanarMapsGrowthFragmentations.Proposition12Node
