/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitExcursion
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Late tails along a subsequence of coupled careers
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

private theorem eventually_small_at_nat_of_j1 {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) {T : ℝ≥0} (h0 : ∀ t ≥ T, g t = 0) :
    ∃ k : ℕ, Tendsto (fun n => f n k) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (T + 1)
  refine ⟨k, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  let η := min (ε / 2) 1
  have hη : 0 < η := lt_min (half_pos hε) one_pos
  filter_upwards [j1Tendsto_iff_j1Near.1 h ((k : ℝ≥0) + 1) η hη] with n ⟨c, hc, hv⟩
  have hd := hc (c.symm (k : ℝ≥0))
  rw [c.apply_symm_apply, NNReal.dist_eq] at hd
  have hd' := abs_le.mp (hd.trans (min_le_right _ _))
  simp only [NNReal.coe_natCast] at hd'
  have hk' : (T : ℝ) + 1 < k := by exact_mod_cast hk
  have h0' : T ≤ c.symm (k : ℝ≥0) := by
    exact_mod_cast (show (T : ℝ) ≤ (c.symm (k : ℝ≥0) : ℝ) by linarith [hd'.2])
  have ht : c.symm (k : ℝ≥0) ≤ (k : ℝ≥0) + 1 := by
    exact_mod_cast (show (c.symm (k : ℝ≥0) : ℝ) ≤ (k : ℝ) + 1 by linarith [hd'.1])
  have hz := hv _ ht
  rw [c.apply_symm_apply, h0 _ h0'] at hz
  exact hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

private theorem measure_tendsto_zero_of_eventually_notMem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ℕ → Set Ω} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ S n) :
    Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
  let U (N : ℕ) := ⋃ n : ℕ, ⋃ _ : N ≤ n, S n
  have hU (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hS n
  have hm : Antitone U := by
    intro N M hNM ω hω
    simp only [U, mem_iUnion] at hω ⊢
    obtain ⟨n, hn, he⟩ := hω
    exact ⟨n, hNM.trans hn, he⟩
  have hz : μ (⋂ N, U N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have hUN := mem_iInter.mp hmem N
    simp only [U, mem_iUnion] at hUN
    obtain ⟨n, hn, he⟩ := hUN
    exact hN n hn he
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hU N).nullMeasurableSet) hm
    ⟨0, measure_ne_top _ _⟩
  rw [hz] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    fun n => measure_mono fun _ he => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, he⟩⟩

/-- An almost surely locally convergent coupling with summable excursion bounds
along shrinking levels has a subsequence with almost sure uniform late tails. -/
theorem exists_subseq_uniform_late_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ≥0 → ℝ} {Z : Ω → ℝ≥0 → ℝ}
    (hm : ∀ n k : ℕ, Measurable (fun ω => Y n ω k))
    (hpos : ∀ᵐ ω ∂μ, ∀ n t, 0 ≤ Y n ω t)
    (hJ : ∀ᵐ ω ∂μ, J1Tendsto (fun n => Y n ω) (Z ω) ∧
      ∃ T : ℝ≥0, ∀ t ≥ T, Z ω t = 0)
    {ε δ : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hδ : Tendsto δ atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} (hb : (∑' k, b k) ≠ ⊤)
    (hbound : ∀ n k, μ {ω | ∃ s t : ℝ≥0, s ≤ t ∧ Y n ω s ≤ ε k ∧ δ k ≤ Y n ω t}
      ≤ b k) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ,
      ∀ a : ℝ, 0 < a → ∃ T : ℝ≥0, ∀ᶠ k in atTop, ∀ t ≥ T, |Y (r k) ω t| ≤ a := by
  let G (i : ℕ) := {ω | Tendsto (fun n => Y n ω i) atTop (𝓝 0)}
  have hG (i : ℕ) : MeasurableSet (G i) := measurableSet_tendsto _ fun n => hm n i
  have hGc : ∀ᵐ ω ∂μ, ∃ i : ℕ, ω ∈ G i := by
    filter_upwards [hJ] with ω ⟨h, T, h0⟩
    exact eventually_small_at_nat_of_j1 h h0
  let S (k n : ℕ) := ⋃ i : ℕ, ⋃ _ : i ≤ k, G i ∩ {ω | ε k < Y n ω i}
  have hS (k n : ℕ) : MeasurableSet (S k n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (hG i).inter (measurableSet_lt measurable_const (hm n i))
  have hS0 (k : ℕ) : Tendsto (fun n => μ (S k n)) atTop (𝓝 0) := by
    apply measure_tendsto_zero_of_eventually_notMem (hS k)
    apply ae_of_all
    intro ω
    have he (i : ℕ) : ∀ᶠ n in atTop, ω ∈ G i → Y n ω i < ε k := by
      by_cases h : ω ∈ G i
      · exact (h.eventually_lt_const (hε k)).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h' => (h h').elim
    have hi := (eventually_all_finite (finite_le_nat k)).2 fun i _ => he i
    filter_upwards [hi] with n hn hs
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hs
    obtain ⟨i, hik, hi, hlt⟩ := hs
    exact (hn i hik hi).not_gt hlt
  let q (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
  have hq (k : ℕ) : 0 < q k := by
    exact ENNReal.pow_pos (by norm_num) _
  have hqsum : (∑' k, q k) ≠ ⊤ := by
    rw [show (∑' k, q k) = 2 from ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  choose N hN using fun k => eventually_atTop.mp ((hS0 k).eventually_lt_const (hq k))
  let r : ℕ → ℕ := Nat.rec (N 0) fun k rk => max (N (k + 1)) (rk + 1)
  have hr (k : ℕ) : N k ≤ r k := by cases k <;> simp [r]
  have hrmono : StrictMono r := strictMono_nat_of_lt_succ fun k => by
    change r k < max (N (k + 1)) (r k + 1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hs : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ S k (r k) :=
    ae_eventually_notMem (ne_top_of_le_ne_top hqsum
      (ENNReal.tsum_le_tsum fun k => (hN k _ (hr k)).le))
  have he := ae_eventually_notMem (ne_top_of_le_ne_top hb
    (ENNReal.tsum_le_tsum fun k => hbound (r k) k))
  refine ⟨r, hrmono, ?_⟩
  filter_upwards [hGc, hs, he, hpos] with ω ⟨i, hi⟩ hω he hnonneg
  intro a ha
  refine ⟨i, ?_⟩
  filter_upwards [hω, he, eventually_ge_atTop i, hδ.eventually_lt_const ha] with k hk he hik hlt
  have hlo : Y (r k) ω i ≤ ε k := by
    by_contra! hbad
    exact hk (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hik, hi, hbad⟩⟩)
  intro t ht
  rw [abs_of_nonneg (hnonneg _ _)]
  apply le_of_lt
  exact (lt_of_not_ge fun hhigh => he ⟨i, t, ht, hlo, hhigh⟩).trans hlt

/-- A uniform cubic excursion estimate gives uniform late tails along a further
subsequence of a locally convergent coupling. -/
theorem exists_subseq_uniform_late_tail_of_cubic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0 → ℝ} {V : Ω → ℝ≥0 → ℝ}
    (hm : ∀ n k : ℕ, Measurable (fun ω => Y n ω k))
    (hpos : ∀ᵐ ω ∂μ, ∀ n t, 0 ≤ Y n ω t)
    (hJ : ∀ᵐ ω ∂μ, J1Tendsto (fun n => Y n ω) (V ω) ∧
      ∃ T : ℝ≥0, ∀ t ≥ T, V ω t = 0)
    (hbound : ∀ n (ε δ : ℝ), 0 ≤ ε → 0 < δ →
      μ {ω | ∃ s t : ℝ≥0, s ≤ t ∧ Y n ω s ≤ ε ∧ δ ≤ Y n ω t} ≤
        ENNReal.ofReal (18 * (ε / δ) ^ 3)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 < a → ∃ T : ℝ≥0,
      ∀ᶠ k in atTop, ∀ t ≥ T, |Y (r k) ω t| ≤ a := by
  let d (k : ℕ) : ℝ := (1 / 2) ^ k
  have hdpos (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let b (k : ℕ) : ℝ≥0∞ := 18 * (2⁻¹ : ℝ≥0∞) ^ k
  have hb : (∑' k, b k) ≠ ⊤ := by
    change (∑' k : ℕ, 18 * (2⁻¹ : ℝ≥0∞) ^ k) ≠ ⊤
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
  refine exists_subseq_uniform_late_tail hm hpos hJ
    (ε := fun k => d k ^ 2) (fun k => pow_pos (hdpos k) _) hdlim hb ?_
  intro n k
  refine (hbound n _ _ (sq_nonneg _) (hdpos k)).trans ?_
  have heq : d k ^ 2 / d k = d k := by field_simp [(hdpos k).ne']
  rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18),
    ENNReal.ofReal_pow (hdpos k).le]
  have hd : ENNReal.ofReal (d k) = (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [show d k = ((2 : ℝ)⁻¹) ^ k by simp [d, one_div],
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hd]
  let x : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
  have hu : x ≤ 1 := pow_le_one₀ bot_le (by norm_num)
  have hpow : x ^ 3 ≤ x := by
    calc
      x ^ 3 = x ^ 2 * x := pow_succ _ _
      _ ≤ 1 * x := mul_le_mul_left (pow_le_one₀ bot_le hu) _
      _ = x := one_mul _
  rw [ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hpow _

/-- In a coupling of normalized Poisson careers with a locally convergent absorbing
limit, C2.2 gives uniform late tails along a further subsequence. -/
theorem poissonCareer_exists_subseq_uniform_late_tail
    (A : PeelingAlgorithm) (hA : A.IsLayers) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    {W : ℕ → Ω → (ℕ → ℕ × ℕ) × (ℕ → ℝ)} {V : Ω → ℝ≥0 → ℝ}
    (hW : ∀ n, MeasurePreserving (W n) μ (poissonCareerLaw A (p n)))
    (hJ : ∀ᵐ ω ∂μ, J1Tendsto (fun n => poissonCareer (p n) (W n ω)) (V ω) ∧
      ∃ T : ℝ≥0, ∀ t ≥ T, V ω t = 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ,
      ∀ a : ℝ, 0 < a → ∃ T : ℝ≥0, ∀ᶠ k in atTop,
        ∀ t ≥ T, |poissonCareer (p (r k)) (W (r k) ω) t| ≤ a := by
  refine exists_subseq_uniform_late_tail_of_cubic
    (fun n k => (measurable_poissonCareer (p n)).comp
      ((hW n).measurable.prodMk measurable_const))
    (ae_of_all _ fun ω n t => by unfold poissonCareer holdingPath; positivity) hJ ?_
  intro n ε δ hε hδ
  let E := {z | ∃ s t : ℝ≥0, s ≤ t ∧ poissonCareer (p n) z s ≤ ε ∧
      δ ≤ poissonCareer (p n) z t}
  change μ (W n ⁻¹' E) ≤ _
  calc
    _ ≤ (μ.map (W n)) E := Measure.le_map_apply (hW n).measurable.aemeasurable E
    _ ≤ _ := by
      rw [(hW n).map_eq]
      exact poissonCareer_excursion_le A hA (hp n) hε hδ

end Lemma17Node
end PlanarMapsGrowthFragmentations
