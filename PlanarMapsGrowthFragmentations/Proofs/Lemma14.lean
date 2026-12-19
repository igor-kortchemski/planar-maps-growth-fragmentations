/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition6
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping

/-!
# Volume and cycle weight of the final holes
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite

/-- Under the Boltzmann law, any peeling algorithm stops almost surely. -/
theorem ae_stopTime_lt_top (A : PeelingAlgorithm) (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, A.stopTime T < ⊤ := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  let := hT.1
  exact stopTime_lt_top A T

private theorem stopTime_spec (A : PeelingAlgorithm) (T : Triangulation)
    (ht : A.stopTime T < ⊤) :
    ∃ n : ℕ, A.stopTime T = n ∧ A.next T (A.explore T n) = none := by
  classical
  by_cases h : ∃ n, A.next T (A.explore T n) = none
  · refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
    unfold PeelingAlgorithm.stopTime firstTime
    rw [dite_eq_left h]
    congr 2
  · simp [PeelingAlgorithm.stopTime, firstTime, h] at ht

/-- Observing at the bounded stop gives the same state as observing at the time bound. -/
theorem exploreAt_min_stopTime (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    A.exploreAt T (min (A.stopTime T) (n : WithTop ℕ)) = A.explore T n := by
  by_cases hn : A.stopTime T ≤ (n : WithTop ℕ)
  · obtain ⟨k, hk, hnext⟩ := stopTime_spec A T (hn.trans_lt (WithTop.coe_lt_top n))
    rw [min_eq_left hn, hk]
    change A.explore T k = A.explore T n
    rw [hk] at hn
    exact (explore_eq_of_next_none A hnext (WithTop.coe_le_coe.mp
      (show WithTop.some k ≤ WithTop.some n from hn))).symm
  · rw [min_eq_right (le_of_not_ge hn)]
    rfl

private theorem ae_eventually_final (A : PeelingAlgorithm) (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, ∀ᶠ n in atTop, A.explore T n = A.final T := by
  filter_upwards [ae_stopTime_lt_top A p] with T ht
  obtain ⟨k, hk, hnext⟩ := stopTime_spec A T ht
  filter_upwards [eventually_ge_atTop k] with n hn
  change A.explore T n = A.exploreAt T (A.stopTime T)
  rw [hk]
  change A.explore T n = A.explore T k
  exact explore_eq_of_next_none A hnext hn

private theorem final_perimeter_lt (A : PeelingAlgorithm) {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {T : Triangulation} (ht : A.stopTime T < ⊤) {c : List T.Dart} (hc : c ∈ (A.final T).holes) :
    (c.length : ℝ) < b := by
  obtain ⟨n, hn, hnext⟩ := stopTime_spec A T ht
  have h := hA T n
  dsimp only at h
  rw [hnext] at h
  change (A.explore T n).holes.filter (fun c => decide (b ≤ (c.length : ℝ))) = [] at h
  change c ∈ (A.exploreAt T (A.stopTime T)).holes at hc
  rw [hn] at hc
  change c ∈ (A.explore T n).holes at hc
  by_contra! hle
  have hmem : c ∈ (A.explore T n).holes.filter (fun c => decide (b ≤ (c.length : ℝ))) :=
    List.mem_filter.mpr ⟨hc, decide_eq_true_eq.mpr hle⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-- Sum of volume weights over the final holes. -/
noncomputable def finalVolume (A : PeelingAlgorithm) (T : Triangulation) : ℝ :=
  ((A.final T).holes.map fun c => volumeWeight c.length).sum

/-- The expected weight of the final holes is at most the initial volume weight. -/
theorem lintegral_finalVolume_le (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p)
    (hV : Martingale A.V A.filtration (boltzmann p))
    (hpos : ∀ n T, 0 ≤ A.V n T)
    (hzero : ∀ T : Triangulation, T.perimeter = p → A.V 0 T = volumeWeight p) :
    (∫⁻ T, ENNReal.ofReal (finalVolume A T) ∂boltzmann p) ≤ ENNReal.ofReal (volumeWeight p) := by
  let := boltzmannProbability p hp
  let F (n : ℕ) (T : Triangulation) :=
    let H := A.exploreAt T (min (A.stopTime T) (n : WithTop ℕ))
    ENNReal.ofReal ((H.innerVertices : ℝ) + (H.holes.map fun c => volumeWeight c.length).sum)
  have hF (n : ℕ) (T : Triangulation) : F n T = ENNReal.ofReal (A.V n T) := by
    simp only [F, exploreAt_min_stopTime, PeelingAlgorithm.V]
  have he (n : ℕ) : (∫⁻ T, F n T ∂boltzmann p) = ENNReal.ofReal (volumeWeight p) := by
    have hh := hV.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hh
    have hinit : (∫ T, A.V 0 T ∂boltzmann p) = volumeWeight p := by
      rw [integral_congr_ae ((BoltzmannProbability.ae_finite_perimeter p).mono
        fun T hT => hzero T hT.2), integral_const]
      simp
    rw [hinit] at hh
    simp only [hF, hh]
    exact (ofReal_integral_eq_lintegral_ofReal (hV.integrable n)
      (Filter.Eventually.of_forall (hpos n))).symm
  have hf (n : ℕ) : Measurable (F n) := by
    rw [show F n = (fun T => ENNReal.ofReal (A.V n T)) from funext (hF n)]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hV.stronglyMeasurable n).mono (A.filtration.le n)).measurable
  have hle : ∀ᵐ T ∂boltzmann p,
      ENNReal.ofReal (finalVolume A T) ≤ liminf (fun n => F n T) atTop := by
    filter_upwards [ae_eventually_final A p] with T hT
    have hT' : (fun n => F n T) =ᶠ[atTop]
        fun _ => ENNReal.ofReal ((A.final T).innerVertices + finalVolume A T) :=
      hT.mono fun n hn => by simp only [hF, PeelingAlgorithm.V, finalVolume, hn]
    rw [liminf_congr hT', liminf_const]
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ ∫⁻ T, liminf (fun n => F n T) atTop ∂boltzmann p := lintegral_mono_ae hle
    _ ≤ liminf (fun n => ∫⁻ T, F n T ∂boltzmann p) atTop := lintegral_liminf_le hf
    _ = _ := by simp only [he, liminf_const]

private theorem sum_map_le_mul_sum {α : Type*} (L : List α) (a : ℝ) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ a * g x) : (L.map f).sum ≤ a * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using
      add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The expected sum of squared final perimeters is bounded by a constant times the squared
original perimeter, uniformly in the cutoff and in the choice of peeling rule. -/
theorem lintegral_final_perimeter_sq_le (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p)
    (hV : Martingale A.V A.filtration (boltzmann p))
    (hpos : ∀ n T, 0 ≤ A.V n T)
    (hzero : ∀ T : Triangulation, T.perimeter = p → A.V 0 T = volumeWeight p)
    {a b : ℝ} (ha : 0 < a)
    (hlower : ∀ m : ℕ, 1 ≤ m → a * (m : ℝ) ^ 2 ≤ volumeWeight m)
    (hupper : ∀ m : ℕ, 1 ≤ m → volumeWeight m ≤ b * (m : ℝ) ^ 2) :
    (∫⁻ T, (((A.final T).holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum)
      ∂boltzmann p) ≤ ENNReal.ofReal (b / a * (p : ℝ) ^ 2) := by
  have hcast {T : Triangulation} (L : List (List T.Dart)) :
      ENNReal.ofReal ((L.map fun c => (c.length : ℝ) ^ 2).sum) =
        (L.map fun c => (c.length : ℝ≥0∞) ^ 2).sum := by
    induction L with
    | nil => simp
    | cons c L ih =>
      have hnonneg : 0 ≤ (L.map fun c => (c.length : ℝ) ^ 2).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; positivity
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ENNReal.ofReal_add (sq_nonneg _) hnonneg, ih, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
  simp only [← hcast]
  have hbound (T : Triangulation) :
      (((A.final T).holes.map fun c => (c.length : ℝ) ^ 2).sum) ≤ a⁻¹ * finalVolume A T := by
    apply sum_map_le_mul_sum
    intro c hc
    have hlen : 1 ≤ c.length :=
      List.length_pos_iff.mpr ((valid_of_reachable
        (explore_reachable A T ((A.stopTime T).untopD 0))).nonempty _ hc)
    exact (le_inv_mul_iff₀ ha).mpr (hlower c.length hlen)
  calc
    _ ≤ ∫⁻ T, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (finalVolume A T) ∂boltzmann p := by
      apply lintegral_mono
      intro T
      change ENNReal.ofReal _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (finalVolume A T)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      exact ENNReal.ofReal_le_ofReal (hbound T)
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (b * (p : ℝ) ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((lintegral_finalVolume_le A p hp hV hpos hzero).trans
        (ENNReal.ofReal_le_ofReal (hupper p hp))) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      congr 1
      ring

/-- Lemma 14 given the volume balance and uniform polynomial bounds on the weights. -/
theorem lemma14_of_weights
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (hw : ∀ m, 1 ≤ m → 0 < volumeWeight m)
    (hrec : ∀ m, 1 ≤ m → bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ Finset.range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlower : ∀ m : ℕ, 1 ≤ m → a * (m : ℝ) ^ 2 ≤ volumeWeight m)
    (hupper : ∀ m : ℕ, 1 ≤ m → volumeWeight m ≤ b * (m : ℝ) ^ 2)
    (hcycle : ∀ m : ℕ, 1 ≤ m → cycleWeight m ≤ b * (m : ℝ) ^ 3) : Lemma14 := by
  intro A hA
  let K := b / a * b
  have hK : 0 ≤ K := by positivity
  have hbdd (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 1 ≤ p) :
      (∫⁻ T, ENNReal.ofReal (((A (ε * p)).final T).holes.map
        fun c => cycleWeight c.length).sum ∂boltzmann p) / (p : ℝ≥0∞) ^ 3 ≤
        ENNReal.ofReal (K * ε) := by
    let B := A (ε * p)
    let d := b / a * (ε * p)
    have hd : 0 ≤ d := by positivity
    have hp' : 0 < p := hp
    obtain ⟨hn, hz, hm⟩ := volume_martingale_of_weights hmeas hw hrec B p hp
    apply (ENNReal.div_le_iff (by positivity) (by simp)).mpr
    have hpt : ∀ᵐ T ∂boltzmann p,
        (((B.final T).holes.map fun c => cycleWeight c.length).sum) ≤ d * finalVolume B T := by
      filter_upwards [ae_stopTime_lt_top B p] with T hT
      apply sum_map_le_mul_sum
      intro c hc
      have hlen : 1 ≤ c.length := List.length_pos_iff.mpr ((valid_of_reachable
        (explore_reachable B T ((B.stopTime T).untopD 0))).nonempty _ hc)
      have hlt : (c.length : ℝ) < ε * p := final_perimeter_lt B (hA _) hT hc
      have hg := (hw _ hlen).le
      calc
        cycleWeight c.length ≤ b * (c.length : ℝ) ^ 3 := hcycle _ hlen
        _ = (b / a * c.length) * (a * (c.length : ℝ) ^ 2) := by field_simp
        _ ≤ (b / a * c.length) * volumeWeight c.length :=
          mul_le_mul_of_nonneg_left (hlower _ hlen) (by positivity)
        _ ≤ d * volumeWeight c.length :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le (by positivity)) hg
    calc
      _ ≤ ∫⁻ T, ENNReal.ofReal d * ENNReal.ofReal (finalVolume B T) ∂boltzmann p := by
        apply lintegral_mono_ae
        filter_upwards [hpt] with T hT
        rw [← ENNReal.ofReal_mul hd]
        exact ENNReal.ofReal_le_ofReal hT
      _ ≤ ENNReal.ofReal d * ENNReal.ofReal (b * (p : ℝ) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right ((lintegral_finalVolume_le B p hp hm hn hz).trans
          (ENNReal.ofReal_le_ofReal (hupper p hp))) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_natCast p,
          ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg hK hε.le)]
        congr 1
        dsimp only [K, d]
        ring
  have hcont : Continuous fun ε : ℝ => ENNReal.ofReal (K * ε) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [mul_zero, ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact iSup_le fun p => iSup_le fun hp => hbdd ε hε p hp

end MartingaleNode
end PlanarMapsGrowthFragmentations
