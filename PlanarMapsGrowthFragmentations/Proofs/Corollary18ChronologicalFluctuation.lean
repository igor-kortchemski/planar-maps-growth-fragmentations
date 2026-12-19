/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalIdentification
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalMaximum

/-!
# Comparing chronological and ranked centered height

On a map where the ranked twig has a chronological representative, its stopped centered
height is a partial sum of the chronological martingale.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs Lemma13Geometry

/-- At each live age before the cutoff, the rank-selected centered height equals the
chronological martingale evaluated just before the peel of that age. -/
theorem centeredSelectedHeight_at_rankedPeel {A : PeelingAlgorithm} {T : Triangulation}
    {u v : Ulam} {cutoff b : ℝ} {i N : ℕ} (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hN : i ≤ N) (hb : 0 ≤ b) (hi : A.cycle T u i ≠ [])
    (hpre : ∀ k < i, b < (A.cycle T u k).length) :
    ∃ n : ℕ, centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b v N) n T =
      meanHeight (A.cycle T u i) - meanHeight (A.cycle T u 0) -
        ∑ k ∈ Finset.range i, drift (A.cycle T u k).length (highCount (A.cycle T u k)) := by
  let τ := fun k => chronologicalPeelTime A cutoff v k T
  let f := fun k => (τ k).untopD 0
  let S := chronologicalCutoffPeel A cutoff b v N
  let U := (Finset.range (f i)).filter fun n => T ∈ S n
  let H := fun k => meanHeight (A.cycle T u k)
  let D := fun k => drift (A.cycle T u k).length (highCount (A.cycle T u k))
  have hne (k : ℕ) (hk : k ≤ i) : A.cycle T u k ≠ [] := by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · intro he
      simpa [he, hb.not_gt] using hpre k hlt
    · exact hi
  have hf (k : ℕ) (hk : k ≤ i) : τ k = (f k : WithTop ℕ) := by
    obtain ⟨n, hn, -⟩ := chronologicalPeelTime_ranked_cycle hA hE hrep (hne k hk)
    change τ k = (n : WithTop ℕ) at hn
    simp only [f, hn]
    rfl
  have hf_lt (k l : ℕ) (hkl : k < l) (hl : l ≤ i) : f k < f l :=
    chronologicalPeelTime_lt hA hE hkl (hf k (hkl.le.trans hl)) (hf l hl)
  have hmem (k : ℕ) (hk : k < i) : f k ∈ U := by
    obtain ⟨n, hn, _, hS⟩ := mem_chronologicalCutoffPeel_of_ranked hA hE hrep
      (hk.trans_le hN) hb (fun l hl => hpre l (hl.trans_lt hk))
    have he : f k = n := WithTop.coe_injective ((hf k hk.le).symm.trans hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hf_lt k i hk le_rfl), he.symm ▸ hS⟩
  have hs : (∑ k ∈ Finset.range i, (H (k + 1) - H k - D k)) =
      ∑ n ∈ U, (selectedIncrement A T n - selectedDrift A n T) := by
    apply Finset.sum_bij (fun k _ => f k)
    · exact fun k hk => hmem k (Finset.mem_range.mp hk)
    · intro k hk l hl hkl
      have hk' := Finset.mem_range.mp hk
      have hl' := Finset.mem_range.mp hl
      rcases lt_trichotomy k l with hh | hh | hh
      · exact absurd hkl (ne_of_lt (hf_lt k l hh hl'.le))
      · exact hh
      · exact absurd hkl.symm (ne_of_lt (hf_lt l k hh hk'.le))
    · intro n hn
      obtain ⟨hn', hS⟩ := Finset.mem_filter.mp hn
      obtain ⟨k, hk, htime, -⟩ := hS
      have hn' := Finset.mem_range.mp hn'
      have hki : k < i := by
        rcases lt_trichotomy k i with h | h | h
        · exact h
        · subst k
          have hni : n = f i := WithTop.coe_injective (htime.symm.trans (hf i le_rfl))
          omega
        · have hh : f i < n := chronologicalPeelTime_lt hA hE h (hf i le_rfl) htime
          omega
      exact ⟨k, Finset.mem_range.mpr hki, WithTop.coe_injective ((hf k hki.le).symm.trans htime)⟩
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      obtain ⟨n, hn, hc, hinc⟩ := chronologicalPeelTime_ranked_increment hA hE hrep
        (hne k hk'.le) (hne (k + 1) hk')
      have he : f k = n := WithTop.coe_injective ((hf k hk'.le).symm.trans hn)
      rw [he, hinc, selectedDrift, hc]
  refine ⟨f i, ?_⟩
  change (∑ n ∈ Finset.range (f i), (S n).indicator
    (fun T => selectedIncrement A T n - selectedDrift A n T) T) =
    H i - H 0 - ∑ k ∈ Finset.range i, D k
  rw [← Finset.sum_range_sub H i, ← Finset.sum_sub_distrib, hs]
  simp only [U, Finset.sum_filter, Set.indicator_apply]

/-- Every stopped centered height of the rank-selected twig is attained by its
chronological martingale if the ranked twig has that chronological representative. -/
theorem exists_centeredSelectedHeight_eq_centeredTwigHeight {A : PeelingAlgorithm}
    {T : Triangulation} {u v : Ulam} {cutoff b : ℝ} {M N : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hMN : M ≤ N) (hb : 2 ≤ b) :
    ∃ n : ℕ, centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b v N) n T =
      centeredTwigHeight A T u b M := by
  let P (k : ℕ) := (A.cycle T u k).length
  let i := stoppedIndex P b M
  have hiM : i ≤ M := by
    unfold i stoppedIndex
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hpre (k : ℕ) (hk : k < i) : b < (A.cycle T u k).length :=
    lt_perimeter_of_lt_stoppedIndex hk
  cases hi : i with
  | zero =>
    refine ⟨0, ?_⟩
    change centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b v N) 0 T =
      meanHeight (A.cycle T u i) - meanHeight (A.cycle T u 0) -
        ∑ k ∈ Finset.range i, drift (P k) (highCount (A.cycle T u k))
    simp [hi, centeredSelectedHeight]
  | succ k =>
    have hki : k < i := by omega
    have hlarge : 3 ≤ (A.cycle T u k).length := by exact_mod_cast hb.trans_lt (hpre k hki)
    have h := (twig_height_increment hA hlarge).choose_spec.choose_spec
    have hne : A.cycle T u i ≠ [] := by
      rw [hi]
      exact h.2.2.2.1
    exact centeredSelectedHeight_at_rankedPeel hA hE hrep (hiM.trans hMN)
      (by linarith) hne hpre

/-- The fluctuation estimate transfers to a ranked twig on the event that it has a
representative in any fixed finite family of chronological words. -/
theorem tendsto_measure_rankedFluctuation_with_representative
    (A : PeelingAlgorithm) (hA : A.IsLayers) (u : Ulam) (F : Finset Ulam)
    {ε : ℝ} (hε : 0 < ε) (cutoff : ℕ → ℝ) (L : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℕ => boltzmann p {T |
      (∃ v ∈ F, chronologicalTwigStart A T (cutoff p) v = A.twigStart T u) ∧
        ∃ M ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
          r * √(p : ℝ) ≤ |centeredTwigHeight A T u (ε * p) M|}) atTop (𝓝 0) := by
  let N (p : ℕ) := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊
  let B (p : ℕ) (v : Ulam) := {T | ∃ n, r * √(p : ℝ) ≤
    |centeredSelectedHeight A (chronologicalCutoffPeel A (cutoff p) (ε * p) v (N p)) n T|}
  have ht : Tendsto (fun p => ∑ v ∈ F, boltzmann p (B p v)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F (fun v _ =>
      tendsto_measure_chronologicalCutoffHeight_max A hA v hε cutoff L hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hcast.const_mul_atTop hε).eventually_ge_atTop (2 : ℝ)] with p hb
  refine le_trans (measure_mono_ae (t := ⋃ v ∈ F, B p v) ?_) (measure_biUnion_finset_le _ _)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht hT
  let := ht.1
  obtain ⟨⟨v, hv, hrep⟩, M, hM, herr⟩ := hT
  have hE := ends_of_finite reachableRegions hA (T := T)
  obtain ⟨n, hn⟩ := exists_centeredSelectedHeight_eq_centeredTwigHeight hA hE hrep hM hb
  exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, n, by rwa [hn]⟩⟩

end PlanarMapsGrowthFragmentations.Corollary18Node
