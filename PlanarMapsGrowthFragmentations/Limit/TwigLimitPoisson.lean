/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import PlanarMapsGrowthFragmentations.Proofs.Lemma17FirstConjunct
public import BGW.Probability.ExponentialSums

/-!
# Exponential holding times in the marked twig system
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open BGW.Probability

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Elapsed age after the first `k` holding times. -/
def twigArrival (e : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, e i

private theorem twigArrival_strictMono {e : ℕ → ℝ} (he : ∀ k, 0 < e k) :
    StrictMono (twigArrival e) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold twigArrival
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (he k)

/-- On positive gap sequences, the frozen holding-time definition uses the career index
between consecutive arrivals. -/
theorem sizeAtAge_eq_of_arrival (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i) {t : ℝ} {k : ℕ}
    (h₁ : twigArrival e k ≤ t) (h₂ : t < twigArrival e (k + 1)) :
    A.sizeAtAge T u e t = (A.cycle T u k).length := by
  have H : sInf {i | t < twigArrival e (i + 1)} = k := by
    apply (csInf_eq_iff ⟨k, h₂⟩ k).mpr
    refine ⟨h₂, fun i hi => ?_⟩
    by_contra! hlt
    exact (not_lt_of_ge (((twigArrival_strictMono he).monotone
      (Nat.succ_le_of_lt hlt)).trans h₁)) hi
  unfold PeelingAlgorithm.sizeAtAge
  rw [show {i | t < ∑ j ∈ Finset.range (i + 1), e j} =
    {i | t < twigArrival e (i + 1)} from rfl, H]

/-- Every nonnegative age lies in exactly one holding interval of a nonexplosive trace. -/
theorem existsUnique_twigArrivalIndex {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃! k : ℕ, twigArrival e k ≤ t ∧ t < twigArrival e (k + 1) := by
  have hex : ∃ k, t < twigArrival e (k + 1) := by
    obtain ⟨k, hk⟩ := (hdiv.eventually_gt_atTop t).exists
    exact ⟨k, hk.trans ((twigArrival_strictMono he) (Nat.lt_succ_self k))⟩
  let k := Nat.find hex
  have hk : t < twigArrival e (k + 1) := Nat.find_spec hex
  have hl : twigArrival e k ≤ t := by
    cases h : k with
    | zero => simpa [twigArrival, h] using ht
    | succ i =>
      exact le_of_not_gt (Nat.find_min hex (show i < k by omega))
  refine ⟨k, ⟨hl, hk⟩, fun j hj => ?_⟩
  apply le_antisymm ?_ (Nat.find_min' hex hj.2)
  by_contra! hlt
  exact (not_lt_of_ge (((twigArrival_strictMono he).monotone
    (Nat.succ_le_of_lt hlt)).trans hj.1)) hk

/-- Restricting the clock array to a twig gives an independent sequence of unit
exponential holding times. -/
theorem twig_gaps_map (p : ℕ) (hp : 1 ≤ p) (u : Ulam) :
    ((boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)).map
        (fun z k => z.2 (u, k)) =
      Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
  let := boltzmannProbability p hp
  have hm : Measurable (fun (z : Ulam × ℕ → ℝ) (k : ℕ) => z (u, k)) :=
    Measurable.of_eval fun k => measurable_pi_apply (u, k)
  let ν := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  have hsnd : Measure.map Prod.snd ((boltzmann p).prod ν) = ν := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  change Measure.map ((fun (z : Ulam × ℕ → ℝ) k => z (u, k)) ∘ Prod.snd)
    ((boltzmann p).prod ν) = _
  rw [← Measure.map_map hm measurable_snd, hsnd]
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun k : ℕ => (u, k))
    (fun _ _ h => congrArg Prod.snd h)

private theorem twig_gap_laws (p : ℕ) (hp : 1 ≤ p) (u : Ulam) :
    let P := (boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)
    let E := fun (k : ℕ) (z : Triangulation × (Ulam × ℕ → ℝ)) => z.2 (u, k)
    (∀ k, Measurable (E k)) ∧ iIndepFun E P ∧ ∀ k, P.map (E k) = expMeasure 1 := by
  let := boltzmannProbability p hp
  dsimp only
  let P := (boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)
  let E := fun (k : ℕ) (z : Triangulation × (Ulam × ℕ → ℝ)) => z.2 (u, k)
  have hm (k : ℕ) : Measurable (E k) := (measurable_pi_apply (u, k)).comp measurable_snd
  have hlaw (k : ℕ) : P.map (E k) = expMeasure 1 := by
    change P.map ((fun z : ℕ → ℝ => z k) ∘ fun z i => E i z) = _
    rw [← Measure.map_map (measurable_pi_apply k) (Measurable.of_eval hm), twig_gaps_map p hp u,
      Measure.infinitePi_map_eval]
  refine ⟨hm, (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr ?_, hlaw⟩
  change P.map (fun z k => E k z) = Measure.infinitePi (fun k => P.map (E k))
  rw [funext hlaw]
  exact twig_gaps_map p hp u

/-- The holding times are strictly positive and the arrival ages diverge, simultaneously
for all twig labels. -/
theorem twig_arrival_ae (p : ℕ) (hp : 1 ≤ p) :
    ∀ᵐ z ∂(boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1),
      ∀ u, (∀ k, 0 < z.2 (u, k)) ∧
        Tendsto (twigArrival (fun k => z.2 (u, k))) atTop atTop := by
  apply ae_all_iff.mpr
  intro u
  obtain ⟨hm, hi, hlaw⟩ := twig_gap_laws p hp u
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have hz := h.tendsto_atTop_zero
    simp only [inv_one] at hz
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  have he := ae_forall_pos_of_exponential _ _ (fun _ => 1) hm hlaw
  have hsum := ae_tendsto_sum_atTop_of_iIndepFun_exponential
    _ _ (fun _ => 1) hm hi hlaw (fun _ => one_pos) hnot
  filter_upwards [he, hsum] with z hz hdiv
  exact ⟨hz, hdiv⟩

/-- Almost surely, every age in every twig is assigned to its unique exponential
holding interval, and its size is the corresponding discrete perimeter. -/
theorem sizeAtAge_poissonized_ae (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) :
    ∀ᵐ z ∂(boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1),
      ∀ (u : Ulam) (t : ℝ), 0 ≤ t →
        ∃! k, twigArrival (fun i => z.2 (u, i)) k ≤ t ∧
          t < twigArrival (fun i => z.2 (u, i)) (k + 1) ∧
          A.sizeAtAge z.1 u (fun i => z.2 (u, i)) t = (A.cycle z.1 u k).length := by
  filter_upwards [twig_arrival_ae p hp] with z hz u t ht
  obtain ⟨k, hk, huniq⟩ := existsUnique_twigArrivalIndex (hz u).1 (hz u).2 ht
  exact ⟨k, ⟨hk.1, hk.2, sizeAtAge_eq_of_arrival A z.1 u (hz u).1 hk.1 hk.2⟩,
    fun j hj => huniq j ⟨hj.1, hj.2.1⟩⟩

end Lemma17Node
end PlanarMapsGrowthFragmentations
