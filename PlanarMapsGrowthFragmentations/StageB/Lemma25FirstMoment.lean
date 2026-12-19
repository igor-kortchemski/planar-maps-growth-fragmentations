/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25StoppingLine
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping
public import PlanarMapsGrowthFragmentations.Results.Proposition6
public import PlanarMapsGrowthFragmentations.Results.Proposition7

/-!
# First moment at the large-hole stopping line

For a fixed target perimeter the stopped cycle weights are controlled by the uniformly
integrable volume martingale. This gives the first moment directly under the finite
Boltzmann law.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles

/-- Number of holes at the terminal state of the exploration that freezes at perimeter `m`. -/
noncomputable def frozenHoleCount (m : ℕ) (T : Triangulation) : ℕ :=
  ((freezeAt m).final T).holes.length

private theorem cycle_sum_le_volume_sum {m : ℕ} (L : List ℕ)
    (hL : ∀ q ∈ L, 1 ≤ q ∧ q ≤ m) :
    (L.map cycleWeight).sum ≤ m * (L.map volumeWeight).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨hq, hqm⟩ := hL q List.mem_cons_self
    have hcast : (q : ℝ) ≤ m := by exact_mod_cast hqm
    have h := (K1Weights.cycleWeight_le_mul_volumeWeight partitionFunction hq).trans
      (mul_le_mul_of_nonneg_right hcast (K1Weights.volumeWeight_pos hq).le)
    simpa only [List.map_cons, List.sum_cons, mul_add] using
      add_le_add h (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

private theorem freezeAt_M_le_V {m : ℕ} {T : Triangulation} (hp : T.perimeter ≤ m) (n : ℕ) :
    (freezeAt m).M n T ≤ m * (freezeAt m).V n T := by
  let H := (freezeAt m).explore T n
  have hL : ∀ q ∈ H.holes.map List.length, 1 ≤ q ∧ q ≤ m := by
    intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact ⟨List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable _ _ _)).nonempty c hc),
      freezeAt_holes_le hp n c hc⟩
  have h := cycle_sum_le_volume_sum (H.holes.map List.length) hL
  simpa only [PeelingAlgorithm.M, PeelingAlgorithm.V, List.map_map, Function.comp_def] using
    h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg H.innerVertices))
      (show (0 : ℝ) ≤ m by positivity))

/-- The expected number of frozen holes is the initial cycle weight divided by the cycle
weight of the stopping perimeter. This holds for every Boltzmann starting perimeter at
most the stopping perimeter. -/
theorem integrable_and_integral_frozenHoleCount {p m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    Integrable (fun T => (frozenHoleCount m T : ℝ)) (boltzmann p) ∧
      (∫ T, (frozenHoleCount m T : ℝ) ∂boltzmann p) = cycleWeight p / cycleWeight m := by
  let A := freezeAt m
  let μ := boltzmann p
  let := boltzmannProbability p hp
  have hm : 1 ≤ m := hp.trans hpm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : 0 < cycleWeight m := MartingaleNode.cycleWeight_pos hm
  obtain ⟨h0, hinit, hM⟩ := proposition7 A p hp
  have hV := (proposition6 A p hp).2.2.2
  let X (n : ℕ) (T : Triangulation) := A.M n T / (m : ℝ)
  let Y (T : Triangulation) := (cycleWeight m / (m : ℝ)) * (frozenHoleCount m T : ℝ)
  have hX (n : ℕ) : Integrable (X n) μ := (hM.integrable n).div_const _
  have hle (n : ℕ) : (fun T => ‖X n T‖ₑ) ≤ᵐ[μ] fun T => ‖A.V n T‖ₑ := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ⟨_, hT⟩
    have hnon : 0 ≤ X n T := div_nonneg (h0 n T) hm'.le
    have hle' : X n T ≤ A.V n T := by
      exact (div_le_iff₀ hm').mpr (mul_comm (A.V n T) (m : ℝ) ▸
        freezeAt_M_le_V (hT.symm ▸ hpm) n)
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg hnon, abs_of_nonneg (hnon.trans hle')]
    exact ENNReal.ofReal_le_ofReal hle'
  have hUI : UniformIntegrable X 1 μ := by
    refine ⟨hV.1.ae_mono (fun n => (hX n).aestronglyMeasurable) hle, ?_⟩
    obtain ⟨C, hC⟩ := hV.2
    exact ⟨C, fun n =>
      (eLpNorm_mono_enorm_ae (hX n).aestronglyMeasurable (hle n)).trans (hC n)⟩
  have hlim : ∀ᵐ T ∂μ, Tendsto (fun n => X n T) atTop (𝓝 (Y T)) := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ⟨hfin, hT⟩
    let : Finite T.Dart := hfin
    obtain ⟨j, hj, _⟩ := exists_freezeAt_stopping_line T (hT.symm ▸ hpm)
    have hex : ∃ n, A.next T (A.explore T n) = none := ⟨j, hj⟩
    let dec : DecidablePred (fun n => A.next T (A.explore T n) = none) :=
      fun _ => Classical.propDecidable _
    let n := @Nat.find _ dec hex
    have hn : A.next T (A.explore T n) = none := @Nat.find_spec _ dec hex
    have hfinal : A.final T = A.explore T n := by
      have ht : A.stopTime T = (n : WithTop ℕ) := by
        unfold PeelingAlgorithm.stopTime firstTime
        rw [dite_eq_left hex]
      rw [PeelingAlgorithm.final, ht]
      rfl
    have hper (c : List T.Dart) (hc : c ∈ (A.explore T n).holes) : c.length = m :=
      le_antisymm (freezeAt_holes_le (hT.symm ▸ hpm) n c hc)
        (freezeAt_stopped_ge (explore_reachable _ _ _) hn c hc)
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro k hk
    have hsame := MartingaleNode.explore_eq_of_next_none A hn hk
    have hmap : ((A.explore T n).holes.map fun c => cycleWeight c.length) =
        List.replicate (A.explore T n).holes.length (cycleWeight m) := by
      rw [← List.map_const]
      exact List.map_congr_left (fun c hc => congrArg cycleWeight (hper c hc))
    change A.M k T / (m : ℝ) = _
    rw [PeelingAlgorithm.M, hsame, hmap, List.sum_replicate]
    change _ = (cycleWeight m / (m : ℝ)) * (A.final T).holes.length
    rw [hfinal, nsmul_eq_mul]
    ring
  have hY := hUI.memLp_of_ae_tendsto hlim
  have hconv := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hX n).aestronglyMeasurable) hY hUI.1 hlim
  have hint := tendsto_integral_of_L1' Y (Eventually.of_forall hX) hconv
  have hmeans (n : ℕ) : (∫ T, X n T ∂μ) = cycleWeight p / (m : ℝ) := by
    have he := hM.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at he
    have hin : ∫ T, A.M 0 T ∂μ = cycleWeight p := by
      rw [integral_congr_ae (f := A.M 0) (g := fun _ => cycleWeight p) ?_, integral_const]
      · simp
      · filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ⟨_, hT⟩
        exact hinit T hT
    change (∫ T, A.M n T / (m : ℝ) ∂μ) = _
    change (∫ T, A.M 0 T ∂μ) = (∫ T, A.M n T ∂μ) at he
    rw [integral_div, ← he, hin]
  simp only [hmeans] at hint
  have he := tendsto_nhds_unique hint (tendsto_const_nhds (x := cycleWeight p / (m : ℝ)))
  change (∫ T, (cycleWeight m / (m : ℝ)) * (frozenHoleCount m T : ℝ) ∂μ) = _ at he
  rw [integral_const_mul] at he
  refine ⟨?_, ?_⟩
  · have hi := (memLp_one_iff_integrable.mp hY).const_mul ((cycleWeight m / (m : ℝ))⁻¹)
    have hne : cycleWeight m / (m : ℝ) ≠ 0 := (div_pos hf hm').ne'
    simpa only [Y, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hi
  apply (eq_div_iff hf.ne').mpr
  apply (mul_left_cancel₀ hm'.ne' : ∀ {a b : ℝ}, (m : ℝ) * a = (m : ℝ) * b → a = b)
  field_simp at he ⊢
  linarith

/-- The expected number of frozen holes is the ratio of cycle weights. -/
theorem integral_frozenHoleCount {p m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    ∫ T, (frozenHoleCount m T : ℝ) ∂boltzmann p = cycleWeight p / cycleWeight m :=
  (integrable_and_integral_frozenHoleCount hp hpm).2

end Lemma25Node
end PlanarMapsGrowthFragmentations
