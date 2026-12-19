/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.ExistsUipt
public import PlanarMapsGrowthFragmentations.Uipt.Transfer
import all PercolationLooptrees.Proofs.ExistsUipt

/-!
# Discrete limits of observations determined by sealing histories

The pinned sphere exploration samples a uniform monogon through the cap equivalence.
Its first sealing histories also determine observations on the monogon itself.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PlanarMapsGrowthFragmentations.UIPT.SphereHistory

open BGW.RandomMaps PercolationLooptrees
open PercolationLooptrees.Proofs PercolationLooptrees.Proofs.ExistsUipt
open PercolationLooptrees.Proofs.PeelingChain.HarmonicTree

/-- An observation determined by the monogon ball at a fixed radius has a normalized discrete
limit under the uniform laws on capped spheres. -/
theorem observation_limits {B : Type*} [Countable B] (r : ℕ)
    (F : ℕ → ExposureBoundaryMap → Option B) (label : Peeling.History → B)
    (hlabel : ∀ N k (T : sphereTriangulations N) (e : Peeling.History), e.length = k →
      Peeling.History.SealsWith Peeling.holeAges r e →
      peelingExposure Peeling.peelRule N k T.val = e → F N T.val = some (label e)) :
    ∃ q : B → ℝ≥0∞, (∑' b, q b) = 1 ∧ ∀ b,
      Tendsto (fun N => uniformTriangulation N {T | F N T = some b}) atTop (𝓝 (q b)) := by
  classical
  let S := Peeling.peelTree Peeling.peelRule
  let G : Set Peeling.History := {h | h.SealsWith Peeling.holeAges r}
  let I := S.FirstHitState G
  let μ := uniformTriangulation
  let a (N : ℕ) (b : B) := μ N {T | F N T = some b}
  let q (b : B) := ∑' e : I, if label e.1 = b then S.weight e.1 else 0
  have hq : (∑' b, q b) = 1 := by
    dsimp only [q]
    rw [ENNReal.tsum_comm]
    have hsum (e : I) : (∑' b, if label e.1 = b then S.weight e.1 else 0) = S.weight e.1 := by
      rw [tsum_eq_single (label e.1)]
      · simp
      · intro b hb
        simp [Ne.symm hb]
    simp_rw [hsum]
    rw [← chain_exists_mem S G]
    let _ := isProbabilityMeasure_chain S
    refine (measure_congr (t := univ) ?_).trans (measure_univ (μ := S.chain))
    filter_upwards [Peeling.ae_sealsWith Peeling.ageStructure r] with ω hω
    exact propext (iff_true_intro hω)
  have ha (N : ℕ) : ∑' b, a N b ≤ 1 := by
    have hd : Pairwise (Disjoint on fun b : B => {T | F N T = some b}) := by
      intro b c hbc
      exact Set.disjoint_left.mpr fun _ hb hc => hbc (Option.some.inj (hb.symm.trans hc))
    dsimp only [a]
    rw [← measure_iUnion hd (fun _ => MeasurableSet.of_discrete)]
    change ProbabilityTheory.uniformOn (sphereTriangulations N) _ ≤ 1
    exact prob_le_one
  refine ⟨q, hq, fun b => Transfer.tendsto_of_normalized_liminf a q ha hq ?_ b⟩
  intro b
  let E (N : ℕ) (e : {e : I // label e.1 = b}) :=
    sphereTriangulations N ∩ {T | peelingExposure Peeling.peelRule N (S.hitTime G e.1) T = e.1.1}
  have hw (e : {e : I // label e.1 = b}) :
      Tendsto (fun N => μ N (E N e)) atTop (𝓝 (S.weight e.1.1)) := by
    simpa only [E, μ, uniformTriangulation_inter] using
      peelingExposure_tendsto Peeling.peelRule (S.hitTime G e.1) e.1.1
        (hitTime_spec S G e.1).1
  have hsub (N : ℕ) : (⋃ e, E N e) ⊆ {T | F N T = some b} := by
    intro T hT
    obtain ⟨e, hmem⟩ := mem_iUnion.mp hT
    have hhit := hitTime_spec S G e.1
    have hreach := hhit.1
    change e.1.1 ∈ (Peeling.peelTree Peeling.peelRule).reach _ at hreach
    rw [Peeling.peelTree_reach] at hreach
    exact (hlabel N _ ⟨T, hmem.1⟩ e.1.1 hreach.2 hhit.2.1 hmem.2).trans
      (congrArg some e.2)
  have hdisj (N : ℕ) : Pairwise (Disjoint on E N) := by
    intro e e' hne
    let toDefault (x : {e : I // label e.1 = b}) :
        {e : I // (default : BallType Unit) = default} := ⟨x.1, rfl⟩
    exact firstHit_events_disjoint S (peelingExposure Peeling.peelRule)
      (peelingExposure_step Peeling.peelRule) (fun _ => G) (fun _ _ => default) N 0 default
      (i := toDefault e) (j := toDefault e') (fun he => hne (Subtype.ext
        (congrArg (fun x : {e : I // (default : BallType Unit) = default} => x.val) he)))
  have hle (N : ℕ) : (∑' e, μ N (E N e)) ≤ a N b :=
    (measure_iUnion (hdisj N) (fun _ => MeasurableSet.of_discrete)).symm.le.trans
      (measure_mono (hsub N))
  let J := {e : I // label e.1 = b}
  let _ : MeasurableSpace J := ⊤
  let _ : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
  have hfatou := lintegral_liminf_le (μ := Measure.count (α := J))
    (f := fun N e => μ N (E N e)) (u := atTop) (fun _ => measurable_of_countable _)
  simp_rw [fun e => (hw e).liminf_eq, lintegral_count] at hfatou
  have hsum : q b = ∑' e : J, S.weight e.1.1 := by
    exact (tsum_subtype {e : I | label e.1 = b} (fun e => S.weight e.1)).symm
  exact hsum.trans_le (hfatou.trans (liminf_le_liminf (.of_forall hle)))

end PlanarMapsGrowthFragmentations.UIPT.SphereHistory
