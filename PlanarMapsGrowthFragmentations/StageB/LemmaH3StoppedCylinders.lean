/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ConeHistory
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Scales

/-!
# Stopped cylinders for H3

A coned annulus explored without contact gives a positive UIPT cylinder.
Distinct stopped cylinders are disjoint, and the cylinders of bad annuli
are contained in the lower-tail event.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open PeelingD2 WithHoles Amplification MartingaleNode

universe u

/-- The UIPT cylinder specified by the state of a reference map at radius r. -/
def layerCylinder (B : PeelingAlgorithm) (r : ℕ) (T : Triangulation) : Set Triangulation :=
  {U | B.theta r U ≠ ⊤ ∧ (B.exploreAt T (B.theta r T)).Same (B.exploreAt U (B.theta r U))}

/-- A layer cylinder is a measurable deterministic-time history class. -/
theorem layerCylinder_eq_history {B : PeelingAlgorithm} (hB : B.IsLayers)
    (r : ℕ) (T : Triangulation) :
    ∃ k : ℕ, B.theta r T = (k : WithTop ℕ) ∧
      B.exploreAt T (B.theta r T) = B.explore T k ∧
      layerCylinder B r T = {U | (B.explore T k).Same (B.explore U k)} := by
  obtain ⟨k, hk, hs, _⟩ := ballState_theta reachableRegions hB T r
  refine ⟨k, hk, hs, ?_⟩
  have he := (stopped_history_eq B (theta_isStoppingTime hB r) hk (same_refl _)).1
  simpa only [layerCylinder, hs] using he

/-- A layer cylinder is measurable. -/
theorem measurableSet_layerCylinder {B : PeelingAlgorithm} (hB : B.IsLayers)
    (r : ℕ) (T : Triangulation) : MeasurableSet (layerCylinder B r T) := by
  obtain ⟨k, _, _, h⟩ := layerCylinder_eq_history hB r T
  rw [h]
  exact measurableSet_history B T k

/-- Two layer cylinders coincide if they have a common representative. -/
theorem layerCylinder_eq_of_mem {B : PeelingAlgorithm} (hB : B.IsLayers)
    {r : ℕ} {T U V : Triangulation}
    (hy : V ∈ layerCylinder B r T) (hz : V ∈ layerCylinder B r U) :
    layerCylinder B r T = layerCylinder B r U := by
  obtain ⟨a, _, ha, _⟩ := layerCylinder_eq_history hB r T
  obtain ⟨b, _, hb, _⟩ := layerCylinder_eq_history hB r U
  obtain ⟨c, _, hc, _⟩ := layerCylinder_eq_history hB r V
  have hva := valid_of_reachable (explore_reachable B T a)
  have hvb := valid_of_reachable (explore_reachable B U b)
  have hvc := valid_of_reachable (explore_reachable B V c)
  have ht := hy.2
  have hu := hz.2
  rw [ha, hc] at ht
  rw [hb, hc] at hu
  have he := same_trans hva ht (same_symm hvb hvc hu)
  ext X
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [ha, hb]
  exact and_congr_right fun _ =>
    ⟨same_trans hvb (same_symm hva hvb he), same_trans hva he⟩

/-- A monogon history with a remaining hole has positive UIPT mass. -/
theorem layerCylinder_pos {B : PeelingAlgorithm} (hB : B.IsLayers) {r : ℕ}
    {T : Triangulation} (hp : T.perimeter = 1)
    (hh : (B.exploreAt T (B.theta r T)).holes ≠ [])
    {μ : Measure Triangulation} (hμ : IsUIPT 1 μ) :
    0 < μ (layerCylinder B r T) := by
  obtain ⟨k, _, hs, he⟩ := layerCylinder_eq_history hB r T
  rw [he, uipt_history B μ T k (hp ▸ hμ)]
  apply ENNReal.ofReal_pos.mpr
  rw [hs] at hh
  let H := B.explore T k
  have hv := valid_of_reachable (explore_reachable B T k)
  have hlen (c : List T.Dart) (hc : c ∈ H.holes) : 1 ≤ c.length :=
    Nat.succ_le_of_lt (List.length_pos_iff.mpr (hv.nonempty c hc))
  have hprod : 0 < (H.holes.map fun c => Z c.length).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (K1Weights.Z_pos partitionFunction (hlen c hc))
  have hsum : 0 < (H.holes.map fun c => cycleWeight c.length).sum := by
    apply List.sum_pos
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact cycleWeight_pos (hlen c hc)
    · simpa using hh
  have hC := K1Weights.C_pos (show 1 ≤ T.perimeter by rw [hp])
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  change 0 < criticalWeight ^ H.innerVertices / C T.perimeter * _ * _
  exact mul_pos (mul_pos (div_pos (pow_pos hw _) hC) hprod) hsum

/-- The stopped history of a bad coned annulus forces a small UIPT root ball
up to a null set. -/
theorem cone_layerCylinder_ae_sub {B : PeelingAlgorithm} (hB : B.IsLayers)
    {A : Annulus} (h₁ : A.innerPerimeter = 1) {r s : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r ≤ A.graph.dist (A.origin A.innerRoot) z)
    (hb : (vertexBall A.graph (A.origin A.innerRoot) r).ncard ≤ s ^ 4)
    {μ : Measure Triangulation} (hμ : IsUIPT 1 μ) :
    ∀ᵐ U ∂μ, U ∈ layerCylinder B r A.coneDisk → U ∈ rootSmallBall r s := by
  filter_upwards [ae_uipt_perimeter measurableSet_history uipt_history B 1 (by decide) μ hμ]
    with U hp hU
  exact A.smallRootBall_of_coneHistory B hB h₁ h hb hp hU.2

/-- The UIPT lower tail bounds the sum of annular completion envelopes over any
countable collection of distinct no-contact cylinders. -/
theorem sum_cone_historyWeight_le {μ : Measure Triangulation} (h₂ : RootVolumeLowerTail μ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type u} [Countable ι] {B : PeelingAlgorithm} (_hB : B.IsLayers) (a : ι → Annulus)
        (p R s : ℕ), IsUIPT 1 μ → 1 ≤ p → 1 ≤ s → B₀ * (s : ℝ) ≤ R →
        (∀ i, (a i).innerPerimeter = 1) →
        (∀ i, ∀ z ∈ (a i).boundaryVertices, R / 3 <
          (a i).graph.dist ((a i).origin (a i).innerRoot) z) →
        (∀ i, (vertexBall (a i).graph ((a i).origin (a i).innerRoot) (R / 3)).ncard ≤ s ^ 4) →
        Function.Injective (fun i => layerCylinder B (R / 3) (a i).coneDisk) →
        (∑' i, ENNReal.ofReal (annularHistoryWeight p
          (B.exploreAt (a i).coneDisk (B.theta (R / 3) (a i).coneDisk)))) ≤
            ENNReal.ofReal (K * (p : ℝ) ^ 2 * ((s : ℝ) / R) ^ D) := by
  obtain ⟨B₀, hB₀, htail⟩ := rootSmallBall_third_le h₂
  obtain ⟨C, hC, hsum⟩ := sum_annularHistoryWeight_le
  refine ⟨B₀, hB₀, fun D hD => ?_⟩
  obtain ⟨L, hL, hroot⟩ := htail D hD
  refine ⟨C * L, mul_pos hC hL, fun {ι} _ {B} hB a p R s hμ hp hs hscale h₁ hn hb hj => ?_⟩
  classical
  let r := R / 3
  let S (i : ι) := layerCylinder B r (a i).coneDisk
  let T (i : ι) := (a i).coneDisk
  have hw (i : ι) := layerCylinder_eq_history hB r (T i)
  choose n htime heq hS using hw
  have hper (i : ι) (j : Fin (B.explore (T i) (n i)).holes.length) :
      1 ≤ (B.explore (T i) (n i)).holes[j].length :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable B (T i) (n i))).nonempty
      _ (List.getElem_mem j.isLt))
  have hset (i : ι) : S i = {U | B.theta r U ≠ ⊤ ∧
      (B.explore (T i) (n i)).Same (B.exploreAt U (B.theta r U))} := by
    change layerCylinder B r (T i) = _
    rw [layerCylinder, heq]
  have hpos (i : ι) : 0 < μ (S i) := by
    apply layerCylinder_pos hB ((a i).coneDisk_perimeter.trans (h₁ i)) _ hμ
    obtain ⟨Reg, hReg⟩ := reachableRegions (T i) _ (explore_reachable B (T i) (n i))
    have hr : IsRegions (B.exploreAt (T i) (B.theta r (T i))) Reg := heq i ▸ hReg
    obtain ⟨c, ⟨hc, _⟩, _⟩ := (a i).coneHistory_existsUnique_region B hB (h₁ i) (hn i) hr
    intro hnil
    rw [hnil] at hc
    exact List.not_mem_nil hc
  have hdis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj' =>
      hij (hj (layerCylinder_eq_of_mem hB hi hj'))
  have hbound := hsum μ B (B.theta r) T n p hμ (theta_isStoppingTime hB r) hp
    (fun i => (a i).coneDisk_perimeter.trans (h₁ i)) hper
  dsimp only at hbound
  simp_rw [← hset] at hbound
  have hW := hbound hpos (fun i => measurableSet_layerCylinder hB r (T i)) hdis
  have hU : μ (⋃ i, S i) ≤ μ (rootSmallBall r s) := by
    apply measure_mono_ae
    have H (i : ι) := cone_layerCylinder_ae_sub hB (h₁ i) (fun z hz => (hn i z hz).le)
      (hb i) hμ
    filter_upwards [ae_all_iff.mpr H] with U hU hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact hU i hi
  simp only [← heq] at hW
  refine hW.trans ((mul_right_mono (hU.trans (hroot R s hs hscale))).trans_eq ?_)
  change ENNReal.ofReal (C * (p : ℝ) ^ 2) * ENNReal.ofReal (L * ((s : ℝ) / R) ^ D) = _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (p : ℝ) ^ 2)]
  congr 1
  ring

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
