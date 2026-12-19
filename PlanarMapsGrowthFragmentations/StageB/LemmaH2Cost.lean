/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Layers.CostHeight
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Walk

/-!
# Layer cost of a daughter trial
-/

@[expose] public section

open scoped Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2

/-- The layer cost along a sequence of successive child perimeters. -/
noncomputable def perimeterPathCost (z : ℕ) : List ℕ → ℝ
  | [] => 0
  | y :: path => stepCost z y + perimeterPathCost y path

theorem stepCost_le_displacement {m z y : ℕ} (hm : 1 ≤ m)
    (hz : m ≤ z) (hy : y ≤ z + 1) :
    stepCost z y ≤ (2 + (z : ℝ) - (y : ℝ)) / m := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : y ≤ z
  · have hzy : (0 : ℝ) ≤ (z : ℝ) - y := sub_nonneg.mpr (by exact_mod_cast h)
    rw [stepCost_of_le h]
    exact (div_le_div_of_nonneg_left hzy hm₀ (by exact_mod_cast hz)).trans
      (div_le_div_of_nonneg_right (by linarith) hm₀.le)
  · have he : y = z + 1 := by omega
    subst y
    rw [stepCost_succ, Nat.cast_add, Nat.cast_one, show 2 + (z : ℝ) - (z + 1) = 1 by ring]
    exact one_div_le_one_div_of_le hm₀ (by exact_mod_cast (hz.trans (Nat.le_succ z)))

/-- While the spine stays above a cutoff, its accumulated layer cost is bounded in
terms of the number of steps and the net displacement. -/
theorem perimeterPathCost_le {m z : ℕ} (hm : 1 ≤ m) (hz : m ≤ z) (path : List ℕ)
    (hmin : ∀ y ∈ path, m ≤ y)
    (hup : (z :: path).IsChain fun x y => y ≤ x + 1) :
    perimeterPathCost z path ≤ (2 * (path.length : ℝ) + (z : ℝ) - path.getLastD z) / m := by
  induction path generalizing z with
  | nil => simp [perimeterPathCost]
  | cons y ys ih =>
    have hy := hmin y List.mem_cons_self
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hup
    have hend : (y :: ys).getLastD z = ys.getLastD y := by cases ys <;> rfl
    rw [perimeterPathCost, hend, List.length_cons, Nat.cast_succ]
    apply (add_le_add (stepCost_le_displacement hm hz hstep)
      (ih hy (fun k hk => hmin k (List.mem_cons_of_mem _ hk)) hrest)).trans
    rw [← add_div]
    exact le_of_eq (by congr 1; ring)

/-- At the daughter-trial horizon, every path that stays in the live band has cost
of order the square root of the daughter perimeter scale. A final step adds at most one. -/
theorem daughter_pathCost_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (p b : ℕ), 1 ≤ p → ∀ path : List ℕ,
      path.length ≤ ⌈16 / Lemma25Node.walkTail p⌉₊ →
      (∀ y ∈ path, b + 16 * p ≤ y) →
      ((b + 32 * p) :: path).IsChain (fun x y => y ≤ x + 1) →
      ∀ y : ℕ, perimeterPathCost (b + 32 * p) path +
        stepCost (path.getLastD (b + 32 * p)) y ≤ K * √(p : ℝ) := by
  obtain ⟨A, hA, htime⟩ := daughter_walk_horizon_le
  refine ⟨A / 8 + 2, by positivity, fun p b hp path hlen hmin hup y => ?_⟩
  let z := b + 32 * p
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 ≤ 16 * p := by omega
  have hz : 16 * p ≤ z := by dsimp [z]; omega
  have hL : (path.length : ℝ) ≤ A * (p : ℝ) ^ (3 / 2 : ℝ) :=
    (by exact_mod_cast hlen : (path.length : ℝ) ≤ ⌈16 / Lemma25Node.walkTail p⌉₊).trans
      (htime p hp)
  have he : b + 16 * p ≤ path.getLastD z := by
    cases path with
    | nil =>
      simp only [List.getLastD_nil, z]
      omega
    | cons hd tl =>
      apply hmin
      cases tl with
      | nil => simp
      | cons a tl =>
        rw [show (hd :: a :: tl).getLastD z = (a :: tl).getLastD hd from rfl]
        exact List.getLastD_mem_cons
  have hgap : (z : ℝ) - path.getLastD z ≤ 16 * (p : ℝ) := by
    have he' : (b : ℝ) + 16 * (p : ℝ) ≤ path.getLastD z := by exact_mod_cast he
    dsimp [z]
    push_cast
    linarith
  have hline := perimeterPathCost_le h₁ hz path (fun x hx =>
    (Nat.le_add_left (16 * p) b).trans (hmin x hx)) hup
  have hsqrt : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * √(p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
    rw [← Real.rpow_add hp₀]
    norm_num
  have hroot : 1 ≤ √(p : ℝ) := by simpa using Real.sqrt_le_sqrt hp₁
  rw [hsqrt] at hL
  calc
    _ ≤ (2 * (path.length : ℝ) + (z : ℝ) - path.getLastD z) / ((16 * p : ℕ) : ℝ) + 1 :=
      add_le_add hline (stepCost_le_one _ _)
    _ ≤ ((A / 8) * √(p : ℝ) + 1) + 1 := by
      push_cast
      apply add_le_add_left
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    _ ≤ _ := by nlinarith

/-- In a layer exploration, every boundary origin has height at most the cost of its hole
plus one. This includes holes frozen by the perimeter threshold. -/
theorem hole_height_le_cost_add_one {A : PeelingAlgorithm} {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {T : Triangulation} {n : ℕ} {x : List T.Dart × ℝ} (hx : x ∈ A.costHoles T n)
    {d : T.Dart} (hd : d ∈ x.1) : (T.height (T.origin d) : ℝ) ≤ x.2 + 1 := by
  have hc := mem_holes_of_mem_costHoles hx
  obtain ⟨r, hr⟩ := (layersState_explore reachableRegions hA T n).flat _ hc
  have hrmin (e : T.Dart) (he : e ∈ x.1) : r ≤ T.height (T.origin e) := by
    rcases hr e he with h | h <;> omega
  have hrmax : (T.height (T.origin d) : ℝ) ≤ (r : ℝ) + 1 := by
    have hh : T.height (T.origin d) ≤ r + 1 := by rcases hr d hd with h | h <;> omega
    exact_mod_cast hh
  have hravg := le_meanHeight (List.ne_nil_of_mem hd) hrmin
  have havg := meanHeight_le_cost reachableRegions hA T n x hx
  linarith

/-- On the retained daughter-trial paths, the layer algorithm can follow the sole active
hole with a deterministic choice. Perimeters below the threshold do not participate. -/
theorem layer_next_of_unique_active {T : Triangulation} {n : ℕ} {b : ℝ}
    {c : List T.Dart} (hc : c ∈ ((layersAlgorithm reachableRegions b).explore T n).holes)
    (hb : b ≤ c.length)
    (hunique : ∀ q ∈ ((layersAlgorithm reachableRegions b).explore T n).holes,
      b ≤ q.length → q = c) :
    ∃ d ∈ c, (layersAlgorithm reachableRegions b).next T
      ((layersAlgorithm reachableRegions b).explore T n) = some d := by
  let A := layersAlgorithm reachableRegions b
  let S := A.explore T n
  have hS := explore_reachable A T n
  obtain ⟨R, hR⟩ := reachableRegions T S hS
  have hv := valid_of_reachable hS
  have hs := (layersState_explore reachableRegions
    (layersAlgorithm_isLayers reachableRegions b) T n).candidates_spec (b := b) hv hR
  cases hd : A.next T S with
  | none =>
    change (layersCandidates b S).head? = none at hd
    rw [hd] at hs
    have hmem : c ∈ S.holes.filter (fun q => b ≤ q.length) :=
      List.mem_filter.mpr ⟨hc, by simpa using hb⟩
    rw [hs] at hmem
    simp at hmem
  | some d =>
    change (layersCandidates b S).head? = some d at hd
    rw [hd] at hs
    obtain ⟨q, hq, hbq, hdq⟩ := mem_activeDarts.mp hs.1
    exact ⟨d, hunique q hq hbq ▸ hdq, rfl⟩

end LemmaH2
end PlanarMapsGrowthFragmentations
