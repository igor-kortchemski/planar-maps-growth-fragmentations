/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClock
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# The ancestry sum and the layer at birth
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Twigs

/-- The layer that first activates a twig. A nonexistent twig has infinite birth layer. -/
noncomputable def birthLayer (A : PeelingAlgorithm) (T : Triangulation) : Ulam → ℕ∞
  | [] => 0
  | j :: u =>
    if h : ∃ k, BornAt A T u j k then minOn T.toRootedMap (A.cycle T u (Nat.find h)) + 1
    else ⊤

/-- A daughter's birth layer is one above the minimum of the mother's splitting cycle. -/
theorem birthLayer_eq {A : PeelingAlgorithm} {T : Triangulation} {u : Ulam} {j k : ℕ}
    (h : BornAt A T u j k) :
    birthLayer A T (j :: u) = minOn T.toRootedMap (A.cycle T u k) + 1 := by
  have he : ∃ l, BornAt A T u j l := ⟨k, h⟩
  rw [birthLayer, dite_eq_left he, (Nat.find_spec he).unique h]

/-- The gate by the actual birth layer is valid also for a twig absent from the map. -/
theorem sizeAtHeight_eq_gated_sampled {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : Ulam) (p : ℕ) {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    (A.sizeAtHeight T u ⌊c * t⌋₊ : ℝ) / p =
      if (birthLayer A T u : ℝ≥0∞) / (c : ℝ≥0∞) ≤ (t : ℝ≥0∞) then
        K4InverseSampling.sampledPath c (absoluteHeight A T u)
          (fun k => ((A.cycle T u k).length : ℝ) / p) t else 0 := by
  cases u with
  | nil => simpa [birthLayer] using sizeAtHeight_root_eq_sampled hA T p c t
  | cons j u =>
    by_cases h : A.twigStart T (j :: u) = none
    · have hnot : ¬ ∃ k, BornAt A T u j k := by
        rintro ⟨k, z, y, hz, hzy, hy⟩
        simp [h] at hy
      rw [K13Geometry.sizeAtHeight_of_none h]
      simp [birthLayer, hnot, ENNReal.coe_ne_top]
    · obtain ⟨k, hk⟩ := exists_bornAt h
      by_cases hl : minOn T.toRootedMap (A.cycle T u k) = ⊤
      · rw [K13Geometry.sizeAtHeight_daughter hA hk, birthLayer_eq hk, hl]
        simp [ENNReal.coe_ne_top]
      · rw [sizeAtHeight_daughter_eq_sampled hA hk hl p hc,
          birthLayer_eq hk, ← ENat.natCast_toNat hl, ENat.toENNReal_add, ENat.toENNReal_coe,
          ENat.toENNReal_one]
        simp only [K4InverseSampling.activationLevel, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, absoluteHeight_eq hA hl, Nat.cast_add, Nat.cast_one]
        rw [← ENNReal.coe_one, ← ENNReal.coe_natCast, ← ENNReal.coe_add,
          ← ENNReal.coe_div hc.ne']
        simp only [ENNReal.coe_le_coe]

/-- The birth layer lies between the initial minimum and that minimum plus one. -/
theorem minOn_le_birthLayer {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : Ulam) :
    minOn T.toRootedMap (A.cycle T u 0) ≤ birthLayer A T u ∧
      birthLayer A T u ≤ minOn T.toRootedMap (A.cycle T u 0) + 1 := by
  cases u with
  | nil =>
    simp [minOn_start_nil, birthLayer]
  | cons j u =>
    by_cases h : ∃ k, BornAt A T u j k
    · obtain ⟨k, hk⟩ := h
      rw [birthLayer_eq hk]
      obtain ⟨hlo, hhi⟩ := K13Geometry.minHeight_at_daughter_birth hA hk
      exact ⟨hhi, add_le_add_left hlo 1⟩
    · have hnone : A.twigStart T (j :: u) = none := by
        by_contra hn
        exact h (exists_bornAt hn)
      simp [birthLayer, h, PeelingAlgorithm.cycle, hnone]

/-- The error between the actual birth layer and the sum of relative birth heights is bounded
by the depth plus one. -/
theorem birthLayer_sum_compare {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : Ulam) :
    (u.tails.map (A.birthHeight T)).sum ≤ birthLayer A T u ∧
      birthLayer A T u ≤ (u.tails.map (A.birthHeight T)).sum + (u.length + 1 : ℕ∞) := by
  obtain ⟨hlo, hhi⟩ := K13Geometry.minHeight_birthHeight_sum_compare hA T u
  obtain ⟨hle, hge⟩ := minOn_le_birthLayer hA T u
  exact ⟨hlo.trans hle, hge.trans (by simpa only [add_assoc] using add_le_add_left hhi 1)⟩

private theorem scaleBirthSum (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) (c : ℝ≥0∞) :
    ((u.tails.map (A.birthHeight T)).sum : ℝ≥0∞) / c =
      (u.tails.map (fun v => (A.birthHeight T v : ℝ≥0∞) / c)).sum := by
  generalize u.tails = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, ENat.toENNReal_add, ENNReal.add_div, ih]

/-- Joint limits of the relative birth-height marks determine the limit of each scaled absolute
birth layer. The statement covers sequences of maps and arbitrary diverging meshes. -/
theorem tendsto_birthLayer {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    {γ : ℝ} {a : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (u : Ulam)
    (h : ∀ v ∈ u.tails, Tendsto (fun n => (A.birthHeight (T n) v : ℝ≥0∞) / c n)
      atTop (𝓝 (birthAge γ a y v))) :
    Tendsto (fun n => (birthLayer A (T n) u : ℝ≥0∞) / c n) atTop (𝓝 (birthTime γ a y u)) := by
  have hsum : ∀ l : List Ulam, (∀ v ∈ l, Tendsto
        (fun n => (A.birthHeight (T n) v : ℝ≥0∞) / c n) atTop (𝓝 (birthAge γ a y v))) →
      Tendsto (fun n => (l.map (fun v => (A.birthHeight (T n) v : ℝ≥0∞) / c n)).sum)
        atTop (𝓝 (l.map (birthAge γ a y)).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      exact (hl j List.mem_cons_self).add (ih fun v hv => hl v (List.mem_cons_of_mem j hv))
  have htime : ∀ v : Ulam, (v.tails.map (birthAge γ a y)).sum = birthTime γ a y v := by
    intro v
    induction v with
    | nil => simp [birthAge, birthTime]
    | cons j v ih => simp only [List.tails_cons, List.map_cons, List.sum_cons, ih, birthTime,
        add_comm]
  have hmain := hsum u.tails h
  simp_rw [htime u, ← scaleBirthSum] at hmain
  have hsmall : Tendsto (fun n => ((u.length + 1 : ℕ) : ℝ≥0∞) / c n) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp hc).const_mul ((u.length + 1 : ℕ) : ℝ≥0)
    have hh' := ENNReal.tendsto_coe.mpr (by simpa only [mul_zero] using hh)
    apply hh'.congr'
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, ENNReal.coe_natCast, ENNReal.coe_mul,
      ENNReal.coe_inv hn.ne', div_eq_mul_inv]
  have hu := hmain.add hsmall
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hmain hu
  · intro n
    exact ENNReal.div_le_div_right (ENat.toENNReal_mono (birthLayer_sum_compare hA (T n) u).1) _
  · intro n
    dsimp
    rw [← ENNReal.add_div, ← ENat.toENNReal_coe, ← ENat.toENNReal_add]
    apply ENNReal.div_le_div_right _ _
    exact ENat.toENNReal_mono (by simpa only [ENat.natCast_add, ENat.natCast_one] using
      (birthLayer_sum_compare hA (T n) u).2)

end PlanarMapsGrowthFragmentations.Corollary19Node
