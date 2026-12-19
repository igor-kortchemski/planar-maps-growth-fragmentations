/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutExtinction
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutSmall
public import PlanarMapsGrowthFragmentations.Limit.GenerationsSummability

/-!
# Small cuts preserve every positive tail supremum
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellLaw.Measurable CellLaw.FirstGeneration CellScale LampertiPath

private theorem rootJump_pos {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) (j : ℕ) :
    0 < (jumpTime f j).toNNReal := by
  obtain ⟨_, -, -, hzero, -⟩ := hf.2.2.2.1
  have hj := (jumpTime_jumpSize_enumeration hf.2.1 hzero hf.2.2.2.2.2).1 j
  by_contra! h
  have hpos := hj.1
  rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hpos
  exact (lt_irrefl _ hpos)

private theorem rootJump_ne_top {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) (j : ℕ) :
    jumpTime f j ≠ ⊤ := by
  obtain ⟨_, -, -, hzero, -⟩ := hf.2.2.2.1
  obtain ⟨t, ht⟩ := exists_isRankedJump hf.2.1 hzero hf.2.2.2.2.2 j
  rw [jumpTime_of_isRankedJump hf.2.1 hzero ht]
  exact ENNReal.coe_ne_top

private theorem birthTime_pos {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hc : 0 < c) (hy : RegularCellDrivers γ y)
    (hreg : CellPathRegularity (cell γ c y [])) {u : Ulam} (hu : u ≠ []) :
    0 < birthTime γ c y u := by
  induction u using List.reverseRecOn with
  | nil => exact (hu rfl).elim
  | append_singleton v j _ =>
    rw [birthTime_append_singleton hc hy]
    exact (by simpa only [ENNReal.coe_toNNReal (rootJump_ne_top hreg j), ENNReal.coe_zero]
      using ENNReal.coe_lt_coe.mpr (rootJump_pos hreg j) :
        0 < jumpTime (cell γ c y []) j).trans_le (le_add_of_nonneg_right bot_le)

private theorem small_time_tail_bound {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) {k : ℕ}
    (hs : (∑' u, ⨆ t, ENNReal.ofReal (cell γ c y u t ^ 3)) ≠ ⊤)
    {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ t < T, (∑' u : ↥(ulamBlock k)ᶜ,
      ENNReal.ofReal (cellAt γ c y u t ^ 3)) ≤ b := by
  classical
  let I := ↥(ulamBlock k)ᶜ
  let M (u : I) := ⨆ t, ENNReal.ofReal (cell γ c y u t ^ 3)
  have hM : (∑' u, M u) ≠ ⊤ :=
    ne_top_of_le_ne_top hs (ENNReal.tsum_comp_le_tsum_of_injective
      (f := (Subtype.val : I → Ulam)) Subtype.val_injective
      (fun u => ⨆ t, ENNReal.ofReal (cell γ c y u t ^ 3)))
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hM)).2 b hb)
  have hpos (u : I) : 0 < birthTime γ c y u := by
    apply birthTime_pos hc hy
      (cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
        hy.nonneg hy.infinite hy.ties [])
    intro he
    exact u.2 (by simp [he, ulamBlock])
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ u ∈ S, (t : ℝ≥0∞) < birthTime γ c y u := by
    apply (Finset.eventually_all S).2
    intro u _
    exact ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds (by simpa using hpos u))
  obtain ⟨T, hT, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let T' : ℝ≥0 := T.toNNReal
  have hT' : 0 < T' := Real.toNNReal_pos.mpr hT
  refine ⟨T', hT', fun t ht => ?_⟩
  have htS : ∀ u ∈ S, (t : ℝ≥0∞) < birthTime γ c y u := by
    apply hball
    change dist (t : ℝ) 0 < T
    rw [Real.dist_eq, sub_zero]
    have ht' : (t : ℝ) < T := by
      change (t : ℝ) < (T.toNNReal : ℝ) at ht
      rwa [Real.coe_toNNReal _ hT.le] at ht
    exact (abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2)).trans_lt ht'
  let F (u : I) := ENNReal.ofReal (cellAt γ c y u t ^ 3)
  have hFS : (∑ u ∈ S, F u) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    simp [F, cellAt, (htS u hu).not_ge]
  have hle (u : I) : F u ≤ M u := by
    unfold F cellAt
    split_ifs
    · exact le_iSup (fun s => ENNReal.ofReal (cell γ c y u s ^ 3)) _
    · simp
  change (∑' u, F u) ≤ b
  rw [← ENNReal.sum_add_tsum_compl S F, hFS, zero_add]
  exact (ENNReal.tsum_le_tsum (fun u : ↥(↑S : Set I)ᶜ => hle u)).trans (hS S le_rfl).le

/-- Under the generation bounds, sufficiently small cuts preserve a positive full tail
supremum. The root ranks in each surviving forest are ordered by the original sizes. -/
theorem eventually_cutTailSup_eq {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) {k : ℕ}
    (hs : (∑' u, ⨆ t, ENNReal.ofReal (cell γ c y u t ^ 3)) ≠ ⊤)
    (hsum : (∑' n, ⨆ u : Generations.generation n,
      ENNReal.ofReal (absorptionTime (cell γ c y u))) ≠ ⊤)
    (hf : ∀ n, (∑' u : Generations.generation n,
      ENNReal.ofReal (absorptionTime (cell γ c y u)) ^ 5) ≠ ⊤)
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) {r : ℕ → ℕ → ℕ}
    (hr : ∀ n, StrictMono (r n))
    (hrange : ∀ n, range (r n) = {j | a n < (jumpTime (cell γ c y []) j).toNNReal})
    (hpos : 0 < tailSup γ c (fun _ : Unit => y) k ()) :
    ∀ᶠ n in atTop, cutTailSup γ c y k (r n) = tailSup γ c (fun _ : Unit => y) k () := by
  classical
  let A (u : Ulam) := ENNReal.ofReal (absorptionTime (cell γ c y u))
  obtain ⟨b, hb, hbs⟩ := exists_between hpos
  obtain ⟨T, hT, hbound⟩ := small_time_tail_bound (k := k) hc hy hs hb
  let d : ℝ≥0 := T / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdT : (d : ℝ≥0∞) + (d : ℝ≥0∞) = T := by
    rw [← ENNReal.coe_add]
    congr 1
    dsimp [d]
    ring
  have hfinite := finite_large_familyBudget (A := A) hsum hf (ε := (d : ℝ≥0∞))
    (ENNReal.coe_pos.mpr hd)
  let F := hfinite.toFinset ∪ Finset.range k
  have hreg := cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
    hy.nonneg hy.infinite hy.ties []
  have hF : ∀ᶠ n in atTop, ∀ j ∈ F, a n < (jumpTime (cell γ c y []) j).toNNReal := by
    apply (Finset.eventually_all F).2
    intro j _
    exact ha.eventually (Iio_mem_nhds (rootJump_pos hreg j))
  filter_upwards [hF, ha.eventually (Iio_mem_nhds hd)] with n hn hnd
  apply cutTailSup_eq_of_deleted_eq_zero (hr n).injective
    (rank_initial_segment (hr n) (fun j hj => by
      rw [hrange]
      exact hn j (Finset.mem_union_right _ (Finset.mem_range.mpr hj)))) hbs hbound
  intro t ht u hu
  have hun : u ≠ [] := by
    rintro rfl
    exact hu ⟨[], rfl⟩
  obtain ⟨v, j, rfl⟩ : ∃ v j, u = v ++ [j] := by
    induction u using List.reverseRecOn with
    | nil => exact (hun rfl).elim
    | append_singleton v j _ => exact ⟨v, j, rfl⟩
  have hj : j ∉ range (r n) := fun h =>
    hu (append_singleton_mem_range_relabelWord (r n) v h)
  have hjF : j ∉ F := fun h => hj ((hrange n).symm ▸ hn j h)
  have hjb : familyAbsorptionBudget A j < (d : ℝ≥0∞) := by
    apply lt_of_not_ge
    intro h
    exact hjF (Finset.mem_union_left _ (hfinite.mem_toFinset.mpr h))
  have hja : (jumpTime (cell γ c y []) j).toNNReal ≤ a n := by
    rw [hrange] at hj
    exact le_of_not_gt hj
  apply cellAt_eq_zero_of_familyBudget (cell_regularity_of_regular_drivers hc hy.cadlag
    hy.zero hy.decay hy.lifetime hy.nonneg hy.infinite hy.ties) j v
  calc
    _ ≤ (d : ℝ≥0∞) + d := add_le_add (by
      rw [← ENNReal.coe_toNNReal (rootJump_ne_top hreg j), ENNReal.coe_le_coe]
      exact hja.trans hnd.le) hjb.le
    _ = T := hdT
    _ ≤ t := ENNReal.coe_le_coe.mpr ht

end PlanarMapsGrowthFragmentations.TailAtomless
