/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Contraction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability of the ranking

If the coordinates of a countable random family are measurable, its ranking is a measurable map to
`ℓ³↓`. There is no assumption on signs or on summability: the ranking ignores negative terms, and it
is `0` on the measurable event where the cubes are not summable.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

variable {J Ω : Type*} [MeasurableSpace Ω]

/-- A map to `ℓ³↓` is measurable as soon as its coordinates are. -/
theorem measurable_of_eval {f : Ω → Ell3Dec} (h : ∀ i, Measurable fun ω => f ω i) :
    Measurable f := by
  rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := Ell3Dec), borel_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  have hi := (h i).comap_le
  rwa [BorelSpace.measurable_eq (α := ℝ)] at hi

/-- The event that at least `n` coordinates exceed `a` is measurable. -/
theorem measurableSet_le_encard [Countable J] {x : Ω → J → ℝ}
    (hx : ∀ j, Measurable fun ω => x ω j) (a : ℝ) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) ≤ {j | a < x ω j}.encard} := by
  have heq : {ω | (n : ℕ∞) ≤ {j | a < x ω j}.encard} =
      ⋃ F : {F : Finset J // F.card = n}, ⋂ j : F.1, {ω | a < x ω j} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨t, ht, htn⟩ := exists_subset_encard_eq h
      have hfin : t.Finite := finite_of_encard_eq_coe htn
      refine ⟨⟨hfin.toFinset, ?_⟩, fun j => ht (hfin.mem_toFinset.1 j.2)⟩
      rw [hfin.encard_eq_coe_toFinset_card] at htn
      exact_mod_cast htn
    · rintro ⟨⟨F, hF⟩, h⟩
      rw [← hF, ← encard_coe_eq_coe_finsetCard]
      exact encard_mono fun j hj => h ⟨j, hj⟩
  rw [heq]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_const (hx j)

/-- The event that the cubes of a nonnegative family are summable is measurable. -/
theorem measurableSet_summable_cube [Countable J] {x : Ω → J → ℝ}
    (hx : ∀ j, Measurable fun ω => x ω j) (h0 : ∀ ω j, 0 ≤ x ω j) :
    MeasurableSet {ω | Summable fun j => x ω j ^ 3} := by
  have heq : {ω | Summable fun j => x ω j ^ 3} =
      {ω | ∑' j, ENNReal.ofReal (x ω j ^ 3) < ∞} := by
    ext ω
    constructor
    · intro h
      exact h.tsum_ofReal_lt_top
    · intro h
      refine (ENNReal.summable_toReal (ne_of_lt h)).congr fun j => ?_
      exact ENNReal.toReal_ofReal (pow_nonneg (h0 ω j) 3)
  rw [heq]
  exact measurableSet_lt (Measurable.tsum fun j => ((hx j).pow_const 3).ennreal_ofReal)
    measurable_const

private theorem measurable_ranked_of_nonneg [Countable J] {x : Ω → J → ℝ}
    (hx : ∀ j, Measurable fun ω => x ω j) (h0 : ∀ ω j, 0 ≤ x ω j) :
    Measurable fun ω => ranked (x ω) := by
  apply measurable_of_eval
  intro i
  have hpos (q : ℝ) (hq : 0 < q) : MeasurableSet {ω | q < ranked (x ω) i} := by
    have heq : {ω | q < ranked (x ω) i} = {ω | Summable fun j => x ω j ^ 3} ∩
        {ω | ((i + 1 : ℕ) : ℕ∞) ≤ {j | q < x ω j}.encard} := by
      ext ω
      by_cases hs : Summable fun j => x ω j ^ 3
      · simp only [mem_ofPred_eq, mem_inter_iff, hs, true_and]
        exact lt_ranked_apply_iff (x ω) (h0 ω) hs hq i
      · simp only [mem_ofPred_eq, mem_inter_iff, hs, false_and, iff_false, not_lt]
        rw [ranked_eq_zero_of_not_summable (x ω) (h0 ω) hs]
        exact hq.le
    rw [heq]
    exact (measurableSet_summable_cube hx h0).inter (measurableSet_le_encard hx q _)
  apply measurable_of_Ioi
  intro a
  by_cases ha : 0 ≤ a
  · have heq : (fun ω => ranked (x ω) i) ⁻¹' Ioi a =
        ⋃ q : {q : ℚ // a < q}, {ω | (q : ℝ) < ranked (x ω) i} := by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
        exact ⟨⟨q, hq⟩, hq'⟩
      · rintro ⟨q, hq⟩
        exact q.2.trans hq
    rw [heq]
    exact MeasurableSet.iUnion fun q => hpos q (ha.trans_lt q.2)
  · have heq : (fun ω => ranked (x ω) i) ⁻¹' Ioi a = univ :=
      eq_univ_of_forall fun ω => (not_le.1 ha).trans_le ((ranked (x ω)).2.2 i)
    rw [heq]
    exact MeasurableSet.univ

/-- **Measurability of the ranking.** If every coordinate of a countable family is measurable, so is
its ranking, including on the event where the cubes are not summable. -/
theorem measurable_ranked [Countable J] {x : Ω → J → ℝ} (hx : ∀ j, Measurable fun ω => x ω j) :
    Measurable fun ω => ranked (x ω) := by
  have h := measurable_ranked_of_nonneg (x := fun ω j => max (x ω j) 0)
    (fun j => (hx j).max measurable_const) fun ω j => le_max_right _ _
  simpa only [ranked_max_zero] using h

/-- The ranking is measurable for the product σ-algebra. -/
theorem measurable_ranked_pi [Countable J] : Measurable (ranked : (J → ℝ) → Ell3Dec) :=
  measurable_ranked fun j => measurable_pi_apply j

/-- If every coordinate of a countable family is a.e. measurable, so is its ranking. -/
theorem aemeasurable_ranked [Countable J] {μ : Measure Ω} {x : Ω → J → ℝ}
    (hx : ∀ j, AEMeasurable (fun ω => x ω j) μ) : AEMeasurable (fun ω => ranked (x ω)) μ :=
  measurable_ranked_pi.comp_aemeasurable (AEMeasurable.of_eval hx)

end NodeB2

end PlanarMapsGrowthFragmentations
