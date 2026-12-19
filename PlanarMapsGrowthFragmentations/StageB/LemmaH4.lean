/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume
public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# Small balls centered on the boundary of a Boltzmann disk
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations

/-- The expected number of boundary vertices with small radius-`R` balls in a Boltzmann disk. -/
def H4 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ (R s p : ℕ), 1 ≤ s → C₀ * s ≤ R → R ^ 2 ≤ p →
      (∫⁻ T, ({x ∈ T.boundaryVertices |
          {v : T.Vertex | T.graph.dist x v ≤ R}.ncard ≤ s ^ 4}.ncard : ℝ≥0∞)
        ∂boltzmann p) ≤ ENNReal.ofReal (C * p * ((s : ℝ) / R) ^ D)

private theorem boundary_count_le_sum {T : Triangulation} {p R s : ℕ} (hp : T.perimeter = p) :
    ({x ∈ T.boundaryVertices |
        {v : T.Vertex | T.graph.dist x v ≤ R}.ncard ≤ s ^ 4}.ncard : ℝ≥0∞) ≤
      ∑ i : Fin p, (LemmaF.boundarySmallBall i R s).indicator 1 T := by
  classical
  let f (i : Fin p) := T.origin (PeelingD2.contour T.toRootedMap i)
  let I := Finset.univ.filter (fun i : Fin p => T ∈ LemmaF.boundarySmallBall i R s)
  have hsub : {x ∈ T.boundaryVertices |
      {v : T.Vertex | T.graph.dist x v ≤ R}.ncard ≤ s ^ 4} ⊆ ↑(I.image f) := by
    rintro x ⟨hx, hball⟩
    rw [PeelingD2.boundaryVertices_eq T.perimeter_pos] at hx
    obtain ⟨k, rfl⟩ := hx
    let i : Fin p := ⟨k % T.perimeter, hp ▸ Nat.mod_lt _ T.perimeter_pos⟩
    have hi : (i : ℕ) < T.boundary.length := by
      rw [PeelingD2.length_boundary, hp]
      exact i.isLt
    have hf : f i = T.origin (PeelingD2.contour T.toRootedMap k) := by
      exact congrArg T.origin (PeelingD2.contour_mod T.perimeter_pos k)
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hf⟩
    refine ⟨T.boundary[(i : ℕ)]'hi, List.getElem?_eq_getElem hi, ?_⟩
    rw [PeelingD2.getElem_boundary hi]
    change {v | T.graph.dist (f i) v ≤ R}.ncard ≤ s ^ 4
    rw [hf]
    exact hball
  have hc := Set.ncard_le_ncard hsub (I.image f).finite_toSet
  have hs : ∑ i : Fin p, (LemmaF.boundarySmallBall i R s).indicator (1 : Triangulation → ℝ≥0∞) T =
      (I.card : ℝ≥0∞) := by
    simp [I, Set.indicator_apply]
  rw [hs]
  rw [Set.ncard_coe_finset] at hc
  exact_mod_cast hc.trans (Finset.card_image_le (s := I) (f := f))

/-- Summing the index-wise consequence of Lemma F bounds the boundary first moment. -/
theorem h4_of_lemmaF (hF : LemmaF.BoundarySmallBallWithReservoir) : H4 := by
  obtain ⟨C₀, hC₀, htail⟩ := hF.tail
  refine ⟨max C₀ 1, hC₀.trans_le (le_max_left ..), fun D hD => ?_⟩
  obtain ⟨C, hC, h⟩ := htail D hD
  refine ⟨C, hC, fun R s p hs hrs hRp => ?_⟩
  have hsR : s ≤ R := by
    exact_mod_cast
      (show (s : ℝ) ≤ R from
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right ..)).trans hrs)
  have hp : R * s ≤ p := (Nat.mul_le_mul_left R hsR).trans (by simpa [pow_two] using hRp)
  have hscale : C₀ * (s : ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)).trans hrs
  let E (i : Fin p) := toMeasurable (boltzmann p) (LemmaF.boundarySmallBall i R s)
  have hm (i : Fin p) : MeasurableSet (E i) := measurableSet_toMeasurable _ _
  calc
    _ ≤ ∫⁻ T, ∑ i : Fin p, (E i).indicator (1 : Triangulation → ℝ≥0∞) T ∂boltzmann p := by
      apply lintegral_mono_ae
      filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
      refine (boundary_count_le_sum hT.2).trans (Finset.sum_le_sum fun i _ => ?_)
      exact Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => zero_le) _
    _ = ∑ i : Fin p, boltzmann p (LemmaF.boundarySmallBall i R s) := by
      rw [lintegral_finsetSum (f := fun i => (E i).indicator (1 : Triangulation → ℝ≥0∞))
        Finset.univ (fun i _ => measurable_const.indicator (hm i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator_one (hm i)]
      exact measure_toMeasurable _
    _ ≤ ∑ _i : Fin p, ENNReal.ofReal (C * ((s : ℝ) / R) ^ D) :=
      Finset.sum_le_sum fun i _ => h R s p (hs.trans hsR) hs hscale hp i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end PlanarMapsGrowthFragmentations
