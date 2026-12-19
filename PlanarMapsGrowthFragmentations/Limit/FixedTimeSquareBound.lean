/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.FixedTimeSquareCell
public import PlanarMapsGrowthFragmentations.Limit.FixedTimeSummability

/-!
# The fixed-time square bound

The expected square contributions of the cells alive at the observation time telescope
against the expected birth-square contributions of successive generations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open BGW.Skorokhod
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.FixedTime

open Xi LampertiPath CellCanonical

private abbrev Generation (n : ℕ) := {u : Ulam // u.length = n}

private def daughtersEquiv (n : ℕ) : Generation n × ℕ ≃ Generation (n + 1) where
  toFun p := ⟨p.2 :: p.1.1, by simp [p.1.2]⟩
  invFun v := match v with
    | ⟨[], h⟩ => (Nat.noConfusion h)
    | ⟨j :: u, h⟩ => (⟨u, Nat.succ.inj h⟩, j)
  left_inv := fun _ => rfl
  right_inv v := by
    rcases v with ⟨_ | ⟨j, u⟩, h⟩
    · exact Nat.noConfusion h
    · rfl

private def generationEquiv : (Σ n, Generation n) ≃ Ulam where
  toFun p := p.2.1
  invFun u := ⟨u.length, ⟨u, rfl⟩⟩
  left_inv := by rintro ⟨n, u, rfl⟩; rfl
  right_inv := fun _ => rfl

private theorem lintegral_product_cellAt_sq {γ : ℝ} {ν : Measure DLoc}
    [IsProbabilityMeasure ν] (R : RegularPath γ ν) (hν : IsXi (fun f : DLoc => f.1) ν)
    (t : ℝ≥0) :
    (∫⁻ z, ∑' u, ENNReal.ofReal (cellAt γ 1 (drivers R z) u t ^ (2 : ℝ)) ∂productLaw ν) ≤ 1 := by
  let P := productLaw ν
  let C (u : Ulam) := ∫⁻ z, ENNReal.ofReal (cellAt γ 1 (drivers R z) u t ^ (2 : ℝ)) ∂P
  let B (u : Ulam) := ∫⁻ z, bornSquare t (birthData R z u) ∂P
  let S (n : ℕ) := ∑' u : Generation n, C u.1
  let M (n : ℕ) := ∑' u : Generation n, B u.1
  have hcell (u : Ulam) : C u + (∑' j, B (j :: u)) ≤ B u := by
    have H := lintegral_cellAt_add_daughters_le R hν t u
    rw [lintegral_add_left (measurable_cellAtSquare R t u),
      lintegral_tsum (fun j => (measurable_bornSquare_birthData R t (j :: u)).aemeasurable)] at H
    exact H
  have hgen (n : ℕ) : S n + M (n + 1) ≤ M n := by
    have hnext : M (n + 1) = ∑' u : Generation n, ∑' j, B (j :: u.1) := by
      change (∑' u : Generation (n + 1), B u.1) = _
      rw [← (daughtersEquiv n).tsum_eq (fun u => B u.1), ENNReal.tsum_prod']
      rfl
    change (∑' u : Generation n, C u.1) + M (n + 1) ≤ _
    rw [hnext, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun u => hcell u.1
  have hroot : M 0 = 1 := by
    let e : Unit ≃ Generation 0 :=
      { toFun := fun _ => ⟨[], rfl⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun u => Subtype.ext (List.length_eq_zero_iff.mp u.2).symm }
    change (∑' u : Generation 0, B u.1) = _
    rw [← e.tsum_eq (fun u => B u.1), tsum_fintype, Fintype.sum_unique]
    have hB (z : PathFamily) : bornSquare t (birthData R z []) = 1 := by
      simp [bornSquare, birthData, birthTime, cell, lamperti_zero
        ((regular_drivers R z).cadlag []) ((regular_drivers R z).zero [])]
    change (∫⁻ z, bornSquare t (birthData R z []) ∂P) = 1
    simp [hB, P]
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, S k) + M n ≤ 1 := by
    induction n with
    | zero => simp [hroot]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (hgen n) _).trans ih
  have htotal : (∑' n, S n) ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n => le_self_add.trans (hsum n)
  rw [lintegral_tsum (fun u => (measurable_cellAtSquare R t u).aemeasurable)]
  change (∑' u, C u) ≤ 1
  rw [← generationEquiv.tsum_eq C, ENNReal.tsum_sigma']
  exact htotal

/-- At each fixed time the expected sum of squared cell sizes is at most the initial square. -/
theorem fixedTimeSquareBound_proved : FixedTimeSquareBound.{u} := by
  intro Ω _ μ _ ξ hξ t
  refine ⟨aemeasurable_tsum_cellAt_sq μ ξ hξ t, ?_⟩
  obtain ⟨ν, hν⟩ := Xi.exists_process
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨R⟩ := exists_regularPath hν hγ
  obtain ⟨Z, hZ, hv⟩ := exists_product_realization hξ hν
  have hae := ae_drivers_realization R hZ hv
  let G (z : PathFamily) := ∑' u, ENNReal.ofReal (cellAt (1 / 2) 1 (drivers R z) u t ^ (2 : ℝ))
  have hG : Measurable G := Measurable.tsum (measurable_cellAtSquare R t)
  calc
    _ = ∫⁻ ω, G (Z ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with ω hw
      exact congrArg (fun y => ∑' u, ENNReal.ofReal (cellAt (1 / 2) 1 y u t ^ (2 : ℝ))) hw.symm
    _ = ∫⁻ z, G z ∂productLaw (ν : Measure DLoc) := by
      rw [← hZ.map_eq, lintegral_map hG hZ.measurable]
    _ ≤ 1 := lintegral_product_cellAt_sq R hν t

/-- Fixed-time summability for all powers from two to three, including both endpoints. -/
theorem fixedTimeSummability_proved : FixedTimeSummability.{u} :=
  fixedTimeSummability_of_inputs fixedTimeSquareBound_proved

end PlanarMapsGrowthFragmentations.FixedTime
