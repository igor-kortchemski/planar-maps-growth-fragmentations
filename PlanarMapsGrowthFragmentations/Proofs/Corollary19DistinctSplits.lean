/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDistinctAges
public import PlanarMapsGrowthFragmentations.Limit.CellScale
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDriverLaw

/-!
# Distinct absolute times of positive-age splits
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open LampertiPath CellLaw.Measurable Lemma17Node

private theorem cell_eq_scaled_initial {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) :
    cell γ c y u = scaled γ (y u) (cell γ c y u 0).toNNReal c := by
  cases u with
  | nil =>
    have hzero : cell γ c y [] 0 = 1 := by
      simp only [cell, mul_zero, lamperti_zero (hy.cadlag []) (hy.zero [])]
    rw [hzero, Real.toNNReal_one]
    exact funext CellScale.cell_nil_eq_scaled
  | cons j u =>
    obtain ⟨_, hcad, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := cell_has_regular_path hc hy u
    obtain ⟨t, ht⟩ := exists_isRankedJump hcad h0 hinf j
    apply CellScale.cell_cons_eq_scaled_at_zero (hy.cadlag _) (hy.zero _)
    rw [jumpSize_of_isRankedJump hcad h0 ht]
    exact ht.1

/-- If the second label is outside the first cell's ancestry, each absolute jump time of the
first cell and the birth information of the second can be determined from the other rows. -/
theorem ae_no_common_absolute_positive_drop_of_rows {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Nonempty X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → Ulam → X} (hm : ∀ u, Measurable fun ω => Q ω u)
    (hi : iIndepFun (fun u ω => Q ω u) μ) {R : X → ℝ≥0 → ℝ}
    (hRm : ∀ t, Measurable fun a => R a t) {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c)
    (hR : ∀ a, RegularCellDrivers γ (fun _ => R a))
    (hXi : ∀ u, IsXi (fun ω => R (Q ω u)) μ)
    {u v : Ulam} (hsub : ¬ v <:+ u) :
    ∀ᵐ ω ∂μ, ∀ s t, 0 < drop (cell γ c (fun w => R (Q ω w)) u) s →
      0 < drop (cell γ c (fun w => R (Q ω w)) v) t →
      (birthTime γ c (fun w => R (Q ω w)) u).toNNReal + s ≠
        (birthTime γ c (fun w => R (Q ω w)) v).toNNReal + t := by
  classical
  let S : Set Ulam := {w | w ≠ v}
  let T : Set Ulam := {v}
  let P (ω : Ω) (w : S) := Q ω w
  let B (ω : Ω) := Q ω v
  have hP : Measurable P := Measurable.of_eval fun w => hm w
  have hB : Measurable B := hm v
  have hdis : Disjoint S T := Set.disjoint_left.mpr fun _ h h' => h h'
  have hind : IndepFun P B μ :=
    (hi.indepFun_set S T hdis hm).comp measurable_id (measurable_pi_apply (⟨v, rfl⟩ : T))
  let extRow (x : S → X) (w : Ulam) : X :=
    if h : w ∈ S then x ⟨w, h⟩ else Classical.choice inferInstance
  let y (x : S → X) (w : Ulam) := R (extRow x w)
  have hy (x : S → X) : RegularCellDrivers γ (y x) :=
    regularCellDrivers_rows hR (extRow x)
  have hym (w : Ulam) (t : ℝ≥0) : Measurable (fun x => y x w t) := by
    by_cases hw : w ∈ S
    · simpa only [y, extRow, hw, ↓reduceDIte, Function.comp_def] using
        (hRm t).comp (measurable_pi_apply (⟨w, hw⟩ : S))
    · simpa only [y, extRow, hw, ↓reduceDIte] using
        (measurable_const (a := R (Classical.choice (inferInstance : Nonempty X)) t) :
          Measurable fun _ : S → X => _)
  let age (j : ℕ) (x : S → X) : ℝ≥0 :=
    (cell γ c (y x) v 0).toNNReal ^ (-γ) * c *
      ((birthTime γ c (y x) u).toNNReal + (jumpTime (cell γ c (y x) u) j).toNNReal -
        (birthTime γ c (y x) v).toNNReal)
  have hage (j : ℕ) : Measurable (age j) := by
    have hsize := (measurable_cell (fun x => (hy x).cadlag) hym hc hy v).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ≥0))))
    have htime := measurable_cell_jumpTime (fun x => (hy x).cadlag) hym hc hy u j
    have hb (w : Ulam) : Measurable (fun x => (birthTime γ c (y x) w).toNNReal) :=
      ENNReal.measurable_toNNReal.comp (measurable_birthTime (fun x => (hy x).cadlag)
        hym hc hy w)
    exact (((measurable_real_toNNReal.comp hsize).pow_const _).mul measurable_const).mul
      (((hb u).add (ENNReal.measurable_toNNReal.comp htime)).sub (hb v))
  have hRcad (x : X) : IsCadlag (lamperti γ (R x)) :=
    isCadlag_lamperti ((hR x).cadlag []) ((hR x).decay [])
  have hRlm : Measurable (fun z : X × ℝ≥0 => lamperti γ (R z.1) z.2) :=
    CellMeasurable.measurable_lamperti (fun x => (hR x).cadlag []) hRm γ
  have hdrop : Measurable (fun z : X × ℝ≥0 => drop (lamperti γ (R z.1)) z.2) :=
    (BGW.StableTrees.measurable_leftLim_of_cadlag hRlm hRcad).sub hRlm
  have hj (j : ℕ) : ∀ᵐ ω ∂μ, ¬ 0 < drop (lamperti γ (R (B ω))) (age j (P ω)) := by
    let G : Set ((S → X) × X) :=
      {z | ¬ 0 < drop (lamperti γ (R z.2)) (age j z.1)}
    have hG : MeasurableSet G := (measurableSet_lt measurable_const
      (hdrop.comp (measurable_snd.prodMk ((hage j).comp measurable_fst)))).compl
    have hb : ∀ᵐ z ∂(μ.map P).prod (μ.map B), z ∈ G := by
      apply (Measure.ae_prod_iff_ae_ae hG).mpr
      apply ae_of_all
      intro x
      have hh : MeasurableSet {a | (x, a) ∈ G} := (measurable_const.prodMk measurable_id) hG
      exact (ae_map_iff hB.aemeasurable hh).mpr (ae_lamperti_not_pos_drop (hXi v) hγ (age j x))
    rw [← hind.map_prod_eq_prod_map_map hP.aemeasurable hB.aemeasurable] at hb
    exact (ae_map_iff (hP.prodMk hB).aemeasurable hG).mp hb
  filter_upwards [ae_all_iff.2 hj] with ω hw s t hs ht heq
  let Y (w : Ulam) := R (Q ω w)
  have hY := regularCellDrivers_rows hR (Q ω)
  have he (w : Ulam) (hw : w ≠ v) : y (P ω) w = Y w := by
    have hw' : w ∈ S := hw
    simp only [y, extRow, hw', ↓reduceDIte, P, Y]
  have hu : cell γ c (y (P ω)) u = cell γ c Y u :=
    CellLaw.Dependence.cell_eq_of_suffix u fun w hw =>
      he w (fun e => hsub (e ▸ hw))
  have hv : cell γ c (y (P ω)) v 0 = cell γ c Y v 0 :=
    CellLaw.Dependence.cell_zero_eq_of_strict_suffix (hy (P ω)).cadlag (hy (P ω)).zero
      hY.cadlag hY.zero v (fun w _ hw => he w hw)
  have hbu := CellLaw.Dependence.birthTime_eq_of_strict_suffix (γ := γ) (c := c) u
    (fun w hw _ => he w (fun e => hsub (e ▸ hw)))
  have hbv := CellLaw.Dependence.birthTime_eq_of_strict_suffix (γ := γ) (c := c) v
    (fun w _ hw => he w hw)
  obtain ⟨_, huc, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := cell_has_regular_path hc hY u
  obtain ⟨j, ⟨hju, _⟩, -⟩ := (jumpTime_jumpSize_enumeration huc h0 hinf).2 s hs
  have ha : age j (P ω) = (cell γ c Y v 0).toNNReal ^ (-γ) * c * t := by
    change (cell γ c (y (P ω)) v 0).toNNReal ^ (-γ) * c *
      ((birthTime γ c (y (P ω)) u).toNNReal +
        (jumpTime (cell γ c (y (P ω)) u) j).toNNReal -
        (birthTime γ c (y (P ω)) v).toNNReal) = _
    rw [hu, hv, hju, hbu, hbv, heq, add_tsub_cancel_left]
  have hx : 0 < (cell γ c Y v 0).toNNReal :=
    Real.toNNReal_pos.mpr (cell_has_regular_path hc hY v).1
  apply hw j
  rw [ha]
  rw [cell_eq_scaled_initial hc hY v, drop_scaled (hY.cadlag v) (hY.decay v) hx hc] at ht
  exact pos_of_mul_pos_right ht (NNReal.coe_nonneg _)

/-- Two distinct cells have almost surely no simultaneous positive-age splits on the absolute
clock. Birth jumps of the newborn paths are handled by the activation rule. -/
theorem ae_no_common_absolute_positive_drop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ u v : Ulam, u ≠ v → ∀ s t,
      0 < drop (cell γ c (ξ ω) u) s → 0 < drop (cell γ c (ξ ω) v) t →
      (birthTime γ c (ξ ω) u).toNNReal + s ≠ (birthTime γ c (ξ ω) v).toNNReal + t := by
  classical
  choose η hη hreg he using fun u : Ulam => exists_regular_single_driver (hξ.isXi u) hγ
  let X := {r : ℝ≥0 → ℝ // RegularCellDrivers γ (fun _ => r)}
  let Q (ω : Ω) (u : Ulam) : X := ⟨η u ω, hreg u ω⟩
  let R (r : X) : ℝ≥0 → ℝ := r.val
  have hex : Nonempty X := by
    obtain ⟨ω⟩ := (show Nonempty Ω from MeasureTheory.nonempty_of_isProbabilityMeasure μ)
    exact ⟨Q ω []⟩
  have hQ (u : Ulam) : Measurable fun ω => Q ω u :=
    (measurable_pi_iff.mpr (hη u).measurable).subtype_mk
  have hi : iIndepFun (fun u ω => Q ω u) μ := by
    have hh := hξ.indep.congr fun u => (he u).symm
    unfold iIndepFun Kernel.iIndepFun at hh ⊢
    change Kernel.iIndep (m := fun u => MeasurableSpace.comap (fun ω => Q ω u)
      (MeasurableSpace.comap R inferInstance)) _ _
    simp_rw [MeasurableSpace.comap_comp]
    exact hh
  have hr (t : ℝ≥0) : Measurable (fun r : X => R r t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hone (u v : Ulam) :
      ∀ᵐ ω ∂μ, ∀ _ : ¬ v <:+ u, ∀ s t,
        0 < drop (cell γ c (ξ ω) u) s → 0 < drop (cell γ c (ξ ω) v) t →
        (birthTime γ c (ξ ω) u).toNNReal + s ≠ (birthTime γ c (ξ ω) v).toNNReal + t := by
    by_cases hsub : v <:+ u
    · exact ae_of_all _ fun _ h => (h hsub).elim
    · filter_upwards [ae_no_common_absolute_positive_drop_of_rows hQ hi hr hγ hc
        (fun r => r.property) hη hsub, ae_all_iff.mpr he] with ω hh hω _
      have hR : (fun u => R (Q ω u)) = ξ ω := funext fun u => hω u
      rwa [hR] at hh
  filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr (hone u)] with ω hw u v huv s t hs ht
  by_cases hvu : v <:+ u
  · have hnot : ¬ u <:+ v := by
      intro h
      obtain ⟨p, hp⟩ := h
      have hlen := hvu.length_le
      have hp0 : p.length = 0 := by
        have hpp := congrArg List.length hp
        simp only [List.length_append] at hpp
        omega
      exact huv (by simpa only [List.length_eq_zero_iff.mp hp0, List.nil_append] using hp)
    exact (hw v u hnot t s ht hs).symm
  · exact hw u v hvu s t hs ht

end PlanarMapsGrowthFragmentations.Corollary19Node
