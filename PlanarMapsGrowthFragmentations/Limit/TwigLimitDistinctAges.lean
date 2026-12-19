/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitFixedAge
public import PlanarMapsGrowthFragmentations.Limit.CellLawDependence
public import PlanarMapsGrowthFragmentations.Limit.CellLawMeasurable

/-!
# Distinct relative jump ages in independently driven cells
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LampertiPath CellLaw.Measurable

/-- Regular drivers give a regular cell path at each label. -/
theorem cell_has_regular_path {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) :
    CellPathRegularity (cell γ c y u) :=
  cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime hy.nonneg
    hy.infinite hy.ties u

private theorem cell_eq_scaled_initial {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) :
    cell γ c y u = scaled γ (y u) (cell γ c y u 0).toNNReal c := by
  cases u with
  | nil =>
    simp only [cell, mul_zero, lamperti_zero (hy.cadlag []) (hy.zero []), Real.toNNReal_one]
    funext t
    simp [scaled]
  | cons j u =>
    let x := jumpSize (cell γ c y u) j
    obtain ⟨_, hcad, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := cell_has_regular_path (c := c) hc hy u
    obtain ⟨t, ht⟩ := exists_isRankedJump hcad h0 hinf j
    have hx : 0 ≤ x := by
      change 0 ≤ jumpSize (cell γ c y u) j
      rw [jumpSize_of_isRankedJump hcad h0 ht]
      exact ht.1.le
    funext t
    change x * lamperti γ (y (j :: u)) (x.toNNReal ^ (-γ) * (c * t)) =
      scaled γ (y (j :: u))
        (x * lamperti γ (y (j :: u)) (x.toNNReal ^ (-γ) * (c * 0))).toNNReal c t
    rw [mul_zero, mul_zero, lamperti_zero (hy.cadlag _) (hy.zero _), mul_one]
    simp only [scaled, Real.coe_toNNReal _ hx, mul_assoc]

/-- Any choice of individually regular rows is a regular driving array. -/
theorem regularCellDrivers_rows {γ : ℝ} {X : Type*} {R : X → ℝ≥0 → ℝ}
    (h : ∀ a, RegularCellDrivers γ (fun _ => R a)) (x : Ulam → X) :
    RegularCellDrivers γ (fun u => R (x u)) :=
  ⟨fun u => (h (x u)).cadlag u, fun u => (h (x u)).zero u, fun u => (h (x u)).decay u,
    fun u => (h (x u)).lifetime u, fun u => (h (x u)).nonneg u,
    fun u => (h (x u)).infinite u, fun u => (h (x u)).ties u⟩

/-- If the second label is outside the first cell's ancestry, each jump age of the
first cell and the initial size of the second can be determined from the other rows. -/
theorem ae_no_common_positive_drop_of_rows {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Nonempty X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → Ulam → X} (hm : ∀ u, Measurable fun ω => Q ω u)
    (hi : iIndepFun (fun u ω => Q ω u) μ) {R : X → ℝ≥0 → ℝ}
    (hRm : ∀ t, Measurable fun a => R a t) {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c)
    (hR : ∀ a, RegularCellDrivers γ (fun _ => R a))
    (hXi : ∀ u, IsXi (fun ω => R (Q ω u)) μ)
    {u v : Ulam} (hsub : ¬ v <:+ u) :
    ∀ᵐ ω ∂μ, ∀ t, 0 < drop (cell γ c (fun w => R (Q ω w)) u) t →
      ¬ 0 < drop (cell γ c (fun w => R (Q ω w)) v) t := by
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
    (cell γ c (y x) v 0).toNNReal ^ (-γ) * c * (jumpTime (cell γ c (y x) u) j).toNNReal
  have hage (j : ℕ) : Measurable (age j) := by
    have hsize := (measurable_cell (fun x => (hy x).cadlag) hym hc hy v).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ≥0))))
    have htime := measurable_cell_jumpTime (fun x => (hy x).cadlag) hym hc hy u j
    exact (((measurable_real_toNNReal.comp hsize).pow_const _).mul measurable_const).mul
      (ENNReal.measurable_toNNReal.comp htime)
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
  filter_upwards [ae_all_iff.2 hj] with ω hw t ht ht'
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
  obtain ⟨_, huc, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := cell_has_regular_path hc hY u
  obtain ⟨j, ⟨hju, _⟩, -⟩ := (jumpTime_jumpSize_enumeration huc h0 hinf).2 t ht
  have ha : age j (P ω) = (cell γ c Y v 0).toNNReal ^ (-γ) * c * t := by
    change (cell γ c (y (P ω)) v 0).toNNReal ^ (-γ) * c *
      (jumpTime (cell γ c (y (P ω)) u) j).toNNReal = _
    rw [hu, hv, hju]
  have hx : 0 < (cell γ c Y v 0).toNNReal :=
    Real.toNNReal_pos.mpr (cell_has_regular_path hc hY v).1
  apply hw j
  rw [ha]
  rw [cell_eq_scaled_initial hc hY v, drop_scaled (hY.cadlag v) (hY.decay v) hx hc] at ht'
  exact pos_of_mul_pos_right ht' (NNReal.coe_nonneg _)

/-- Finite or countable families of independent regular rows have no simultaneous
relative jumps. For an ancestor–descendant pair, the deeper row is conditioned last. -/
theorem ae_no_common_drop_of_rows {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Nonempty X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → Ulam → X} (hm : ∀ u, Measurable fun ω => Q ω u)
    (hi : iIndepFun (fun u ω => Q ω u) μ) {R : X → ℝ≥0 → ℝ}
    (hRm : ∀ t, Measurable fun a => R a t) {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c)
    (hR : ∀ a, RegularCellDrivers γ (fun _ => R a))
    (hXi : ∀ u, IsXi (fun ω => R (Q ω u)) μ) :
    ∀ᵐ ω ∂μ, ∀ u v t, drop (cell γ c (fun w => R (Q ω w)) u) t ≠ 0 →
      drop (cell γ c (fun w => R (Q ω w)) v) t ≠ 0 → u = v := by
  have h (u v : Ulam) : ∀ᵐ ω ∂μ, ∀ _ : ¬ v <:+ u, ∀ t,
      0 < drop (cell γ c (fun w => R (Q ω w)) u) t →
        ¬ 0 < drop (cell γ c (fun w => R (Q ω w)) v) t := by
    by_cases hs : v <:+ u
    · exact ae_of_all _ fun _ h' => (h' hs).elim
    · exact (ae_no_common_positive_drop_of_rows hm hi hRm hγ hc hR hXi hs).mono fun _ h _ => h
  filter_upwards [ae_all_iff.2 fun u => ae_all_iff.2 (h u)] with ω hw u v t hu hv
  have hreg := regularCellDrivers_rows hR (Q ω)
  have hu' := lt_of_le_of_ne ((cell_has_regular_path hc hreg u).2.2.1 t) hu.symm
  have hv' := lt_of_le_of_ne ((cell_has_regular_path hc hreg v).2.2.1 t) hv.symm
  by_contra hne
  by_cases hs : v <:+ u
  · have hs' : ¬ u <:+ v := by
      intro h'
      have hlen := h'.length_le
      have hlen' := hs.length_le
      obtain ⟨p, hp⟩ := h'
      have he := congrArg List.length hp
      simp only [List.length_append] at he
      have hp0 : p.length = 0 := by omega
      have hp' : p = [] := List.length_eq_zero_iff.mp hp0
      apply hne
      simpa only [hp', List.nil_append] using hp
    exact hw v u hs' t hv' hu'
  · exact hw u v hs t hu' hv'

end Lemma17Node
end PlanarMapsGrowthFragmentations
