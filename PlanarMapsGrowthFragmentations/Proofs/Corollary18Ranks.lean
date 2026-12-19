/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Lamperti
public import PlanarMapsGrowthFragmentations.Limit.CellScale
public import PlanarMapsGrowthFragmentations.Limit.CellLawMeasurable

/-!
# Ranked jumps across the peeling and height clocks
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open LampertiPath K4InverseSampling

/-- The age of a scaled cell at driving time `v`. -/
noncomputable def ageAtDriverTime (γ : ℝ) (x c : ℝ≥0) (y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ≥0 :=
  (clock γ y v).toNNReal / (x ^ (-γ) * c)

private theorem timeRate_pos {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (γ : ℝ) :
    0 < x ^ (-γ) * c :=
  mul_pos (NNReal.rpow_pos hx) hc

private theorem strictMono_ageAtDriverTime {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (γ : ℝ) :
    StrictMono (ageAtDriverTime γ x c y) := by
  intro s t hst
  apply div_lt_div_of_pos_right _ (timeRate_pos hx hc γ)
  exact (ENNReal.toNNReal_lt_toNNReal (clock_ne_top hy _) (clock_ne_top hy _)).mpr
    (strictMono_clock hy hst)

private noncomputable def expDrop (y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ :=
  Real.exp (Function.leftLim y v) - Real.exp (y v)

private theorem drop_scaled_at_age {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hd : Tendsto y atTop atBot) (γ : ℝ) (v : ℝ≥0) :
    drop (scaled γ y x c) (ageAtDriverTime γ x c y v) = x * expDrop y v := by
  rw [drop_scaled hy hd hx hc, ageAtDriverTime,
    mul_div_cancel₀ _ (timeRate_pos hx hc γ).ne', drop_lamperti_clock hy]
  rfl

private theorem exists_ageAtDriverTime {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hd : Tendsto y atTop atBot)
    {γ : ℝ} (hfin : lifetime γ y ≠ ⊤) {t : ℝ≥0}
    (ht : 0 < drop (scaled γ y x c) t) :
    ∃ v, ageAtDriverTime γ x c y v = t := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  rw [drop_scaled hy hd hx hc] at ht
  have ht' := pos_of_mul_pos_right ht hxR.le
  obtain ⟨v, htime, _⟩ :=
    (drop_lamperti_pos_iff_exists hy hd hfin (x ^ (-γ) * c * t)).mp ht'
  refine ⟨v, ?_⟩
  rw [ageAtDriverTime, ← htime, mul_comm, mul_div_cancel_right₀ _ (timeRate_pos hx hc γ).ne']

private theorem encard_jumpPredecessors_eq {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hd : Tendsto y atTop atBot)
    {γ : ℝ} (hfin : lifetime γ y ≠ ⊤) {v : ℝ≥0} (hv : 0 < expDrop y v) :
    let f := scaled γ y x c
    let a := ageAtDriverTime γ x c y
    {t | drop f (a v) < drop f t ∨ (drop f t = drop f (a v) ∧ t < a v)}.encard =
      {w | expDrop y v < expDrop y w ∨ (expDrop y w = expDrop y v ∧ w < v)}.encard := by
  let f := scaled γ y x c
  let a := ageAtDriverTime γ x c y
  let S := {w | expDrop y v < expDrop y w ∨ (expDrop y w = expDrop y v ∧ w < v)}
  let Q := {t | drop f (a v) < drop f t ∨ (drop f t = drop f (a v) ∧ t < a v)}
  change Q.encard = S.encard
  have hm := strictMono_ageAtDriverTime hx hc hy γ
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have he (w : ℝ≥0) : a w ∈ Q ↔ w ∈ S := by
    change (drop f (a v) < drop f (a w) ∨ (drop f (a w) = drop f (a v) ∧ a w < a v)) ↔ _
    rw [show drop f (a v) = (x : ℝ) * expDrop y v from drop_scaled_at_age hx hc hy hd γ v,
      show drop f (a w) = (x : ℝ) * expDrop y w from drop_scaled_at_age hx hc hy hd γ w,
      mul_lt_mul_iff_right₀ hxR, mul_right_inj' hxR.ne', hm.lt_iff_lt]
    rfl
  have himage : a '' S = Q := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (he w).mpr hw
    · intro ht
      have hpos : 0 < drop f (a v) := by
        change 0 < drop (scaled γ y x c) (ageAtDriverTime γ x c y v)
        rw [drop_scaled_at_age hx hc hy hd]
        exact mul_pos hxR hv
      have ht' : 0 < drop f t := by
        rcases ht with ht | ⟨ht, _⟩
        · exact hpos.trans ht
        · exact ht.symm ▸ hpos
      obtain ⟨w, rfl⟩ := exists_ageAtDriverTime hx hc hy hd hfin ht'
      exact ⟨w, (he w).mp ht, rfl⟩
  rw [← himage, hm.injective.encard_image]

/-- Ranking a positive jump by size and then by age gives the same rank for both Lamperti
clocks built from a common driver and initial size. -/
theorem isRankedJump_scaled_iff {x c d : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (hd : 0 < d)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {γ γ' : ℝ} (hfin : lifetime γ y ≠ ⊤) (hfin' : lifetime γ' y ≠ ⊤)
    (j : ℕ) (v : ℝ≥0) :
    IsRankedJump (scaled γ y x c) j (ageAtDriverTime γ x c y v) ↔
      IsRankedJump (scaled γ' y x d) j (ageAtDriverTime γ' x d y v) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  constructor
  · intro h
    have hv : 0 < expDrop y v := by
      have hp := h.1
      rw [drop_scaled_at_age hx hc hy hdecay] at hp
      exact pos_of_mul_pos_right hp hxR.le
    refine ⟨?_, ?_⟩
    · rw [drop_scaled_at_age hx hd hy hdecay]
      exact mul_pos hxR hv
    · have h₁ := encard_jumpPredecessors_eq hx hc hy hdecay hfin hv
      have h₂ := encard_jumpPredecessors_eq hx hd hy hdecay hfin' hv
      exact h₂.trans (h₁.symm.trans h.2)
  · intro h
    have hv : 0 < expDrop y v := by
      have hp := h.1
      rw [drop_scaled_at_age hx hd hy hdecay] at hp
      exact pos_of_mul_pos_right hp hxR.le
    refine ⟨?_, ?_⟩
    · rw [drop_scaled_at_age hx hc hy hdecay]
      exact mul_pos hxR hv
    · have h₁ := encard_jumpPredecessors_eq hx hc hy hdecay hfin hv
      have h₂ := encard_jumpPredecessors_eq hx hd hy hdecay hfin' hv
      exact h₁.trans (h₂.symm.trans h.2)

private theorem rankedJump_pair {x c d : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (hd : 0 < d)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {γ γ' : ℝ} (hfin : lifetime γ y ≠ ⊤) (hfin' : lifetime γ' y ≠ ⊤)
    (hF : CellPathRegularity (scaled γ y x c)) (j : ℕ) :
    ∃ v, IsRankedJump (scaled γ y x c) j (ageAtDriverTime γ x c y v) ∧
      IsRankedJump (scaled γ' y x d) j (ageAtDriverTime γ' x d y v) := by
  obtain ⟨T, _, _, hzero, _⟩ := hF.2.2.2.1
  obtain ⟨t, ht⟩ := exists_isRankedJump hF.2.1 hzero hF.2.2.2.2.2 j
  obtain ⟨v, rfl⟩ := exists_ageAtDriverTime hx hc hy hdecay hfin ht.1
  exact ⟨v, ht, (isRankedJump_scaled_iff hx hc hd hy hdecay hfin hfin' j v).mp ht⟩

/-- All corresponding ranked jumps have the same size for the two scaled Lamperti paths. -/
theorem jumpSize_scaled_eq {x c d : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (hd : 0 < d)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {γ γ' : ℝ} (hfin : lifetime γ y ≠ ⊤) (hfin' : lifetime γ' y ≠ ⊤)
    (hF : CellPathRegularity (scaled γ y x c)) (hG : CellPathRegularity (scaled γ' y x d))
    (j : ℕ) : jumpSize (scaled γ y x c) j = jumpSize (scaled γ' y x d) j := by
  obtain ⟨v, hv, hv'⟩ := rankedJump_pair hx hc hd hy hdecay hfin hfin' hF j
  obtain ⟨T, _, _, hzero, _⟩ := hF.2.2.2.1
  obtain ⟨T', _, _, hzero', _⟩ := hG.2.2.2.1
  rw [jumpSize_of_isRankedJump hF.2.1 hzero hv, jumpSize_of_isRankedJump hG.2.1 hzero' hv',
    drop_scaled_at_age hx hc hy hdecay, drop_scaled_at_age hx hd hy hdecay]

open CellLaw.Measurable

/-- Changing the Lamperti index and speed preserves the starting size of every cell,
since both recursions use the same ranked daughter sizes. -/
theorem exists_common_cell_size {γ γ' : ℝ} {c d : ℝ≥0} (hc : 0 < c) (hd : 0 < d)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y)
    (hy' : RegularCellDrivers γ' y) (u : Ulam) :
    ∃ x : ℝ≥0, 0 < x ∧ cell γ c y u = scaled γ (y u) x c ∧
      cell γ' d y u = scaled γ' (y u) x d := by
  induction u with
  | nil =>
    exact ⟨1, one_pos, funext CellScale.cell_nil_eq_scaled, funext CellScale.cell_nil_eq_scaled⟩
  | cons j u ih =>
    obtain ⟨x, hx, hX, hX'⟩ := ih
    have hF := cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
      hy.nonneg hy.infinite hy.ties u
    have hG := cell_regularity_of_regular_drivers hd hy'.cadlag hy'.zero hy'.decay hy'.lifetime
      hy'.nonneg hy'.infinite hy'.ties u
    have hJ : jumpSize (cell γ c y u) j = jumpSize (cell γ' d y u) j := by
      rw [hX] at hF ⊢
      rw [hX'] at hG ⊢
      exact jumpSize_scaled_eq hx hc hd (hy.cadlag u) (hy.decay u)
        (hy.lifetime u) (hy'.lifetime u) hF hG j
    have hpos : 0 < jumpSize (cell γ c y u) j := by
      rw [hX] at hF ⊢
      obtain ⟨T, _, _, hzero, _⟩ := hF.2.2.2.1
      obtain ⟨t, ht⟩ := exists_isRankedJump hF.2.1 hzero hF.2.2.2.2.2 j
      rw [jumpSize_of_isRankedJump hF.2.1 hzero ht]
      exact ht.1
    refine ⟨_, Real.toNNReal_pos.mpr hpos, funext (CellScale.cell_cons_eq_scaled hpos), ?_⟩
    rw [hJ]
    exact funext (CellScale.cell_cons_eq_scaled (hJ ▸ hpos))

open Proposition12Node

/-- At a given driving time, the relative clock reads the age of the same twig
in the height-indexed system. -/
theorem twigLimitHeight_ageAtDriverTime {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (v : ℝ≥0) :
    twigLimitHeight x y (ageAtDriverTime (3 / 2) x (2 * tTri) y v) =
      ageAtDriverTime (1 / 2) x (2 * tTri / aTri) y v := by
  let c : ℝ≥0 := 2 * tTri
  let d : ℝ≥0 := x ^ (3 / 2 : ℝ)
  let e : ℝ≥0 := x ^ (1 / 2 : ℝ)
  have hc : 0 < c := peelingSpeed_pos
  have hd : 0 < d := NNReal.rpow_pos hx
  have he : 0 < e := NNReal.rpow_pos hx
  have ha : 0 < aTri := by unfold aTri; positivity
  have htime : c * (ageAtDriverTime (3 / 2) x c y v / d) =
      (clock (3 / 2) y v).toNNReal := by
    rw [ageAtDriverTime, NNReal.rpow_neg]
    change c * ((clock (3 / 2) y v).toNNReal / (d⁻¹ * c) / d) = _
    field_simp
  change e * lampertiHeight y (ageAtDriverTime (3 / 2) x c y v / d) =
    ageAtDriverTime (1 / 2) x (c / aTri) y v
  unfold lampertiHeight
  rw [htime, inverseClock_clock hy, ageAtDriverTime, NNReal.rpow_neg]
  change e * (aTri / c * (clock (1 / 2) y v).toNNReal) =
    (clock (1 / 2) y v).toNNReal / (e⁻¹ * (c / aTri))
  field_simp

/-- The height-indexed path and all its daughters' relative birth ages are obtained
from the peeling-indexed path by the same live clock. -/
theorem cell_heightClock_matches {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers (3 / 2) y) (hy' : RegularCellDrivers (1 / 2) y) (u : Ulam) :
    ∃ x : ℝ≥0, 0 < x ∧ cell (3 / 2) (2 * tTri) y u = scaled (3 / 2) (y u) x (2 * tTri) ∧
      inverseClockPath (twigLifetime x (y u)) (twigLimitHeight x (y u))
        (cell (3 / 2) (2 * tTri) y u) = cell (1 / 2) (2 * tTri / aTri) y u ∧
      ∀ j, birthAge (1 / 2) (2 * tTri / aTri) y (j :: u) =
        (twigLimitHeight x (y u) (birthAge (3 / 2) (2 * tTri) y (j :: u)).toNNReal : ℝ≥0∞) := by
  have ha : 0 < aTri := by unfold aTri; positivity
  have hspeed := div_pos peelingSpeed_pos ha
  obtain ⟨x, hx, hX, hX'⟩ := exists_common_cell_size peelingSpeed_pos hspeed hy hy' u
  refine ⟨x, hx, hX, ?_, ?_⟩
  · rw [hX, hX', inverseClockPath_twigLimitHeight hx (hy.cadlag u)]
  · intro j
    have hF := cell_regularity_of_regular_drivers peelingSpeed_pos hy.cadlag hy.zero hy.decay
      hy.lifetime hy.nonneg hy.infinite hy.ties u
    have hG := cell_regularity_of_regular_drivers hspeed hy'.cadlag hy'.zero hy'.decay
      hy'.lifetime hy'.nonneg hy'.infinite hy'.ties u
    rw [hX] at hF
    rw [hX'] at hG
    obtain ⟨v, hv, hv'⟩ := rankedJump_pair hx peelingSpeed_pos hspeed (hy.cadlag u)
      (hy.decay u) (hy.lifetime u) (hy'.lifetime u) hF j
    obtain ⟨T, _, _, hzero, _⟩ := hF.2.2.2.1
    obtain ⟨T', _, _, hzero', _⟩ := hG.2.2.2.1
    simp only [birthAge, hX, hX', jumpTime_of_isRankedJump hF.2.1 hzero hv,
      jumpTime_of_isRankedJump hG.2.1 hzero' hv', ENNReal.toNNReal_coe,
      twigLimitHeight_ageAtDriverTime hx (hy.cadlag u)]

end PlanarMapsGrowthFragmentations.Corollary18Node
