/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalSpace
public import Mathlib.Probability.Independence.Integration

/-!
# Cell observables on canonical path space

The birth size is a measurable function of the strict ancestors. The subsequent path observables
factor into a power of the birth size and the corresponding observable of the single driver.
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellCanonical

open CellLaw.Measurable CellLaw.Dependence LampertiPath CellScale

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

theorem cell_regular (hc : 0 < c) (z : PathFamily) (u : Ulam) :
    CellPathRegularity (cell γ c (drivers R z) u) := by
  let h := regular_drivers R z
  exact cell_regularity_of_regular_drivers hc h.cadlag h.zero h.decay h.lifetime
    h.nonneg h.infinite h.ties u

theorem measurable_cell_apply (hc : 0 < c) (u : Ulam) (t : ℝ≥0) :
    Measurable fun z => cell γ c (drivers R z) u t :=
  (measurable_cell (fun z => (regular_drivers R z).cadlag)
    (measurable_drivers R) hc (regular_drivers R) u).comp
      (measurable_id.prodMk measurable_const)

/-- The birth size depends measurably on the strict ancestors and is independent of its driver. -/
theorem indepFun_birth_eval [IsProbabilityMeasure ν] (hc : 0 < c) (u : Ulam) :
    IndepFun (fun z => cell γ c (drivers R z) u 0) (fun z => z u) (productLaw ν) := by
  classical
  let S : Set Ulam := {v | v <:+ u ∧ v ≠ u}
  let T : Set Ulam := {u}
  let z₀ : DLoc := ⟨0, IsCadlag.const⟩
  let fill (x : S → DLoc) (v : Ulam) : DLoc :=
    if h : v ∈ S then x ⟨v, h⟩ else z₀
  have hm : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro v
    by_cases h : v ∈ S
    · simpa only [fill, h, ↓reduceDIte] using measurable_pi_apply (⟨v, h⟩ : S)
    · simpa only [fill, h, ↓reduceDIte] using
        (measurable_const (a := z₀) : Measurable fun _ : S → DLoc => z₀)
  have hi : iIndepFun (fun v (z : PathFamily) => z v) (productLaw ν) :=
    iIndepFun_infinitePi (X := fun (_ : Ulam) (z : DLoc) => z) fun _ => measurable_id
  have hd : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    exact fun h => h.2 rfl
  have hsplit := (hi.indepFun_set S T hd measurable_pi_apply).comp
    ((measurable_cell_apply R hc u 0).comp hm) (measurable_pi_apply (⟨u, rfl⟩ : T))
  refine hsplit.congr (ae_of_all _ fun z => ?_) (ae_of_all _ fun _ => rfl)
  let p := fill (fun (v : S) => z v)
  have hp := regular_drivers R p
  have hz := regular_drivers R z
  exact cell_zero_eq_of_strict_suffix hp.cadlag hp.zero hz.cadlag hz.zero u
    (fun v hv hne => by simp [drivers, p, fill, show v ∈ S from ⟨hv, hne⟩])

/-- The nonnegative extended birth-size power of a regular cell is measurable. -/
theorem measurable_birthPower (hc : 0 < c) (u : Ulam) (q : ℝ) :
    Measurable fun z => ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) := by
  simp_rw [Real.rpow_def_of_pos (cell_regular R hc _ u).1]
  exact ((measurable_cell_apply R hc u 0).log.mul_const q).exp.ennreal_ofReal

/-- Fubini for the birth-size factor and a measurable observable of the cell's own coordinate. -/
theorem lintegral_birthPower_mul [IsProbabilityMeasure ν] (hc : 0 < c) (u : Ulam) (q : ℝ)
    {G : DLoc → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) * G (z u) ∂productLaw ν) =
      (∫⁻ z, ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) ∂productLaw ν) *
        ∫⁻ z, G z ∂ν := by
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (Real.log x * q)) :=
    (Real.measurable_log.mul_const q).exp.ennreal_ofReal
  simp_rw [Real.rpow_def_of_pos (cell_regular R hc _ u).1]
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hF.comp (measurable_cell_apply R hc u 0)).aemeasurable
    (hG.comp (measurable_pi_apply u)).aemeasurable ((indepFun_birth_eval R hc u).comp hF hG)
  simp only [Function.comp_apply] at h
  rw [h]
  rw [← lintegral_map hG (measurable_pi_apply u)]
  rw [productLaw, Measure.infinitePi_map_eval]

/-- A cell of initial size one driven by a single coordinate. -/
noncomputable def unitCell (c : ℝ≥0) (z : DLoc) : ℝ≥0 → ℝ :=
  cell γ c (fun _ => (R.path z).1) []

theorem unitCell_regular (hc : 0 < c) (z : DLoc) : CellPathRegularity (unitCell R c z) :=
  cell_regular R hc (fun _ => z) []

/-- A cell is the Lamperti path of its own driver with its birth-size scaling. -/
theorem cell_eq_scaled (hc : 0 < c) (z : PathFamily) (u : Ulam) :
    cell γ c (drivers R z) u =
      scaled γ (drivers R z u) (cell γ c (drivers R z) u 0).toNNReal c := by
  let h := regular_drivers R z
  cases u with
  | nil =>
      have hz : cell γ c (drivers R z) [] 0 = 1 := by
        simp [cell, lamperti_zero (h.cadlag []) (h.zero [])]
      rw [hz, Real.toNNReal_one]
      exact funext cell_nil_eq_scaled
  | cons j u =>
      apply cell_cons_eq_scaled_at_zero (h.cadlag _) (h.zero _)
      have hz : cell γ c (drivers R z) (j :: u) 0 = jumpSize (cell γ c (drivers R z) u) j := by
        simp [cell, lamperti_zero (h.cadlag _) (h.zero _)]
      rw [← hz]
      exact (cell_regular R hc z (j :: u)).1

theorem birth_cons (z : PathFamily) (u : Ulam) (j : ℕ) :
    cell γ c (drivers R z) (j :: u) 0 = jumpSize (cell γ c (drivers R z) u) j := by
  let h := regular_drivers R z
  simp [cell, lamperti_zero (h.cadlag _) (h.zero _)]

/-- Scaling preserves the ordering of jump sizes and multiplies each ranked size by the birth
size. -/
theorem jumpSize_cell (hc : 0 < c) (z : PathFamily) (u : Ulam) (j : ℕ) :
    jumpSize (cell γ c (drivers R z) u) j =
      cell γ c (drivers R z) u 0 * jumpSize (unitCell R c (z u)) j := by
  let f := cell γ c (drivers R z) u
  let g := unitCell R c (z u)
  let x := (f 0).toNNReal
  have hf := cell_regular R hc z u
  have hg := unitCell_regular R hc (z u)
  have hx : 0 < x := Real.toNNReal_pos.mpr hf.1
  let d := x ^ (-γ)
  have hd : 0 < d := NNReal.rpow_pos hx
  let e := OrderIso.mulLeft₀ d hd
  have he (t : ℝ≥0) : e t = d * t := rfl
  let h := regular_drivers R z
  have hdrop (t : ℝ≥0) : drop f t = f 0 * drop g (e t) := by
    have hg' : g = scaled γ (drivers R z u) 1 c := funext cell_nil_eq_scaled
    have hf' : f = scaled γ (drivers R z u) x c := cell_eq_scaled R hc z u
    calc
      drop f t = (x : ℝ) * drop (lamperti γ (drivers R z u)) (d * c * t) := by
        rw [hf', drop_scaled (h.cadlag u) (h.decay u) hx hc]
      _ = f 0 * drop g (e t) := by
        rw [hg', drop_scaled (h.cadlag u) (h.decay u) zero_lt_one hc,
          he, Real.coe_toNNReal _ hf.1.le]
        simp only [NNReal.one_rpow, one_mul, NNReal.coe_one]
        rw [show d * c * t = c * (d * t) by ac_rfl]
  obtain ⟨_, -, -, hfabs, -⟩ := hf.2.2.2.1
  obtain ⟨_, -, -, hgabs, -⟩ := hg.2.2.2.1
  obtain ⟨t, ht⟩ := exists_isRankedJump hf.2.1 hfabs hf.2.2.2.2.2 j
  have ht' : IsRankedJump g j (e t) := by
    refine ⟨(mul_pos_iff_of_pos_left hf.1).mp (by rw [← hdrop]; exact ht.1), ?_⟩
    let A : Set ℝ≥0 := {s | drop g (e t) < drop g s ∨
      (drop g s = drop g (e t) ∧ s < e t)}
    have hpre : e ⁻¹' A = {s | drop f t < drop f s ∨
        (drop f s = drop f t ∧ s < t)} := by
      ext s
      change (_ ∨ _) ↔ (_ ∨ _)
      rw [hdrop t, hdrop s, mul_lt_mul_iff_right₀ hf.1]
      have hmul : f 0 * drop g (e s) = f 0 * drop g (e t) ↔
          drop g (e s) = drop g (e t) :=
        ⟨mul_left_cancel₀ hf.1.ne', congrArg (fun a => f 0 * a)⟩
      rw [hmul, e.lt_iff_lt]
    change A.encard = j
    rw [← e.toEquiv.image_preimage A, e.toEquiv.injective.encard_image]
    rw [show e.toEquiv ⁻¹' A = e ⁻¹' A from rfl, hpre]
    exact ht.2
  rw [jumpSize_of_isRankedJump hf.2.1 hfabs ht, jumpSize_of_isRankedJump hg.2.1 hgabs ht']
  exact hdrop t

/-- Supremum powers of the unit Lamperti path depend measurably on its driver. -/
theorem measurable_unitSupPower {q : ℝ} (hq : 0 < q) :
    Measurable fun z => ⨆ t, ENNReal.ofReal (lamperti γ (R.path z).1 t ^ q) := by
  have hm := (CellLaw.Independence.measurable_iSup_lamperti_dloc γ q hq).comp R.measurable_path
  convert hm using 1
  funext z
  exact (CellLaw.Independence.iSup_lamperti_rat_eq (R.path z).2 ((R.regular z).decay []) hq).symm

/-- The running supremum power splits into its birth-size factor and the unit supremum power. -/
theorem cell_supPower (hc : 0 < c) (z : PathFamily) (u : Ulam) (q : ℝ) :
    (⨆ t, ENNReal.ofReal (cell γ c (drivers R z) u t ^ q)) =
      ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q) *
        ⨆ t, ENNReal.ofReal (lamperti γ (drivers R z u) t ^ q) := by
  let x := (cell γ c (drivers R z) u 0).toNNReal
  have hpos := (cell_regular R hc z u).1
  have hx : 0 < x := Real.toNNReal_pos.mpr hpos
  let d := x ^ (-γ) * c
  have hd : 0 < d := mul_pos (NNReal.rpow_pos hx) hc
  let G (t : ℝ≥0) := ENNReal.ofReal (lamperti γ (drivers R z u) t ^ q)
  let B := ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ q)
  have he (t : ℝ≥0) : ENNReal.ofReal (cell γ c (drivers R z) u t ^ q) = B * G (d * t) := by
    rw [congrFun (cell_eq_scaled R hc z u) t]
    change ENNReal.ofReal (((x : ℝ) * lamperti γ (drivers R z u) (d * t)) ^ q) = _
    have hl : 0 ≤ lamperti γ (drivers R z u) (d * t) := by
      unfold lamperti
      split <;> positivity
    rw [Real.mul_rpow (by positivity) hl, ENNReal.ofReal_mul (Real.rpow_nonneg x.coe_nonneg _),
      show (x : ℝ) = cell γ c (drivers R z) u 0 from Real.coe_toNNReal _ hpos.le]
  change _ = B * ⨆ t, G t
  calc
    _ = ⨆ t, B * G (d * t) := iSup_congr he
    _ = B * ⨆ t, G (d * t) := (ENNReal.mul_iSup _ _).symm
    _ = _ := congrArg (B * ·) ((Equiv.mulLeft₀ d hd.ne').surjective.iSup_comp G)

/-- The fifth power of the unit cell's absorption time is a measurable lifetime functional. -/
noncomputable def unitAbsorptionFive (c : ℝ≥0) (z : DLoc) : ℝ≥0∞ :=
  ENNReal.ofReal (((lifetime γ (R.path z).1).toNNReal / c : ℝ≥0) ^ (5 : ℕ))

theorem measurable_unitAbsorptionFive (c : ℝ≥0) : Measurable (unitAbsorptionFive R c) := by
  have hl := CellMeasurable.measurable_lifetime (fun z => (R.path z).2)
    (fun t => (DLoc.measurable_eval t).comp R.measurable_path) γ
  exact ((NNReal.continuous_coe.measurable.comp
    ((ENNReal.measurable_toNNReal.comp hl).div_const c)).pow_const 5).ennreal_ofReal

/-- The absorption fifth moment scales by the birth size to power `5 * γ`. -/
theorem cell_absorptionFive (hc : 0 < c) (z : PathFamily) (u : Ulam) :
    ENNReal.ofReal ((absorptionTime (cell γ c (drivers R z) u) : ℝ) ^ 5) =
      ENNReal.ofReal (cell γ c (drivers R z) u 0 ^ (5 * γ)) * unitAbsorptionFive R c (z u) := by
  let b := cell γ c (drivers R z) u 0
  have hb : 0 < b := (cell_regular R hc z u).1
  let h := regular_drivers R z
  let L : ℝ := ((lifetime γ (drivers R z u)).toNNReal : ℝ)
  have htime : (absorptionTime (cell γ c (drivers R z) u) : ℝ) = b ^ γ * (L / c) := by
    rw [cell_eq_scaled R hc z u, absorptionTime_scaled' (h.cadlag u)
      (h.lifetime u) (Real.toNNReal_pos.mpr hb) hc]
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_rpow, Real.coe_toNNReal _ hb.le]
    change (b ^ γ / (c : ℝ)) * L = b ^ γ * (L / c)
    ring
  rw [htime, mul_pow, ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hb.le _) _),
    ← Real.rpow_mul_natCast hb.le]
  norm_num only [Nat.cast_ofNat, mul_comm γ]
  rfl

end PlanarMapsGrowthFragmentations.CellCanonical
