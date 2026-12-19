/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitRanks
public import PlanarMapsGrowthFragmentations.Paths.ClockScaling
public import PlanarMapsGrowthFragmentations.Paths.ClockPostcomp
public import PlanarMapsGrowthFragmentations.Paths.ClockProduct

/-!
# Iterating a coupled sequence of marked careers through the Ulam tree
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LampertiPath

/-- The starting perimeter selected by the marked cell recursion. -/
noncomputable def discreteBirth (p : ℕ) (D : MarkedSeedSpace) : Ulam → ℕ
  | [] => p
  | j :: u => rankedDaughter (markedCell p D u) j

theorem markedCell_eq_discreteBirth (p : ℕ) (D : MarkedSeedSpace) (u : Ulam) :
    markedCell p D u = D u (discreteBirth p D u) := by
  cases u <;> rfl

/-- Each cell uses the gap sequence of its selected career and the common perimeter
normalization. -/
noncomputable def coupledPoissonCell (D : MarkedSeedSpace) (E : Ulam → ℕ → ℕ → ℝ)
    (p : ℕ) (u : Ulam) (t : ℝ≥0) : ℝ :=
  poissonCareer p (markedCell p D u, E u (discreteBirth p D u)) t

/-- Positive gaps with diverging arrival times give a càdlàg career. -/
theorem isCadlag_poissonCareer_of_good {p : ℕ} (w : ℕ → ℕ × ℕ)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (hdiv : Tendsto (twigArrival e) atTop atTop) :
    IsCadlag (poissonCareer p (w, e)) := by
  let c := scaledTwigClock e he hdiv (twigRate_pos p)
  let f := K4Clocks.natFloorPath (twigRate p) (fun k => ((w k).1 : ℝ) / p)
  have heq : poissonCareer p (w, e) = f ∘ c.symm := by
    funext t
    have hh := holdingPath_comp_scaledTwigClock he hdiv (twigRate_pos p)
      (fun k => ((w k).1 : ℝ) / p) (c.symm t)
    change poissonCareer p (w, e) (c (c.symm t)) = f (c.symm t) at hh
    simpa only [OrderIso.apply_symm_apply, Function.comp_apply] using hh
  rw [heq]
  exact isCadlag_comp_monotone
    (K4Clocks.isCadlag_natFloorPath _ (NNReal.coe_nonneg _) _)
    c.symm.continuous c.symm.monotone

private theorem poissonCareer_rescale {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (z : (ℕ → ℕ × ℕ) × (ℕ → ℝ)) (t : ℝ≥0) :
    poissonCareer p z t =
      ((m : ℝ) / p) *
        poissonCareer m z ((((m : ℝ≥0) / p) ^ (-(3 / 2) : ℝ)) * t) := by
  have hpR : 0 < (p : ℝ) := by positivity
  have hmR : 0 < (m : ℝ) := by positivity
  have hscale : (twigRate m : ℝ) * (((m : ℝ≥0) / p) ^ (-(3 / 2) : ℝ) : ℝ≥0) =
      (twigRate p : ℝ) := by
    rw [twigRate_eq hp, twigRate_eq hm, NNReal.coe_rpow, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_natCast,
      Real.rpow_neg (div_nonneg hmR.le hpR.le), Real.div_rpow hmR.le hpR.le]
    field_simp [Real.rpow_pos_of_pos hmR, Real.rpow_pos_of_pos hpR]
  simp only [poissonCareer, holdingPath, NNReal.coe_mul,
    ← mul_assoc, hscale]
  field_simp

private theorem born_tendsto_atTop {p m : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hptop : Tendsto p atTop atTop) {x : ℝ} (hx : 0 < x)
    (h : Tendsto (fun n => (m n : ℝ) / p n) atTop (𝓝 x)) :
    Tendsto m atTop atTop := by
  have hcast : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hptop
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually_const_lt (half_lt_self hx),
    hcast.eventually_ge_atTop (2 * b / x)] with n hn hb
  have hpR : 0 < (p n : ℝ) := by exact_mod_cast hp n
  have hh := (lt_div_iff₀ hpR).mp hn
  have hb' := (div_le_iff₀ hx).mp hb
  exact_mod_cast (show (b : ℝ) ≤ m n by nlinarith)

/-- Local path convergence persists along any cofinal reindexing. -/
theorem j1Tendsto_reindex {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    J1Tendsto (fun n => f (m n)) g := by
  rw [j1Tendsto_iff_j1Near] at h ⊢
  exact fun T ε hε => hm.eventually (h T ε hε)

private theorem j1Tendsto_eventually_eq {f h : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : J1Tendsto f g) (he : ∀ᶠ n in atTop, f n = h n) : J1Tendsto h g := by
  rw [j1Tendsto_iff_j1Near] at hf ⊢
  intro T ε hε
  filter_upwards [hf T ε hε, he] with n hn he
  rwa [← he]

private theorem j1Tendsto_mul_scalar {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) (hg : IsCadlag g) {a : ℕ → ℝ} {x : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) : J1Tendsto (fun n t => a n * f n t) (fun t => x * g t) := by
  have hpair : J1Tendsto (fun n t => (a n, f n t)) (fun t => (x, g t)) := by
    obtain ⟨c, hc, hp⟩ := h
    refine ⟨c, hc, fun T => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [((Metric.tendsto_nhds.mp ha) ε hε),
      (Metric.tendstoUniformlyOn_iff.mp (hp T)) ε hε] with n hn hpath t ht
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [dist_comm] using hn, hpath t ht⟩
  have hcad : IsCadlag (fun t => (x, g t)) := by
    constructor
    · intro t
      exact continuousWithinAt_const.prodMk (hg.isRightContinuous t)
    · intro t
      obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT t
      exact ⟨(x, l), tendsto_const_nhds.prodMk_nhds hl⟩
  exact hpair.comp hcad (continuous_fst.mul continuous_snd)

private theorem rescaled_tail {p m : ℕ → ℕ} {x : ℝ}
    (hp : ∀ n, 0 < p n) (hx : 0 < x) (h : Tendsto (fun n => (m n : ℝ) / p n) atTop (𝓝 x))
    (hm : Tendsto m atTop atTop)
    {f : ℕ → ℝ≥0 → ℝ} {z : ℕ → (ℕ → ℕ × ℕ) × (ℕ → ℝ)}
    (hf : ∀ n, f n = poissonCareer n (z n))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ m in atTop, ∀ t ≥ T, |f m t| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ≥ T, |poissonCareer (p n) (z (m n)) t| ≤ ε := by
  intro ε hε
  let r (n : ℕ) : ℝ≥0 := (m n : ℝ≥0) / p n
  let xpos := x.toNNReal
  have hxpos : 0 < xpos := Real.toNNReal_pos.mpr hx
  have hr : Tendsto r atTop (𝓝 xpos) := by
    have hh := (continuous_real_toNNReal.continuousAt.tendsto).comp h
    refine hh.congr fun n => ?_
    apply NNReal.eq
    rw [Function.comp_apply, Real.coe_toNNReal _ (by positivity)]
    rfl
  let a := xpos ^ (-(3 / 2) : ℝ)
  have ha : 0 < a := NNReal.rpow_pos hxpos
  have htime := (NNReal.continuousAt_rpow_const (y := -(3 / 2 : ℝ))
    (Or.inl hxpos.ne')).tendsto.comp hr
  obtain ⟨T, hT⟩ := htail (ε / (x + 1)) (by positivity)
  refine ⟨T / (a / 2), ?_⟩
  filter_upwards [hm.eventually hT, hm.eventually_ge_atTop 1,
    h.eventually_lt_const (show x < x + 1 by linarith),
    htime.eventually_const_lt (half_lt_self ha)] with n hsmall hn hsize htime n'
  intro ht
  have htime' : T ≤ (r n ^ (-(3 / 2) : ℝ)) * n' := by
    have hhalf : 0 < a / 2 := half_pos ha
    calc
      T ≤ n' * (a / 2) := (div_le_iff₀ hhalf).mp ht
      _ ≤ _ := by rw [mul_comm n']; exact mul_le_mul_left htime.le n'
  rw [poissonCareer_rescale (hp n) hn, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m n : ℝ) / p n), ← hf]
  have hb := hsmall _ htime'
  have hxb : 0 < x + 1 := by positivity
  have hbound := mul_le_mul hsize.le hb (abs_nonneg _) hxb.le
  rwa [mul_div_cancel₀ _ hxb.ne'] at hbound

/-- A mother's local path limit and late-tail control identify the daughter's scale
and give her local limit along the selected starting perimeters. -/
theorem coupledPoissonCell_child_j1 (hmatch : MarkedRankMatching)
    (D : MarkedSeedSpace) (E : Ulam → ℕ → ℕ → ℝ) {y : Ulam → ℝ≥0 → ℝ}
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hptop : Tendsto p atTop atTop)
    (u : Ulam) (j : ℕ)
    (hlegal : ∀ m k, LegalMark (D u m k).1 (D u m (k + 1)).1 (D u m k).2)
    (he : ∀ m k, 0 < E u m k)
    (hdiv : ∀ m, Tendsto (twigArrival (E u m)) atTop atTop)
    (hregular : CellPathRegularity (cell (3 / 2) (2 * tTri) y u))
    (hg : IsCadlag (fun t => cellXTilde (y (j :: u)) (2 * tTri * t)))
    (hunit : J1Tendsto (fun m => poissonCareer m (D (j :: u) m, E (j :: u) m))
      (fun t => cellXTilde (y (j :: u)) (2 * tTri * t)))
    (hmother : J1Tendsto (fun n => coupledPoissonCell D E (p n) u)
      (cell (3 / 2) (2 * tTri) y u))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ≥ T, |coupledPoissonCell D E (p n) u t| ≤ ε) :
    Tendsto (fun n => (discreteBirth (p n) D (j :: u) : ℝ) / p n) atTop
      (𝓝 (jumpSize (cell (3 / 2) (2 * tTri) y u) j)) ∧
    J1Tendsto (fun n => coupledPoissonCell D E (p n) (j :: u))
      (cell (3 / 2) (2 * tTri) y (j :: u)) := by
  let m (n : ℕ) := discreteBirth (p n) D (j :: u)
  let x := jumpSize (cell (3 / 2) (2 * tTri) y u) j
  have hreg := hregular
  obtain ⟨_, hc, _, ⟨T₀, _, _, h0, _⟩, _, hinf⟩ := hreg
  obtain ⟨t, ht⟩ := exists_isRankedJump hc h0 hinf j
  have hx : 0 < x := by rw [show x = jumpSize (cell (3 / 2) (2 * tTri) y u) j from rfl,
    jumpSize_of_isRankedJump hc h0 ht]; exact ht.1
  have hb : Tendsto (fun n => (m n : ℝ) / p n) atTop (𝓝 x) := by
    apply ranked_birth_of_poissonCareer hmatch hp hptop
      (w := fun n => markedCell (p n) D u) (e := fun n => E u (discreteBirth (p n) D u))
    · intro n k
      rw [markedCell_eq_discreteBirth (p n) D u]
      exact hlegal _ k
    · exact fun n => he _
    · exact fun n => hdiv _
    · exact hregular
    · exact fun n => isCadlag_poissonCareer_of_good _
        (he (discreteBirth (p n) D u)) (hdiv _)
    · exact hmother
    · exact htail
  have hm := born_tendsto_atTop hp hptop hx hb
  let r (n : ℕ) : ℝ≥0 := (m n : ℝ≥0) / p n
  have hr : Tendsto r atTop (𝓝 x.toNNReal) := by
    refine ((continuous_real_toNNReal.continuousAt.tendsto).comp hb).congr fun n => ?_
    apply NNReal.eq
    rw [Function.comp_apply, Real.coe_toNNReal _ (by positivity)]
    rfl
  have hxp : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx
  have ha := (NNReal.continuousAt_rpow_const (x := x.toNNReal) (y := -(3 / 2 : ℝ))
    (Or.inl hxp.ne')).tendsto.comp hr
  have hc₁ := (j1Tendsto_reindex hunit hm).timeScale
    (NNReal.rpow_pos hxp) ha
  have hgl : IsCadlag (fun t => cellXTilde (y (j :: u))
      (2 * tTri * (x.toNNReal ^ (-(3 / 2) : ℝ) * t))) :=
    isCadlag_comp_monotone hg (continuous_const.mul continuous_id)
      (fun _ _ hst => mul_le_mul_right hst _)
  have hlim := j1Tendsto_mul_scalar hc₁ hgl hb
  have heq (t : ℝ≥0) : cell (3 / 2) (2 * tTri) y (j :: u) t =
      x * cellXTilde (y (j :: u)) (2 * tTri * (x.toNNReal ^ (-(3 / 2) : ℝ) * t)) := by
    change x * lamperti (3 / 2) (y (j :: u))
      (x.toNNReal ^ (-(3 / 2) : ℝ) * (2 * tTri * t)) = _
    rw [cellXTilde, mul_left_comm (2 * tTri)]
  rw [← funext heq] at hlim
  refine ⟨hb, ?_⟩
  apply j1Tendsto_eventually_eq hlim
  filter_upwards [hm.eventually_ge_atTop 1] with n hn
  funext t
  exact (poissonCareer_rescale (hp n) hn _ t).symm.trans (by
    rw [coupledPoissonCell, markedCell_eq_discreteBirth])

set_option maxHeartbeats 600000 in
/-- Generation induction for a coupled collection of unit careers. Only the matching
input is needed to identify the jumps, once each unit career has its path limit and
uniform tail control. -/
theorem coupledPoissonCell_j1 (hmatch : MarkedRankMatching)
    (D : MarkedSeedSpace) (E : Ulam → ℕ → ℕ → ℝ) {y : Ulam → ℝ≥0 → ℝ}
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hptop : Tendsto p atTop atTop)
    (hlegal : ∀ u m k, LegalMark (D u m k).1 (D u m (k + 1)).1 (D u m k).2)
    (he : ∀ u m k, 0 < E u m k)
    (hdiv : ∀ u m, Tendsto (twigArrival (E u m)) atTop atTop)
    (hregular : ∀ u, CellPathRegularity (cell (3 / 2) (2 * tTri) y u))
    (hg : ∀ u, IsCadlag fun t => cellXTilde (y u) (2 * tTri * t))
    (hunit : ∀ u, J1Tendsto (fun m => poissonCareer m (D u m, E u m))
      (fun t => cellXTilde (y u) (2 * tTri * t)))
    (htail : ∀ u (ε : ℝ), 0 < ε → ∃ T : ℝ≥0, ∀ᶠ m in atTop,
      ∀ t ≥ T, |poissonCareer m (D u m, E u m) t| ≤ ε) :
    ∀ u, J1Tendsto (fun n => coupledPoissonCell D E (p n) u) (cell (3 / 2) (2 * tTri) y u) := by
  have H (u : Ulam) :
      J1Tendsto (fun n => coupledPoissonCell D E (p n) u) (cell (3 / 2) (2 * tTri) y u) ∧
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop,
          ∀ t ≥ T, |coupledPoissonCell D E (p n) u t| ≤ ε := by
    induction u with
    | nil => exact ⟨j1Tendsto_reindex (hunit []) hptop,
        fun ε hε => let ⟨T, hT⟩ := htail [] ε hε; ⟨T, hptop.eventually hT⟩⟩
    | cons j u ihu =>
      obtain ⟨hb, hj⟩ := coupledPoissonCell_child_j1 hmatch D E p hp hptop u j
        (hlegal u) (he u) (hdiv u) (hregular u) (hg (j :: u)) (hunit (j :: u)) ihu.1 ihu.2
      have hx : 0 < jumpSize (cell (3 / 2) (2 * tTri) y u) j := by
        obtain ⟨_, hc, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := hregular u
        obtain ⟨t, ht⟩ := exists_isRankedJump hc h0 hinf j
        rw [jumpSize_of_isRankedJump hc h0 ht]
        exact ht.1
      have hm := born_tendsto_atTop hp hptop hx hb
      let z (m : ℕ) := (D (j :: u) m, E (j :: u) m)
      refine ⟨hj, ?_⟩
      have htt := rescaled_tail (z := z) hp hx hb hm (fun _ => rfl) (htail (j :: u))
      simpa only [coupledPoissonCell, markedCell_eq_discreteBirth, z] using htt
  exact fun u => (H u).1

/-- For distinct limit age-jump times, the coordinate limits combine with a single
Skorokhod clock. -/
theorem j1Tendsto_finset_of_no_common_jump {F : Finset Ulam}
    {f : ℕ → Ulam → ℝ≥0 → ℝ} {g : Ulam → ℝ≥0 → ℝ}
    (hf : ∀ u ∈ F, J1Tendsto (fun n => f n u) (g u))
    (hg : ∀ u ∈ F, IsCadlag (g u))
    (hdis : ∀ u ∈ F, ∀ v ∈ F, ∀ t,
      drop (g u) t ≠ 0 → drop (g v) t ≠ 0 → u = v) :
    J1Tendsto (fun n t (u : F) => f n u t) (fun t (u : F) => g u t) := by
  classical
  by_cases h : Nonempty F
  · let _ := h
    apply K4Clocks.j1Tendsto_pi_of_common_clock_matching
      (fun i : F => hf i i.2) (fun i : F => hg i i.2)
    intro i j t hi hj
    have hi' : drop (g i) t ≠ 0 := by
      unfold drop
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hi))
    have hj' : drop (g j) t ≠ 0 := by
      unfold drop
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hj))
    have he : i = j := Subtype.ext (hdis i i.2 j j.2 t hi' hj')
    subst j
    exact Filter.Eventually.of_forall fun _ => rfl
  · let _ : IsEmpty F := not_nonempty_iff.mp h
    apply j1Tendsto_iff_j1Near.mpr
    intro T ε hε
    exact Filter.Eventually.of_forall fun n => J1Near.of_dist_le hε.le fun t _ => by
      rw [show (fun u : F => f n u t) = (fun u : F => g u t) from Subsingleton.elim _ _,
        dist_self]
      exact hε.le

end Lemma17Node
end PlanarMapsGrowthFragmentations
