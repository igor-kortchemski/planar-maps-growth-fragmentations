/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.FixedTimeSquareSampling
public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalCells

/-!
# Square estimates for individual cells

Birth size and birth time determine the scaling and the observation age. The cell's own
driver, independent of those two quantities, supplies its square and its daughters' squares.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open BGW.Skorokhod
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.FixedTime

open Xi LampertiPath CellCanonical CellLaw.Measurable CellLaw.Dependence

/-- The sum of daughter squares born by the observation age is jointly measurable. -/
theorem measurable_clockDaughterSquare (γ : ℝ) :
    Measurable fun p : DLoc × ℝ≥0 => clockDaughterSquare γ p.1.1 p.2 := by
  classical
  let J (i : ℕ) (f : DLoc) := (localJumpTimeCover i f).untopD 0
  let A (i : ℕ) (f : DLoc) : Prop := J i f ∈ jumpTimes f.1 ∧ ∀ k < i, J k f ≠ J i f
  let F (p : (DLoc × ℝ≥0) × ℝ≥0) :=
    if clock γ p.1.1.1 p.2 ≤ (p.1.2 : ℝ≥0∞) then daughterSquare p.1.1.1 p.2 else 0
  have hJ (i : ℕ) : Measurable (J i) := (localJumpTimeCover_spec.1 i).untopD 0
  have hl := BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  have hj : Measurable fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2 :=
    DLoc.measurable_eval₂.sub hl
  have hA (i : ℕ) : MeasurableSet {f | A i f} := by
    refine ((measurableSet_lt measurable_const (hJ i)).inter
      ((measurableSet_eq_fun (hj.comp (measurable_id.prodMk (hJ i)))
        measurable_const).compl)).inter ?_
    have he : {f : DLoc | ∀ k < i, J k f ≠ J i f} =
        ⋂ k : {k : ℕ // k < i}, {f | J k f ≠ J i f} := by
      ext f
      exact ⟨fun h => mem_iInter.mpr fun k => h k k.2, fun h k hk => mem_iInter.mp h ⟨k, hk⟩⟩
    change MeasurableSet {f : DLoc | ∀ k < i, J k f ≠ J i f}
    rw [he]
    exact MeasurableSet.iInter fun k => (measurableSet_eq_fun (hJ k) (hJ i)).compl
  have hF : Measurable F := by
    have hm := measurable_fst.fst.prodMk
      (measurable_snd : Measurable fun p : (DLoc × ℝ≥0) × ℝ≥0 => p.2)
    have hc := CellMeasurable.measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval γ
    have hd : Measurable fun p : DLoc × ℝ≥0 => daughterSquare p.1.1 p.2 :=
      (((hl.exp.mul (measurable_const.sub hj.exp)).pow_const (2 : ℝ))).ennreal_ofReal
    exact (hd.comp hm).ite (measurableSet_le (hc.comp hm)
      (ENNReal.continuous_coe.measurable.comp measurable_fst.snd)) measurable_const
  have he (p : DLoc × ℝ≥0) : clockDaughterSquare γ p.1.1 p.2 =
      ∑' i, if A i p.1 then F (p, J i p.1) else 0 := by
    let φ (i : {i : ℕ | A i p.1}) : jumpTimes p.1.1 := ⟨J i p.1, i.2.1⟩
    have hi : Injective φ := by
      intro i j h
      have hh : J i p.1 = J j p.1 := congrArg Subtype.val h
      apply Subtype.ext
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact (j.2.2 i hlt hh).elim
      · exact heq
      · exact (i.2.2 j hgt hh.symm).elim
    have hs : Surjective φ := by
      intro s
      obtain ⟨i, hi⟩ := localJumpTimeCover_spec.2 p.1 s s.2.1 (sub_ne_zero.mp s.2.2)
      have hex : ∃ i, J i p.1 = s := ⟨i, by simp only [J, hi, WithTop.untopD_coe]⟩
      have hN : J (Nat.find hex) p.1 = s := Nat.find_spec hex
      refine ⟨⟨Nat.find hex, ?_⟩, Subtype.ext hN⟩
      exact ⟨hN.symm ▸ s.2, fun k hk h => Nat.find_min hex hk (h.trans hN)⟩
    let e := Equiv.ofBijective φ ⟨hi, hs⟩
    change (∑' s : jumpTimes p.1.1, F (p, s.1)) = _
    rw [← e.tsum_eq (fun s => F (p, s.1))]
    change (∑' i : {i : ℕ | A i p.1}, F (p, J i p.1)) = _
    rw [tsum_subtype {i : ℕ | A i p.1} (fun i => F (p, J i p.1))]
    apply tsum_congr
    intro i
    by_cases hAi : A i p.1 <;> simp [hAi]
  simp_rw [he]
  exact Measurable.tsum fun i => (hF.comp (measurable_id.prodMk
    ((hJ i).comp measurable_fst))).ite ((hA i).preimage measurable_fst) measurable_const

private theorem daughterMass_eq_drop {γ : ℝ} (f : DLoc) (s : ℝ≥0) :
    daughterMass f.1 s = drop (lamperti γ f.1) (clock γ f.1 s).toNNReal := by
  rw [drop_lamperti_clock f.2]
  unfold daughterMass signedJump
  rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]

private theorem ofReal_mul_sq {x y : ℝ} :
    ENNReal.ofReal ((x * y) ^ (2 : ℝ)) = ENNReal.ofReal (x ^ (2 : ℝ)) *
      ENNReal.ofReal (y ^ (2 : ℝ)) := by
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num]
  simp only [Real.rpow_natCast, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

private theorem rankedSquare_le_clockDaughterSquare {γ : ℝ} (f : DLoc)
    (hdecay : Tendsto f.1 atTop atBot) (hlife : lifetime γ f.1 ≠ ⊤)
    {x : ℝ≥0} (hx : 0 < x) (hreg : CellPathRegularity (scaled γ f.1 x 1)) (a : ℝ≥0) :
    (∑' j, if jumpTime (scaled γ f.1 x 1) j ≤ (a : ℝ≥0∞) then
      ENNReal.ofReal (jumpSize (scaled γ f.1 x 1) j ^ (2 : ℝ)) else 0) ≤
      ENNReal.ofReal ((x : ℝ) ^ (2 : ℝ)) * clockDaughterSquare γ f.1 (x ^ (-γ) * a) := by
  classical
  let g := scaled γ f.1 x 1
  let d := x ^ (-γ)
  have hd : 0 < d := NNReal.rpow_pos hx
  obtain ⟨_, hcad, _, ⟨T, _, _, hT, _⟩, _, hinf⟩ := hreg
  choose v hv using exists_isRankedJump hcad hT hinf
  have hdrop (j : ℕ) : drop g (v j) = (x : ℝ) * drop (lamperti γ f.1) (d * v j) := by
    simpa only [mul_one] using drop_scaled f.2 hdecay hx zero_lt_one (v j)
  have hpos (j : ℕ) : 0 < drop (lamperti γ f.1) (d * v j) :=
    (mul_pos_iff_of_pos_left (show 0 < (x : ℝ) from hx)).mp ((hdrop j) ▸ (hv j).1)
  choose s hs hsj using fun j => (drop_lamperti_pos_iff_exists f.2 hdecay hlife _).mp (hpos j)
  have hm (j : ℕ) : s j ∈ jumpTimes f.1 := by
    have hne : signedJump f.1 (s j) ≠ 0 := by
      unfold signedJump
      have hh : f.1 (s j) < Function.leftLim f.1 (s j) := sub_pos.mp (hsj j)
      exact sub_ne_zero.mpr hh.ne
    exact ⟨pos_of_ne_zero (fun hh => hne (hh ▸ signedJump_zero f.1)), hne⟩
  let e (j : ℕ) : jumpTimes f.1 := ⟨s j, hm j⟩
  have he : Injective e := by
    intro i j hij
    have hh : s i = s j := congrArg Subtype.val hij
    have hvv : v i = v j :=
      mul_left_cancel₀ hd.ne' ((hs i).trans
        ((congrArg (fun r => (clock γ f.1 r).toNNReal) hh).trans (hs j).symm))
    have hj := (hv j).2
    rw [← hvv] at hj
    exact_mod_cast (hv i).2.symm.trans hj
  let D (s : jumpTimes f.1) := if clock γ f.1 s.1 ≤ ((d * a : ℝ≥0) : ℝ≥0∞) then
    daughterSquare f.1 s.1 else 0
  have htest (j : ℕ) : jumpTime g j ≤ (a : ℝ≥0∞) ↔
      clock γ f.1 (s j) ≤ ((d * a : ℝ≥0) : ℝ≥0∞) := by
    rw [jumpTime_of_isRankedJump hcad hT (hv j), ← ENNReal.coe_toNNReal (clock_ne_top f.2 _),
      ← hs j, ENNReal.coe_le_coe, ENNReal.coe_le_coe, mul_le_mul_iff_right₀ hd]
  have hsize (j : ℕ) : jumpSize g j = (x : ℝ) * daughterMass f.1 (s j) := by
    rw [jumpSize_of_isRankedJump hcad hT (hv j), hdrop j, hs j, daughterMass_eq_drop f]
  calc
    _ = ∑' j, ENNReal.ofReal ((x : ℝ) ^ (2 : ℝ)) * D (e j) := by
      apply tsum_congr
      intro j
      change (if jumpTime g j ≤ (a : ℝ≥0∞) then _ else _) = _
      by_cases hj : clock γ f.1 (s j) ≤ ((d * a : ℝ≥0) : ℝ≥0∞)
      · rw [ite_eq_left ((htest j).mpr hj), hsize, ofReal_mul_sq]
        simp only [e, D, hj, ite_true, daughterSquare]
      · rw [ite_eq_right (mt (htest j).mp hj)]
        simp only [e, D, hj, ite_false, mul_zero]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ENNReal.tsum_comp_le_tsum_of_injective he D

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν)

/-- Birth data of a cell, consisting of its initial size and absolute birth time. -/
noncomputable def birthData (z : PathFamily) (u : Ulam) : ℝ × ℝ≥0∞ :=
  (cell γ 1 (drivers R z) u 0, birthTime γ 1 (drivers R z) u)

private theorem measurable_birthData (u : Ulam) :
    Measurable fun z => birthData R z u :=
  (measurable_cell_apply R zero_lt_one u 0).prodMk
    (measurable_birthTime (fun z => (regular_drivers R z).cadlag)
      (measurable_drivers R) zero_lt_one (regular_drivers R) u)

private theorem indepFun_birthData_eval [IsProbabilityMeasure ν] (u : Ulam) :
    IndepFun (fun z => birthData R z u) (fun z => z u) (productLaw ν) := by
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
    ((measurable_birthData R u).comp hm) (measurable_pi_apply (⟨u, rfl⟩ : T))
  refine hsplit.congr (ae_of_all _ fun z => ?_) (ae_of_all _ fun _ => rfl)
  let p := fill (fun (v : S) => z v)
  have hp := regular_drivers R p
  have hz := regular_drivers R z
  have he (v : Ulam) (hv : v <:+ u) (hne : v ≠ u) : drivers R p v = drivers R z v := by
    simp [drivers, p, fill, show v ∈ S from ⟨hv, hne⟩]
  exact Prod.ext (cell_zero_eq_of_strict_suffix hp.cadlag hp.zero hz.cadlag hz.zero u he)
    (birthTime_eq_of_strict_suffix u he)

/-- A cell's birth-square contribution, counted once its birth time has been reached. -/
noncomputable def bornSquare (t : ℝ≥0) (b : ℝ × ℝ≥0∞) : ℝ≥0∞ :=
  if b.2 ≤ (t : ℝ≥0∞) then ENNReal.ofReal (b.1 ^ (2 : ℝ)) else 0

theorem measurable_bornSquare (t : ℝ≥0) : Measurable (bornSquare t) :=
  (measurable_fst.pow_const (2 : ℝ)).ennreal_ofReal.ite
    (measurableSet_le measurable_snd measurable_const) measurable_const

theorem measurable_bornSquare_birthData (t : ℝ≥0) (u : Ulam) :
    Measurable fun z => bornSquare t (birthData R z u) :=
  (measurable_bornSquare t).comp (measurable_birthData R u)

theorem measurable_cellAtSquare (t : ℝ≥0) (u : Ulam) :
    Measurable fun z => ENNReal.ofReal (cellAt γ 1 (drivers R z) u t ^ (2 : ℝ)) := by
  have h := (measurable_cellAt (fun z => (regular_drivers R z).cadlag)
    (measurable_drivers R) zero_lt_one (regular_drivers R) u).comp
      (measurable_id.prodMk (measurable_const (a := t)))
  exact (h.pow_const (2 : ℝ)).ennreal_ofReal

private noncomputable def unitSquare (γ : ℝ) (p : DLoc × ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (lamperti γ p.1.1 p.2 ^ (2 : ℝ)) + clockDaughterSquare γ p.1.1 p.2

private theorem measurable_unitSquare : Measurable (unitSquare γ) :=
  ((CellMeasurable.measurable_lamperti (fun f : DLoc => f.2) DLoc.measurable_eval γ).pow_const
    (2 : ℝ)).ennreal_ofReal.add (measurable_clockDaughterSquare γ)

private noncomputable def observationAge (γ : ℝ) (t : ℝ≥0) (b : ℝ × ℝ≥0∞) : ℝ≥0 :=
  (Real.exp (Real.log b.1 * (-γ))).toNNReal * (t - b.2.toNNReal)

private theorem measurable_observationAge (γ : ℝ) (t : ℝ≥0) :
    Measurable (observationAge γ t) :=
  (measurable_real_toNNReal.comp (measurable_fst.log.mul_const (-γ)).exp).mul
    (measurable_const.sub (ENNReal.measurable_toNNReal.comp measurable_snd))

private theorem observationAge_eq (t : ℝ≥0) {b : ℝ × ℝ≥0∞} (hb : 0 < b.1) :
    observationAge γ t b = b.1.toNNReal ^ (-γ) * (t - b.2.toNNReal) := by
  unfold observationAge
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_rpow, Real.coe_toNNReal _ hb.le,
    Real.rpow_def_of_pos hb]

private theorem cellAt_add_daughters_le (t : ℝ≥0) (z : PathFamily) (u : Ulam) :
    ENNReal.ofReal (cellAt γ 1 (drivers R z) u t ^ (2 : ℝ)) +
      (∑' j, bornSquare t (birthData R z (j :: u))) ≤
      bornSquare t (birthData R z u) *
        unitSquare γ (R.path (z u), observationAge γ t (birthData R z u)) := by
  classical
  let y := drivers R z
  let b := birthData R z u
  let x := b.1.toNNReal
  let a := t - b.2.toNNReal
  have hreg := cell_regular R (c := 1) zero_lt_one z u
  have hb : 0 < b.1 := hreg.1
  have hx : 0 < x := Real.toNNReal_pos.mpr hb
  have hcoe : (x : ℝ) = b.1 := Real.coe_toNNReal _ hb.le
  have hscale : cell γ 1 y u = scaled γ (R.path (z u)).1 x 1 :=
    cell_eq_scaled R zero_lt_one z u
  by_cases ht : b.2 ≤ (t : ℝ≥0∞)
  · have hfin : b.2 ≠ ⊤ := ne_of_lt (ht.trans_lt ENNReal.coe_lt_top)
    have htest (j : ℕ) : (birthData R z (j :: u)).2 ≤ (t : ℝ≥0∞) ↔
        jumpTime (cell γ 1 y u) j ≤ (a : ℝ≥0∞) := by
      change b.2 + jumpTime (cell γ 1 y u) j ≤ (t : ℝ≥0∞) ↔ _
      change _ ↔ jumpTime (cell γ 1 y u) j ≤ ((t - b.2.toNNReal : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.le_sub_iff_add_le_left hfin ht, ENNReal.coe_sub,
        ENNReal.coe_toNNReal hfin]
    have hsum : (∑' j, bornSquare t (birthData R z (j :: u))) ≤
        ENNReal.ofReal ((x : ℝ) ^ (2 : ℝ)) *
          clockDaughterSquare γ (R.path (z u)).1 (x ^ (-γ) * a) := by
      refine le_trans ?_ (rankedSquare_le_clockDaughterSquare (R.path (z u))
        ((R.regular (z u)).decay u) ((R.regular (z u)).lifetime u) hx (hscale ▸ hreg) a)
      apply le_of_eq
      apply tsum_congr
      intro j
      have hs : (birthData R z (j :: u)).1 = jumpSize (cell γ 1 y u) j := birth_cons R z u j
      simp only [bornSquare, htest j, hscale, hs]
    have hnow : cellAt γ 1 y u t = (x : ℝ) *
        lamperti γ (R.path (z u)).1 (x ^ (-γ) * a) := by
      have ht' : birthTime γ 1 y u ≤ (t : ℝ≥0∞) := ht
      rw [cellAt, ite_eq_left ht', hscale]
      simp only [scaled, mul_one]
      rfl
    change ENNReal.ofReal (cellAt γ 1 y u t ^ (2 : ℝ)) + _ ≤
      bornSquare t b * unitSquare γ (R.path (z u), observationAge γ t b)
    have hw : bornSquare t b = ENNReal.ofReal ((x : ℝ) ^ (2 : ℝ)) := by
      rw [bornSquare, ite_eq_left ht, hcoe]
    rw [hnow, ofReal_mul_sq, observationAge_eq t hb, hw, unitSquare, mul_add]
    exact add_le_add_right hsum _
  · have hzero (j : ℕ) : bornSquare t (birthData R z (j :: u)) = 0 := by
      apply ite_eq_right
      intro hj
      change b.2 + jumpTime (cell γ 1 y u) j ≤ (t : ℝ≥0∞) at hj
      exact ht (le_self_add.trans hj)
    have ht' : ¬ birthTime γ 1 y u ≤ (t : ℝ≥0∞) := ht
    change ENNReal.ofReal (cellAt γ 1 y u t ^ (2 : ℝ)) + _ ≤ _
    rw [cellAt, ite_eq_right ht']
    simp [hzero]

/-- A cell and the daughters it has produced by time `t` use at most its birth-square
contribution in expectation. -/
theorem lintegral_cellAt_add_daughters_le [IsProbabilityMeasure ν]
    (hν : IsXi (fun f : DLoc => f.1) ν) (t : ℝ≥0) (u : Ulam) :
    (∫⁻ z, ENNReal.ofReal (cellAt γ 1 (drivers R z) u t ^ (2 : ℝ)) +
      (∑' j, bornSquare t (birthData R z (j :: u))) ∂productLaw ν) ≤
      ∫⁻ z, bornSquare t (birthData R z u) ∂productLaw ν := by
  let b (z : PathFamily) := birthData R z u
  let P := productLaw ν
  let F (p : (ℝ × ℝ≥0∞) × DLoc) := bornSquare t p.1 *
    unitSquare γ (R.path p.2, observationAge γ t p.1)
  have hb := measurable_birthData R u
  have hu : Measurable fun z : PathFamily => z u := measurable_pi_apply u
  have hF : Measurable F := ((measurable_bornSquare t).comp measurable_fst).mul
    ((measurable_unitSquare (γ := γ)).comp ((R.measurable_path.comp measurable_snd).prodMk
      ((measurable_observationAge γ t).comp measurable_fst)))
  have hmap : P.map (fun z => (b z, z u)) = (P.map b).prod ν := by
    rw [(indepFun_birthData_eval R u).map_prod_eq_prod_map_map hb.aemeasurable hu.aemeasurable]
    rw [show P.map (fun z : PathFamily => z u) = ν from
      Measure.infinitePi_map_eval (fun _ : Ulam => ν) u]
  have hunit (a : ℝ≥0) : (∫⁻ f, unitSquare γ (R.path f, a) ∂ν) ≤ 1 := by
    have he : (fun f => unitSquare γ (R.path f, a)) =ᵐ[ν] fun f => unitSquare γ (f, a) :=
      R.ae_eq.mono fun f hf => congrArg (fun z => unitSquare γ (z, a)) hf
    rw [lintegral_congr_ae he]
    exact lintegral_lamperti_add_clockDaughterSquare measurable_id hν γ a
  calc
    _ ≤ ∫⁻ z, F (b z, z u) ∂P := lintegral_mono (cellAt_add_daughters_le R t · u)
    _ = ∫⁻ p, F p ∂(P.map b).prod ν := by rw [← hmap, lintegral_map hF (hb.prodMk hu)]
    _ = ∫⁻ d, ∫⁻ f, F (d, f) ∂ν ∂P.map b := lintegral_prod _ hF.aemeasurable
    _ ≤ ∫⁻ d, bornSquare t d ∂P.map b := by
      apply lintegral_mono
      intro d
      change (∫⁻ f, bornSquare t d * unitSquare γ (R.path f, observationAge γ t d) ∂ν) ≤ _
      have hm : Measurable fun f => unitSquare γ (R.path f, observationAge γ t d) :=
        (measurable_unitSquare (γ := γ)).comp (R.measurable_path.prodMk measurable_const)
      rw [lintegral_const_mul _ hm]
      calc
        _ ≤ bornSquare t d * 1 := by gcongr; exact hunit _
        _ = _ := mul_one _
    _ = _ := lintegral_map (measurable_bornSquare t) hb

end PlanarMapsGrowthFragmentations.FixedTime
