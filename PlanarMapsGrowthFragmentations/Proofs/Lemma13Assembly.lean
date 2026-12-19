/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterLaw
public import PlanarMapsGrowthFragmentations.Limit.CellEntrance
public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RationalMapping
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Entrance marks and the continuous mapping argument for Lemma 13
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical

universe u

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The lower entrance index in the original discrete perimeter units. -/
noncomputable def rootEntranceIndex (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) : ℝ≥0∞ :=
  entrance (ε * p) (fun n => ((A.cycle T [] n).length : ℝ)) fun n => n

/-- The entrance mark after the time rescaling of Proposition 9. -/
noncomputable def rootEntranceMark (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) : ℝ≥0∞ :=
  rootEntranceIndex A ε p T / ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ))

/-- The discrete entrance index is measurable in the root perimeters. -/
theorem measurable_rootEntranceIndex {A : PeelingAlgorithm} (hA : A.IsLayers) (ε : ℝ) (p : ℕ) :
    Measurable (rootEntranceIndex A ε p) := by
  have he : rootEntranceIndex A ε p = fun T =>
      ⨅ n : ℕ, if ((A.cycle T [] n).length : ℝ) ≤ ε * p then (n : ℝ≥0∞) else ⊤ := by
    funext T
    unfold rootEntranceIndex entrance
    congr 1
    funext n
    by_cases h : ((A.cycle T [] n).length : ℝ) ≤ ε * p <;> simp [h]
  rw [he]
  apply Measurable.iInf
  intro n
  exact Measurable.ite (measurableSet_le
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_rootState hA n).fst)
    measurable_const) measurable_const measurable_const

/-- The rescaled discrete entrance is the entrance of the perimeter floor path. -/
theorem rootEntranceMark_eq_lowerEntrance (A : PeelingAlgorithm) (ε : ℝ) {p : ℕ}
    (hp : 0 < p) (T : Triangulation) :
    rootEntranceMark A ε p T = lowerEntrance ε (rootPerimeterPath A p T) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [rootEntranceMark, rootEntranceIndex, K11Entrance.entrance_div_ofReal (by positivity)]
  unfold lowerEntrance rootPerimeterPath entrance
  congr 1
  funext t
  rw [show (((A.cycle T [] ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊).length : ℝ) ≤ ε * p) ↔
      ((A.cycle T [] ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊).length : ℝ) / p ≤ ε from
    (div_le_iff₀ hp').symm]

/-- At every positive perimeter parameter the Borel representative agrees with the root mark. -/
theorem rootEntranceMark_eq_rationalEntrance (A : PeelingAlgorithm) (ε : ℝ) {p : ℕ}
    (hp : 0 < p) (T : Triangulation) :
    rootEntranceMark A ε p T = rationalEntrance ε (rootPerimeterPath A p T) := by
  rw [rootEntranceMark_eq_lowerEntrance A ε hp T]
  exact (rationalEntrance_floor (by positivity) (fun i => ((A.cycle T [] i).length : ℝ) / p)).symm

/-- The height coordinate used in Lemma 13, stopped at the discrete entrance index. -/
noncomputable def rootStoppedHeight (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) (t : ℝ≥0) : ℝ :=
  let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
  ((A.minHeight T ⌊(min (n : ℝ≥0∞) (rootEntranceIndex A ε p T)).toReal⌋₊).toNat : ℝ) /
    √(p : ℝ)

/-- The normalized perimeter and stopped height form a measurable càdlàg pair. -/
theorem aePath_rootStoppedHeight {A : PeelingAlgorithm} (hA : A.IsLayers) (ε : ℝ) (p : ℕ) :
    AEPath (boltzmann p) (fun T t => (rootPerimeterPath A p T t, rootStoppedHeight A ε p T t)) := by
  have hmin (i : ℕ) (T : Triangulation) :
      (A.minHeight T i).toNat = ⌊PeelingD2.meanHeight (A.cycle T [] i)⌋₊ := by
    by_cases h : A.cycle T [] i = []
    · change (Twigs.minOn T.toRootedMap (A.cycle T [] i)).toNat = _
      simp [h, PeelingD2.meanHeight]
    · obtain ⟨hl, hh⟩ := root_height_gap hA h
      exact le_antisymm (Nat.le_floor hl) (Nat.le_of_lt_succ ((Nat.floor_lt
        (le_trans (Nat.cast_nonneg _) hl)).mpr (by push_cast; exact hh)))
  have hheight (i : ℕ) : Measurable (fun T => ((A.minHeight T i).toNat : ℝ) / √(p : ℝ)) := by
    simp_rw [hmin]
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ) / √(p : ℝ))).comp
      (Nat.measurable_floor.comp (measurable_rootState hA i).snd.snd)
  refine ⟨fun t => (aePath_rootPerimeterPath hA p).1 t |>.prodMk ?_, ae_of_all _ fun T => ?_⟩
  · let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
    let j (T : Triangulation) := ⌊(min (n : ℝ≥0∞) (rootEntranceIndex A ε p T)).toReal⌋₊
    have hj : Measurable j := Nat.measurable_floor.comp
      (ENNReal.measurable_toReal.comp (measurable_const.min (measurable_rootEntranceIndex hA ε p)))
    have hm : Measurable fun T => ((A.minHeight T (j T)).toNat : ℝ) / √(p : ℝ) := by
      intro U hU
      have he : (fun T => ((A.minHeight T (j T)).toNat : ℝ) / √(p : ℝ)) ⁻¹' U =
          ⋃ k : ℕ, {T | j T = k} ∩ (fun T => ((A.minHeight T k).toNat : ℝ) / √(p : ℝ)) ⁻¹' U := by
        ext T
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨j T, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
      rw [he]
      exact MeasurableSet.iUnion fun k =>
        (hj (measurableSet_singleton k)).inter (hheight k hU)
    exact hm.aemeasurable
  · have hY := SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ (3 / 2 : ℝ))
      (fun i => ((A.cycle T [] i).length : ℝ) / p)
    have hH := SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ (3 / 2 : ℝ))
      (fun i => ((A.minHeight T ⌊(min (i : ℝ≥0∞) (
        rootEntranceIndex A ε p T)).toReal⌋₊).toNat : ℝ) / √(p : ℝ))
    refine ⟨fun t => (hY.isRightContinuous t).prodMk_nhds (hH.isRightContinuous t), ?_⟩
    intro t
    obtain ⟨u, hu⟩ := hY.tendsto_nhdsLT t
    obtain ⟨v, hv⟩ := hH.tendsto_nhdsLT t
    exact ⟨(u, v), hu.prodMk_nhds hv⟩


private theorem joint_congr_ae {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'}
    {Y Y' : ∀ n, Ω n → ℝ≥0 → ℝ × ℝ} {S S' : ∀ n, Ω n → ℝ≥0∞}
    {Z Z' : Ω' → ℝ≥0 → ℝ × ℝ} {R R' : Ω' → ℝ≥0∞}
    (h : TendstoInLawJoint atTop μ Y S ν Z R)
    (hy : ∀ n, Y n =ᵐ[μ n] Y' n) (hs : ∀ n, S n =ᵐ[μ n] S' n)
    (hz : Z =ᵐ[ν] Z') (hr : R =ᵐ[ν] R') :
    TendstoInLawJoint atTop μ Y' S' ν Z' R' := by
  refine ⟨fun n => ⟨fun t => ((h.1 n).1 t).congr ((hy n).mono fun _ he => congrFun he t),
      ((h.1 n).2).congr (hs n)⟩,
    ⟨fun t => (h.2.1.1 t).congr (hz.mono fun _ he => congrFun he t), h.2.1.2.congr hr⟩,
    fun n => ((h.aePath n).2.and (hy n)).mono (fun _ hw => hw.2 ▸ hw.1),
    (h.aePath_limit.2.and hz).mono (fun _ hw => hw.2 ▸ hw.1), ?_⟩
  intro Φ hm hb hc
  have H := h.2.2.2.2 Φ hm hb hc
  have hl : (∫ ω, Φ (Z ω, R ω) ∂ν) = ∫ ω, Φ (Z' ω, R' ω) ∂ν :=
    integral_congr_ae ((hz.and hr).mono fun _ ⟨h₁, h₂⟩ => by simp only [h₁, h₂])
  rw [hl] at H
  exact H.congr fun n => integral_congr_ae (((hy n).and (hs n)).mono
    fun _ ⟨h₁, h₂⟩ => by simp only [h₁, h₂])

/-- For thresholds in `(0,1)`, the normalized perimeter, its stopped reciprocal integral,
and its entrance time converge jointly. The limiting strict passage is the only input
about the entrance of the limiting cell. -/
theorem tendstoInLawJoint_rootStoppedIntegral {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℝ} (hε : 0 < ε)
    (hpass : ∀ᵐ ω ∂μ, StrictPassage ε (fun t => cellXTilde (ξ ω) (2 * tTri * t))) :
    TendstoInLawJoint atTop boltzmann
      (fun p T t => (rootPerimeterPath A p T t, (aTri : ℝ) *
        stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t))
      (rootEntranceMark A ε) μ
      (fun ω t => let g := fun t => cellXTilde (ξ ω) (2 * tTri * t)
        (g t, (aTri : ℝ) * stoppedReciprocal g (lowerEntrance ε g) t))
      (fun ω => lowerEntrance ε (fun t => cellXTilde (ξ ω) (2 * tTri * t))) := by
  let Z := fun ω t => cellXTilde (ξ ω) (2 * tTri * t)
  let N := fun p T t => (rootPerimeterPath A p T t,
    (aTri : ℝ) * stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t)
  have hτ (p : ℕ) : Measurable (rootEntranceMark A ε p) :=
    (measurable_rootEntranceIndex hA ε p).div_const _
  have hN (p : ℕ) : AEPath (boltzmann p) (N p) := by
    have hY := aePath_rootPerimeterPath hA p
    have ht := hτ p
    refine ⟨fun t => ?_, ?_⟩
    · have harg : AEMeasurable (fun T =>
          ((CadlagPath.ofFun (rootPerimeterPath A p T), rootEntranceMark A ε p T), t))
          (boltzmann p) :=
        (hY.aemeasurable_ofFun.prodMk ht.aemeasurable).prodMk aemeasurable_const
      have hm := measurable_stoppedReciprocal.comp_aemeasurable harg
      have hI : AEMeasurable (fun T =>
          stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t)
          (boltzmann p) :=
        hm.congr (hY.ofFun_ae_eq.mono fun T hT => by simp [hT])
      exact (hY.1 t).prodMk (aemeasurable_const.mul hI)
    · filter_upwards [hY.2, BoltzmannProbability.ae_finite_perimeter p] with T hT hpT
      have hp : 0 < p := hpT.2 ▸ T.perimeter_pos
      have hbefore (t : ℝ≥0) (ht : (t : ℝ≥0∞) < rootEntranceMark A ε p T) : ε <
          rootPerimeterPath A p T t := by
        rw [rootEntranceMark_eq_lowerEntrance A ε hp] at ht
        exact lt_value_before_entrance ht
      have hcont : Continuous fun t => (aTri : ℝ) *
          stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t :=
        continuous_const.mul (continuous_stoppedReciprocal_of_before hε hT _ hbefore)
      have hI := hcont.isCadlag
      refine ⟨fun t => (hT.isRightContinuous t).prodMk_nhds (hI.isRightContinuous t), ?_⟩
      intro t
      obtain ⟨u, hu⟩ := hT.tendsto_nhdsLT t
      obtain ⟨v, hv⟩ := hI.tendsto_nhdsLT t
      exact ⟨(u, v), hu.prodMk_nhds hv⟩
  apply tendstoInLawJoint_of_nat_add hN (fun p => (hτ p).aemeasurable) 1
  let (n : ℕ) : IsProbabilityMeasure (boltzmann (n + 1)) := boltzmannProbability _ (by omega)
  have hY := (tendstoInLaw_rootPerimeterPath hA hξ).comp_tendsto (tendsto_add_atTop_nat 1)
  have h := joint_rationalStopped_of_law hε hY hpass
  refine joint_congr_ae h (fun n => ae_of_all _ fun T => ?_)
    (fun n => ae_of_all _ fun T => (rootEntranceMark_eq_rationalEntrance A ε
      (Nat.succ_pos n) T).symm) ?_ ?_
  · change (fun t => (rootPerimeterPath A (n + 1) T t, (aTri : ℝ) *
        stoppedReciprocal _ (rationalEntrance ε (rootPerimeterPath A (n + 1) T)) t)) = N (n + 1) T
    rw [← rootEntranceMark_eq_rationalEntrance A ε (Nat.succ_pos n) T]
  · filter_upwards [hpass, hY.aePath_limit.2] with ω hw hcad
    change (fun t => (Z ω t, (aTri : ℝ) * stoppedReciprocal _ (rationalEntrance ε (Z ω)) t)) =
      (fun t => (Z ω t, (aTri : ℝ) * stoppedReciprocal _ (lowerEntrance ε (Z ω)) t))
    rw [rationalEntrance_eq_of_strictPassage hcad hw]
  · filter_upwards [hpass, hY.aePath_limit.2] with ω hw hcad
    exact rationalEntrance_eq_of_strictPassage hcad hw


/-- The probability estimate in the stopped integral approximation for the root twig. -/
def RootStoppedHeightApproximation : Prop :=
  ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (L : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun p => boltzmann p {T | ∃ t ≤ L, η <
        |rootStoppedHeight A ε p T t - (aTri : ℝ) *
          stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t|})
        atTop (𝓝 0)

/-- At thresholds at least one, both stopped height coordinates and both entrance marks
are zero almost surely. The joint convergence then follows from Proposition 9. -/
theorem tendstoInLawJoint_rootStoppedHeight_of_one_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℝ} (hε : 1 ≤ ε) :
    TendstoInLawJoint atTop boltzmann
      (fun p T t => (rootPerimeterPath A p T t, rootStoppedHeight A ε p T t))
      (rootEntranceMark A ε) μ
      (fun ω t => let g := fun t => cellXTilde (ξ ω) (2 * tTri * t)
        (g t, (aTri : ℝ) * stoppedReciprocal g (lowerEntrance ε g) t))
      (fun ω => lowerEntrance ε (fun t => cellXTilde (ξ ω) (2 * tTri * t))) := by
  let Z := fun ω t => cellXTilde (ξ ω) (2 * tTri * t)
  have he (p : ℕ) : ∀ᵐ T ∂boltzmann p, rootEntranceIndex A ε p T = 0 := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hp
    apply le_antisymm _ bot_le
    unfold rootEntranceIndex entrance
    refine iInf_le_of_le 0 (iInf_le_of_le ?_ (by simp))
    change (T.boundary.length : ℝ) ≤ ε * p
    rw [PeelingD2.length_boundary, hp.2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg p)
  have hl := K11CellEntrance.entrance_cellXTilde_of_one_le hξ hε (2 * tTri)
  apply tendstoInLawJoint_of_nat_add (aePath_rootStoppedHeight hA ε)
    (fun p => ((measurable_rootEntranceIndex hA ε p).div_const _).aemeasurable) 1
  let (n : ℕ) : IsProbabilityMeasure (boltzmann (n + 1)) :=
    boltzmannProbability _ (Nat.succ_pos n)
  have h := ((tendstoInLaw_rootPerimeterPath hA hξ).comp_tendsto
    (tendsto_add_atTop_nat 1)).postcomp
    (g := fun r => (r, (0 : ℝ))) (continuous_id.prodMk continuous_const)
  have h' := TendstoInLawJoint.map_mark h
    (k := fun _ : Unit => (0 : ℝ≥0∞)) continuous_const measurable_const
  refine joint_congr_ae h' (fun p => (he (p + 1)).mono fun T hT => ?_)
    (fun p => (he (p + 1)).mono fun T hT => ?_) (hl.mono fun ω hω => ?_)
    (hl.mono fun ω hω => hω.symm)
  · funext t
    simp [rootStoppedHeight, hT, root_minHeight_zero A T]
  · simp [hT]
  · funext t
    change (Z ω t, 0) = (Z ω t, (aTri : ℝ) * stoppedReciprocal (Z ω) (lowerEntrance ε (Z ω)) t)
    change lowerEntrance ε (Z ω) = 0 at hω
    simp [hω, stoppedReciprocal]

/-- The strict passage input identifies the limiting mark. The stopped height approximation
then allows the height to replace the reciprocal integral by Slutsky's lemma. -/
theorem lemma13_of_stopped_height_approximation (hpass : LimitStrictPassage.{u})
    (herr : RootStoppedHeightApproximation) : Lemma13.{u} := by
  intro A hA Ω _ μ _ ξ hξ ε hε
  change TendstoInLawJoint atTop boltzmann
    (fun p T t => (rootPerimeterPath A p T t, rootStoppedHeight A ε p T t))
    (rootEntranceMark A ε) μ
    (fun ω t => let g := fun t => cellXTilde (ξ ω) (2 * tTri * t)
      (g t, (aTri : ℝ) * stoppedReciprocal g (lowerEntrance ε g) t))
    (fun ω => lowerEntrance ε (fun t => cellXTilde (ξ ω) (2 * tTri * t)))
  by_cases he : ε < 1
  · have hJ := tendstoInLawJoint_rootStoppedIntegral hA hξ hε (hpass Ω μ ξ hξ ε hε he)
    have hmark (p : ℕ) : AEMeasurable (rootEntranceMark A ε p) (boltzmann p) :=
      ((measurable_rootEntranceIndex hA ε p).div_const _).aemeasurable
    apply tendstoInLawJoint_of_nat_add (aePath_rootStoppedHeight hA ε) hmark 1
    let (n : ℕ) : IsProbabilityMeasure (boltzmann (n + 1)) :=
      boltzmannProbability _ (Nat.succ_pos n)
    let e := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph
    have hs := (hJ.comp_tendsto (tendsto_add_atTop_nat 1)).map_mark
      e.continuous e.continuous.measurable
    have hout := hs.slutsky (fun n => aePath_rootStoppedHeight hA ε (n + 1))
      (fun n => hs.aemeasurable_mark n) (fun L η hη => ?_) (fun η hη => ?_)
    · simpa only [e, Homeomorph.symm_apply_apply] using
        hout.map_mark e.symm.continuous e.symm.continuous.measurable
    · convert (herr A hA ε hε he L η hη).comp (tendsto_add_atTop_nat 1) using 2 with n
      congr 1
      ext T
      simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq, lt_max_iff,
        not_lt.mpr hη.le, false_or, abs_sub_comm]
    · simp [not_lt.mpr hη.le]
  · exact tendstoInLawJoint_rootStoppedHeight_of_one_le hA hξ (le_of_not_gt he)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
