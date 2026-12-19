/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import PlanarMapsGrowthFragmentations.Layers.TwigClockProfile
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18RootInput
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Ranks
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Sampling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Measurable
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18PeelingMesh
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitArrayLaw
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDistinctAges
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGenealogy
public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Occupation
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18LiveSampling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19LiveCoupling

/-!
# Finite families of relative-height paths and birth heights
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open CellLaw.Measurable CellLaw.Driving Lemma17Node Proposition12Node
open Twigs LampertiPath K4InverseSampling

universe u

/-- The normalized size of a twig at a relative height. -/
noncomputable def relativePath (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation) (u : Ulam)
    (t : ℝ≥0) : ℝ :=
  (A.relativeSize T u ⌊√(p : ℝ) * (t : ℝ)⌋₊ : ℝ) / p

/-- The normalized distance from a daughter's initial cycle to its mother's initial cycle. -/
noncomputable def birthMark (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation) (u : Ulam) :
    ℝ≥0∞ :=
  (A.birthHeight T u : ℝ≥0∞) / ENNReal.ofReal √(p : ℝ)

/-- The speed of the height-indexed cell systems in Corollary 18 is positive. -/
theorem heightSpeed_pos : 0 < 2 * tTri / aTri := by
  apply div_pos peelingSpeed_pos
  unfold aTri
  positivity

private theorem relativePath_eq (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation) (u : Ulam) :
    relativePath A p T u =
      fun t => (A.relativeSize T u ⌊NNReal.sqrt (p : ℝ≥0) * t⌋₊ : ℝ) / p := by
  funext t
  unfold relativePath
  have hc : ((NNReal.sqrt (p : ℝ≥0) * t : ℝ≥0) : ℝ) = √(p : ℝ) * (t : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]
  rw [← hc]
  rfl

private theorem relativePath_isCadlag (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation)
    (F : Finset Ulam) : IsCadlag (fun t (u : F) => relativePath A p T u t) := by
  apply isCadlag_pi_paths
  intro u
  rw [relativePath_eq]
  exact isCadlag_relativeSize T u p (NNReal.sqrt p)

private theorem aePath_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (F : Finset Ulam) :
    AEPath μ (fun ω t (u : F) => cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t) := by
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨fun t => AEMeasurable.of_eval fun u =>
    aemeasurable_cell_apply hξ hγ heightSpeed_pos u t, ?_⟩
  filter_upwards [ae_regularCellDrivers hξ hγ] with ω hw
  exact isCadlag_pi_paths fun u => (cell_has_regular_path heightSpeed_pos hw u).2.1

/-- The height-indexed cell paths from independent driving rows almost surely have
distinct jump ages across labels. -/
theorem ae_no_common_heightDrops {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) :
    ∀ᵐ ω ∂μ, ∀ u v t, drop (cell (1 / 2) (2 * tTri / aTri) (ξ ω) u) t ≠ 0 →
      drop (cell (1 / 2) (2 * tTri / aTri) (ξ ω) v) t ≠ 0 → u = v := by
  let _ : Nonempty (CadlagPath ℝ) := ⟨⟨fun _ => 0, IsCadlag.const⟩⟩
  obtain ⟨ν, hν⟩ := exists_cadlag_driver_law
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨R, hRξ, hR, hRe⟩ := exists_regular_single_driver hν hγ
  obtain ⟨Q, hQ, hQξ⟩ := exists_cadlag_driver_array hξ hν
  have hQr (u : Ulam) : MeasurePreserving (fun ω => Q ω u) μ ν :=
    (measurePreserving_eval_infinitePi (fun _ : Ulam => (ν : Measure (CadlagPath ℝ))) u).comp hQ
  have hQm (u : Ulam) : Measurable (fun ω => Q ω u) := (hQr u).measurable
  have hQi : iIndepFun (fun u ω => Q ω u) μ := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hQm).mpr
    simp_rw [(hQr _).map_eq]
    exact hQ.map_eq
  have hRrows (u : Ulam) := isXi_comp_measurePreserving (hQr u) hRξ
  have h := ae_no_common_drop_of_rows hQm hQi hRξ.measurable hγ heightSpeed_pos hR hRrows
  have he (u : Ulam) : ∀ᵐ ω ∂μ, R (Q ω u) = (Q ω u : ℝ≥0 → ℝ) :=
    (hQr u).quasiMeasurePreserving.ae hRe
  filter_upwards [h, hQξ, ae_all_iff.2 he] with ω hw hq hr
  have heq : (fun u => R (Q ω u)) = ξ ω := funext fun u => (hr u).trans (hq u)
  rwa [heq] at hw

/-- A coupled subsequence with convergent coordinates and no simultaneous limit jumps
gives the joint path and birth-mark law for a finite set of labels. -/
theorem tendstoInLaw_relativeFamily_of_coupled_subseq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (A : PeelingAlgorithm) (F : Finset Ulam)
    (hCouple : ∀ p : ℕ → ℕ, StrictMono p →
      ∃ (m : ℕ → ℕ) (_ : StrictMono m)
        (T : ℕ → (unitInterval × Ω) → Triangulation),
        let P := (volume : Measure unitInterval).prod μ
        (∀ n, MeasurePreserving (T n) P (boltzmann (p (m n)))) ∧
        ∀ᵐ w ∂P,
          (∀ u ∈ F, J1Tendsto
            (fun n => relativePath A (p (m n)) (T n w) u)
            (cell (1 / 2) (2 * tTri / aTri) (ξ w.2) u)) ∧
          (∀ u ∈ F, Tendsto (fun n => birthMark A (p (m n)) (T n w) u)
            atTop (𝓝 (birthAge (1 / 2) (2 * tTri / aTri) (ξ w.2) u)))) :
    TendstoInLawJoint atTop boltzmann (fun p T t (u : F) => relativePath A p T u t)
      (fun p T (u : F) => birthMark A p T u) μ
      (fun ω t (u : F) => cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t)
      (fun ω (u : F) => birthAge (1 / 2) (2 * tTri / aTri) (ξ ω) u) := by
  let Y (p : ℕ) (T : Triangulation) (t : ℝ≥0) (u : F) := relativePath A p T u t
  let S (p : ℕ) (T : Triangulation) (u : F) := birthMark A p T u
  let Z (ω : Ω) (t : ℝ≥0) (u : F) := cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t
  let R (ω : Ω) (u : F) := birthAge (1 / 2) (2 * tTri / aTri) (ξ ω) u
  have hYP (p : ℕ) : AEPath (boltzmann p) (Y p) := ⟨
    fun t => AEMeasurable.of_eval fun u =>
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
        (aemeasurable_relativeSize A p u ⌊√(p : ℝ) * (t : ℝ)⌋₊)).div_const (p : ℝ),
    ae_of_all _ fun T => relativePath_isCadlag A p T F⟩
  have hSP (p : ℕ) : AEMeasurable (S p) (boltzmann p) :=
    AEMeasurable.of_eval fun u => aemeasurable_boltzmann_of_iso p fun T U h => by
      obtain ⟨e⟩ := Counting.iso_mapIso h
      unfold S birthMark
      rw [birthHeight_map e A u]
  have hZ : AEPath μ Z := aePath_limit hξ F
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : AEMeasurable R μ :=
    AEMeasurable.of_eval fun u => aemeasurable_birthAge hξ hγ heightSpeed_pos u
  apply tendstoInLawJoint_of_subseq hYP hSP hZ hR
  intro p hp
  obtain ⟨m, hm, T, hT, hconv⟩ := hCouple p hp
  refine ⟨m, hm, ?_⟩
  let P := (volume : Measure unitInterval).prod μ
  have hW : MeasurePreserving (Prod.snd : unitInterval × Ω → Ω) P μ := measurePreserving_snd
  have hY' (n : ℕ) : AEPath P (fun w => Y (p (m n)) (T n w)) := by
    refine ⟨fun t => ((hYP (p (m n))).1 t).comp_quasiMeasurePreserving
      (hT n).quasiMeasurePreserving, ae_of_all _ fun w => relativePath_isCadlag A _ (T n w) F⟩
  have hS' (n : ℕ) : AEMeasurable (fun w => S (p (m n)) (T n w)) P :=
    (hSP (p (m n))).comp_quasiMeasurePreserving (hT n).quasiMeasurePreserving
  have hZ' : AEPath P (fun w : unitInterval × Ω => Z w.2) := ⟨
    fun t => (hZ.1 t).comp_quasiMeasurePreserving hW.quasiMeasurePreserving,
    hW.quasiMeasurePreserving.ae hZ.2⟩
  have hR' : AEMeasurable (fun w : unitInterval × Ω => R w.2) P :=
    hR.comp_quasiMeasurePreserving hW.quasiMeasurePreserving
  have hcoupled := tendstoInLawJoint_of_ae_tendsto hY' hS' hZ' hR' (by
    filter_upwards [hconv, hW.quasiMeasurePreserving.ae (ae_regularCellDrivers hξ hγ),
      hW.quasiMeasurePreserving.ae (ae_no_common_heightDrops hξ)] with w hw hreg hd
    exact ⟨j1Tendsto_finset_of_no_common_jump hw.1
      (fun u _ => (cell_has_regular_path heightSpeed_pos hreg u).2.1)
        (fun u _ v _ t => hd u v t),
      tendsto_pi_nhds.mpr fun u => hw.2 u u.2⟩)
  refine ⟨fun n => ⟨(hYP _).1, hSP _⟩, ⟨hZ.1, hR⟩,
    fun n => (hYP _).2, hZ.2, ?_⟩
  intro Φ hΦ hb hc
  have hsrc (n : ℕ) :
      (∫ w, Φ (Y (p (m n)) (T n w), S (p (m n)) (T n w)) ∂P) =
        ∫ T, Φ (Y (p (m n)) T, S (p (m n)) T) ∂boltzmann (p (m n)) := by
    have hh := hΦ.comp_aemeasurable ((hYP (p (m n))).aemeasurable.prodMk (hSP (p (m n))))
    have hi := hh.aestronglyMeasurable
    rw [← (hT n).map_eq] at hi ⊢
    exact (integral_map (hT n).measurable.aemeasurable hi).symm
  have hdst : (∫ w, Φ (Z w.2, R w.2) ∂P) = ∫ ω, Φ (Z ω, R ω) ∂μ := by
    have hh := (hΦ.comp_aemeasurable (hZ.aemeasurable.prodMk hR)).aestronglyMeasurable
    rw [← hW.map_eq] at hh ⊢
    exact (integral_map hW.measurable.aemeasurable hh).symm
  simpa only [hsrc, hdst] using hcoupled.2.2.2.2 Φ hΦ hb hc

/-- The peeling-age coupling, stopped clock approximation, and inverse sampling give
joint convergence of relative paths and birth marks for every finite family. -/
theorem tendstoInLaw_relativeFamily {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (A : PeelingAlgorithm) (hA : A.IsLayers) (F : Finset Ulam) :
    TendstoInLawJoint atTop boltzmann (fun p T t (u : F) => relativePath A p T u t)
      (fun p T (u : F) => birthMark A p T u) μ
      (fun ω t (u : F) => cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t)
      (fun ω (u : F) => birthAge (1 / 2) (2 * tTri / aTri) (ξ ω) u) := by
  classical
  apply tendstoInLaw_relativeFamily_of_coupled_subseq hξ A F
  intro p hp
  let G := F.biUnion fun u => u.tails.toFinset
  have hG (u v : Ulam) (hu : u ∈ F) (hv : v <:+ u) : v ∈ G :=
    Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr hv)⟩
  let p' n := p (n + 1)
  have hp' (n : ℕ) : 0 < p' n := (Nat.zero_le (p n)).trans_lt (hp (Nat.lt_succ_self _))
  have hsuc : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ_lt_succ h
  have htop : Tendsto p' atTop atTop := (hp.comp hsuc).tendsto_atTop
  obtain ⟨r, hr, T, hT, hconv⟩ :=
    Corollary19Node.exists_coupledBoltzmann_live_clocks_and_matched hA
      twigStoppedHeightApproximation hξ G p' hp' htop
  let m n := r n + 1
  have hm : StrictMono m := hsuc.comp hr
  let q n := p (m n)
  have hq (n : ℕ) : 0 < q n := hp' (r n)
  have hqtop := htop.comp hr.tendsto_atTop
  have hra (n : ℕ) : (twigRate (q n) : ℝ) = (q n : ℝ) ^ (3 / 2 : ℝ) :=
    twigRate_eq (Nat.succ_le_of_lt (hq n))
  have ha : Tendsto (fun n => twigRate (q n)) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simp_rw [hra]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hqtop)
  have hh : Tendsto (fun n => NNReal.sqrt (q n)) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simp_rw [Real.coe_sqrt, NNReal.coe_natCast]
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hqtop)
  let P := (volume : Measure unitInterval).prod μ
  have hW : MeasurePreserving (Prod.snd : unitInterval × Ω → Ω) P μ := measurePreserving_snd
  have hreg := hW.quasiMeasurePreserving.ae
    (ae_regularCellDrivers hξ (by norm_num : (0 : ℝ) < 3 / 2))
  have hreg' := hW.quasiMeasurePreserving.ae
    (ae_regularCellDrivers hξ (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨m, hm, T, hT, ?_⟩
  filter_upwards [hconv, hreg, hreg'] with w hw hreg hreg'
  let y := ξ w.2
  have hsamp (u : Ulam) (hu : u ∈ G) :
      J1Tendsto (fun n => relativePath A (q n) (T n w) u)
        (cell (1 / 2) (2 * tTri / aTri) y u) ∧
        ∀ j, Tendsto (fun n => birthMark A (q n) (T n w) (j :: u)) atTop
          (𝓝 (birthAge (1 / 2) (2 * tTri / aTri) y (j :: u))) := by
    let x := cell (3 / 2) (2 * tTri) y u
    obtain ⟨hj, htail, z, hz, hx, habs, hmatch⟩ := hw u hu
    change x = LampertiPath.scaled (3 / 2) (y u) z (2 * tTri) at hx
    have hR := cell_has_regular_path peelingSpeed_pos hreg u
    obtain ⟨z', hz', hx', hpath, hbirth⟩ := cell_heightClock_matches hreg hreg' u
    have heqz : z' = z := by
      apply NNReal.coe_injective
      have h := congrFun (hx'.symm.trans hx) 0
      change scaled (3 / 2) (y u) z' (2 * tTri) 0 = scaled (3 / 2) (y u) z (2 * tTri) 0 at h
      have hzero : lamperti (3 / 2) (y u) 0 = 1 :=
        LampertiPath.lamperti_zero (hreg.cadlag u) (hreg.zero u)
      simpa only [scaled, mul_zero, hzero, mul_one] using h
    subst z'
    have hsmall : SmallBeforeAbsorption (twigLifetime z (y u)) x := by
      rw [hx]
      exact smallBeforeAbsorption_twigScaled hz (hreg.cadlag u) (hreg.decay u)
    have hpos (V : ℝ≥0) (hV : V ∈ beforeAbsorption (twigLifetime z (y u))) :
        ∃ d > 0, ∀ t ≤ V, d ≤ x t := by
      rw [hx]
      exact scaled_twig_posLowerBound hz (hreg.cadlag u) hV
    have hstay := smallAfterEntrance_of_liveJ1 (fun n => twigRate_pos (q n))
      hj hpos hsmall htail
    have hclock := tendstoUniformlyOn_relative_of_absolute hA (fun n => T n w) u hq hqtop hj
      hpos habs
    obtain ⟨R, _, _, hzero, _⟩ := hR.2.2.2.1
    have htimes (j : ℕ) : ∃ s, IsRankedJump x j s :=
      exists_isRankedJump hR.2.1 hzero hR.2.2.2.2.2 j
    choose s hs using htimes
    have hmatch' (j : ℕ) : ∃ k : ℕ → ℕ,
        (∀ᶠ n in atTop, BornAt A (T n w) u j (k n)) ∧
        Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (q n)) atTop (𝓝 (s j)) := by
      obtain ⟨k, hk, -, ht⟩ := hmatch j (s j) (hs j)
      exact ⟨k, hk, ht⟩
    choose k hkB hkT using hmatch'
    let b := twigLimitHeight z (y u)
    let ζ := twigLifetime z (y u)
    let B : ℝ≥0∞ := sSup ((fun t => (b t : ℝ≥0∞)) '' beforeAbsorption ζ)
    have hB : IsClockEndpoint ζ B b := isLUB_sSup _
    have hlive (j : ℕ) : 0 < s j ∧ s j ∈ beforeAbsorption ζ :=
      rankedJump_in_live_scaled hz (hreg.cadlag u) hR hx (hs j)
    have hb0 : b 0 = 0 := by
      have hzero : lampertiHeight (y u) 0 = 0 := lampertiHeight_zero (hreg.cadlag u)
      simp only [b, twigLimitHeight, zero_div, hzero, mul_zero]
    obtain ⟨hpath', hmarks⟩ := tendsto_relativeSize_and_birthHeight hA (fun n => T n w) u
      (p := q) (x := x) (ζ := ζ) (b := b) (B := B) (s := s) (k := fun n j => k j n)
      ha hh hR.2.1 (by simpa only [mapCareers] using hj) hclock
      (continuousOn_twigLimitHeight hz (hreg.cadlag u)) hb0
      (strictMonoOn_twigLimitHeight hz (hreg.cadlag u)) hB hstay (fun _ => hsmall)
      (fun j : ℕ => j) hlive
      (by simpa only [Nat.cast_add, Nat.cast_one] using hkT) hkB
    have hpath₀ : inverseClockPath ζ b x = cell (1 / 2) (2 * tTri / aTri) y u := hpath
    rw [hpath₀] at hpath'
    constructor
    · simpa only [relativePath_eq] using hpath'
    · intro j
      have ht : birthAge (3 / 2) (2 * tTri) y (j :: u) = (s j : ℝ≥0∞) :=
        jumpTime_of_isRankedJump hR.2.1 hzero (hs j)
      have hbj := hbirth j
      rw [ht, ENNReal.toNNReal_coe] at hbj
      rw [hbj]
      simpa only [birthMark, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_natCast]
        using tendsto_pi_nhds.mp hmarks j
  refine ⟨fun u hu => (hsamp u (hG u u hu List.suffix_rfl)).1, ?_⟩
  intro u hu
  cases u with
  | nil => simp [birthMark, PeelingAlgorithm.birthHeight, birthAge]
  | cons j u =>
    exact (hsamp u (hG (j :: u) u hu (List.suffix_cons j u))).2 j

/-- Corollary 18 follows by taking every finite family in the definition of the law. -/
theorem corollary18_of_chronological : Corollary18.{u} := by
  intro A hA Ω _ μ _ ξ hξ F
  exact tendstoInLaw_relativeFamily hξ A hA F

end PlanarMapsGrowthFragmentations.Corollary18Node
