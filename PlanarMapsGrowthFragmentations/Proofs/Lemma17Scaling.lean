/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDistinctAges
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitTransport

/-!
# Lemma 17 from ranked-mark matching
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

open Lemma17Node

universe u

namespace Lemma17Node

open CellLaw.Measurable LampertiPath

private theorem markedDriving_from_rows (A : PeelingAlgorithm) (hA : A.IsLayers)
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {W : ℕ → X → ℕ → ℕ × ℕ}
    (hW : ∀ m, MeasurePreserving (W m) P (markedCareerLaw A m)) :
    IsMarkedDriving (fun ω : Ulam → X => fun u m => W m (ω u))
      (Measure.infinitePi fun _ : Ulam => P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u m k
    exact (measurable_pi_apply k).comp ((hW m).measurable.comp (measurable_pi_apply u))
  · exact iIndepFun_infinitePi (fun _ => Measurable.of_eval fun m => (hW m).measurable)
  · intro u m n x y hx
    let B := {w : ℕ → ℕ × ℕ | (∀ i ≤ n, (w i).1 = x i) ∧ ∀ i < n, (w i).2 = y i}
    have hB : MeasurableSet B := by
      rw [show B = (⋂ i : ℕ, ⋂ _ : i ≤ n, {w | (w i).1 = x i}) ∩
          ⋂ i : ℕ, ⋂ _ : i < n, {w | (w i).2 = y i} by
        ext w
        simp [B]]
      exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (measurable_pi_apply i).fst measurable_const).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          measurableSet_eq_fun (measurable_pi_apply i).snd measurable_const)
    let Q := Measure.infinitePi fun _ : Ulam => P
    have hu := (hW m).comp (measurePreserving_eval_infinitePi (fun _ : Ulam => P) u)
    change Q ((W m ∘ Function.eval u) ⁻¹' B) = _
    rw [hu.measure_preimage hB.nullMeasurableSet]
    exact markedCareerLaw_prefix A hA m n x y hx

set_option maxHeartbeats 1000000 in
/-- The finite-family age scaling limit, conditional on ranked-mark matching. -/
theorem tendstoInLawFamily_mapAgeTwig_of_rankMatching (hmatch : MarkedRankMatching)
    (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) :
    TendstoInLawFamily atTop mapWithClocksLaw (mapAgeTwig A) (fun _ _ _ => ()) μ
      (fun ω => cell (3 / 2) (2 * tTri) (ξ ω)) (fun _ _ => ()) := by
  let c : ℝ≥0 := 2 * tTri
  have hc : 0 < c := by
    have hπ : 0 < NNReal.pi := NNReal.pi_pos
    unfold c tTri
    positivity
  have hγ : (0 : ℝ) < 3 / 2 := by norm_num
  let _ : Nonempty (CadlagPath ℝ) := ⟨⟨fun _ => 0, IsCadlag.const⟩⟩
  obtain ⟨ν, hν⟩ := exists_cadlag_driver_law
  obtain ⟨R, hRξ, hR, hRe⟩ := exists_regular_single_driver hν hγ
  let _ (m : ℕ) := markedCareerLaw_isProbability A m
  obtain ⟨P, hP, hproj, W, hW, hconv⟩ :=
    exists_input_driver_coupling (tendstoInLaw_floorCareer A hA hRξ)
  let _ := hP
  let X := unitInterval × CadlagPath ℝ
  let P₀ : Measure (Ulam → X) := Measure.infinitePi fun _ : Ulam => P
  let Q₀ : Measure (Ulam → ℕ → ℝ) := Measure.infinitePi fun _ : Ulam => twigGapLaw
  let Λ := (Ulam → X) × (Ulam → ℕ → ℝ)
  let M : Measure Λ := P₀.prod Q₀
  let Fst (ω : Λ) := ω.1
  let Snd (ω : Λ) := ω.2
  have hfst : MeasurePreserving Fst M P₀ := measurePreserving_fst
  have hsnd : MeasurePreserving Snd M Q₀ := measurePreserving_snd
  let seed (ω : Ulam → X) : MarkedSeedSpace := fun u m => W m (ω u)
  have hseed : IsMarkedDriving seed P₀ := markedDriving_from_rows A hA hW
  let Q (ω : Λ) (u : Ulam) := (ω.1 u, ω.2 u)
  have hQ : MeasurePreserving Q M (Measure.infinitePi fun _ : Ulam => P.prod twigGapLaw) :=
    measurePreserving_zip P twigGapLaw
  have hQr (u : Ulam) : MeasurePreserving (fun ω => Q ω u) M (P.prod twigGapLaw) :=
    (measurePreserving_eval_infinitePi (fun _ : Ulam => P.prod twigGapLaw) u).comp hQ
  have hQi : iIndepFun (fun u ω => Q ω u) M := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hQr u).measurable)).mpr
    simp_rw [(hQr _).map_eq]
    exact hQ.map_eq
  let K (z : X × (ℕ → ℝ)) (m : ℕ) : HoldingCareer := (W m z.1, z.2)
  have hK : Measurable K :=
    Measurable.of_eval fun m => ((hW m).measurable.comp measurable_fst).prodMk measurable_snd
  let U (ω : Λ) (u : Ulam) := K (Q ω u)
  have hUm (u : Ulam) : Measurable (fun ω => U ω u) := hK.comp (hQr u).measurable
  have hUi : iIndepFun (fun u ω => U ω u) M := hQi.comp (fun _ => K) (fun _ => hK)
  have hU (u : Ulam) (m : ℕ) :
      MeasurePreserving (fun ω => U ω u m) M (poissonCareerLaw A m) :=
    ((hW m).prod (MeasurePreserving.id twigGapLaw)).comp (hQr u)
  let φ (ω : Λ) (u : Ulam) : CadlagPath ℝ := (ω.1 u).2
  have hφ (u : Ulam) : MeasurePreserving (fun ω => φ ω u) M ν :=
    hproj.comp ((measurePreserving_eval_infinitePi (fun _ : Ulam => P) u).comp hfst)
  let y (ω : Λ) (u : Ulam) := R (φ ω u)
  have hyξ (u : Ulam) : IsXi (fun ω => y ω u) M := isXi_comp_measurePreserving (hφ u) hRξ
  have hyreg (ω : Λ) : RegularCellDrivers (3 / 2) (y ω) :=
    regularCellDrivers_rows hR (φ ω)
  have hreg (ω : Λ) (u : Ulam) : CellPathRegularity (cell (3 / 2) c (y ω) u) :=
    cell_has_regular_path hc (hyreg ω) u
  have hy (u : Ulam) (t : ℝ≥0) : Measurable (fun ω => y ω u t) :=
    (hRξ.measurable t).comp (hφ u).measurable
  have hunit (u : Ulam) : ∀ᵐ ω ∂M, J1Tendsto (fun m => poissonCareer m (U ω u m))
      (fun t => cellXTilde (y ω u) (2 * tTri * t)) := by
    have hr := (measurePreserving_eval_infinitePi (fun _ : Ulam => P) u).comp hfst
    have he := (measurePreserving_eval_infinitePi (fun _ : Ulam => twigGapLaw) u).comp hsnd
    filter_upwards [hr.quasiMeasurePreserving.ae hconv,
      he.quasiMeasurePreserving.ae twigArrival_strongLaw] with ω hl hg
    exact poissonCareer_j1_of_floorCareer hg.1 hg.2 hl
  have hcad (ω : Λ) (u : Ulam) : IsCadlag (fun t => cellXTilde (y ω u) (2 * tTri * t)) :=
    isCadlag_comp_monotone
      (isCadlag_lamperti ((hyreg ω).cadlag u) ((hyreg ω).decay u))
      (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_right h _)
  have hφi : iIndepFun (fun u ω => φ ω u) M := by
    change iIndepFun (fun u ω => (Q ω u).1.2) M
    exact hQi.comp (fun _ (z : X × (ℕ → ℝ)) => z.1.2) (fun _ => measurable_fst.snd)
  have hdis : ∀ᵐ ω ∂M, ∀ u v t, drop (cell (3 / 2) c (y ω) u) t ≠ 0 →
      drop (cell (3 / 2) c (y ω) v) t ≠ 0 → u = v :=
    ae_no_common_drop_of_rows (fun u => (hφ u).measurable) hφi hRξ.measurable hγ hc hR hyξ
  let Y (p : ℕ) (ω : Λ) :=
    coupledPoissonCell (rowMarks (U ω)) (rowGaps (U ω)) p
  let V (ω : Λ) := cell (3 / 2) c (y ω)
  have hYm (p : ℕ) (u : Ulam) (t : ℝ≥0) : Measurable (fun ω => Y p ω u t) :=
    measurable_coupledPoissonCell hUm p u t
  have hgap (u : Ulam) : ∀ᵐ ω ∂M, (∀ k, 0 < ω.2 u k) ∧
      Tendsto (twigArrival (ω.2 u)) atTop atTop :=
    let hu := (measurePreserving_eval_infinitePi (fun _ : Ulam => twigGapLaw) u).comp hsnd
    hu.quasiMeasurePreserving.ae twigGapLaw_ae_good
  have hYcad (p : ℕ) (u : Ulam) : ∀ᵐ ω ∂M, IsCadlag (Y p ω u) := by
    filter_upwards [hgap u] with ω hg
    rw [show Y p ω u = poissonCareer p (markedCell p (seed ω.1) u, ω.2 u) from rfl]
    exact isCadlag_poissonCareer_of_good _ hg.1 hg.2
  have hVlaw : μ.map (fun ω => cell (3 / 2) c (ξ ω)) = M.map V := by
    obtain ⟨Z, hZ, hZe⟩ := exists_cadlag_driver_array hξ hν
    let C₀ := Measure.infinitePi fun _ : Ulam => (ν : Measure (CadlagPath ℝ))
    let g (z : Ulam → CadlagPath ℝ) := cell (3 / 2) c (fun u => R (z u))
    have hg : Measurable g := by
      apply Measurable.of_eval
      intro u
      apply Measurable.of_eval
      intro t
      have hgm (u : Ulam) (t : ℝ≥0) :
          Measurable (fun z : Ulam → CadlagPath ℝ => R (z u) t) :=
        (hRξ.measurable t).comp (measurable_pi_apply u)
      have hh := measurable_cell (fun z u => (hR (z u)).cadlag u) hgm hc
        (fun z => regularCellDrivers_rows hR z) u
      exact hh.comp (measurable_id.prodMk measurable_const)
    have hφarray : MeasurePreserving φ M C₀ := by
      let g' (z : Ulam → X) (u : Ulam) := (z u).2
      have hg' : Measurable g' := Measurable.of_eval fun u =>
        measurable_snd.comp (measurable_pi_apply u)
      refine ⟨hg'.comp hfst.measurable, ?_⟩
      change M.map (g' ∘ Fst) = C₀
      rw [← Measure.map_map hg' hfst.measurable, hfst.map_eq]
      change P₀.map (fun z u => Prod.snd (z u)) = C₀
      rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
      exact congrArg Measure.infinitePi (funext fun _ => hproj.map_eq)
    have hRZ (u : Ulam) : ∀ᵐ ω ∂μ, R (Z ω u) = (Z ω u : ℝ≥0 → ℝ) := by
      have huv := (measurePreserving_eval_infinitePi
        (fun _ : Ulam => (ν : Measure (CadlagPath ℝ))) u).comp hZ
      exact huv.quasiMeasurePreserving.ae hRe
    have hZg : (fun ω => cell (3 / 2) c (ξ ω)) =ᵐ[μ] g ∘ Z := by
      filter_upwards [hZe, ae_all_iff.2 hRZ] with ω he hr
      exact congrArg (cell (3 / 2) c) (funext fun u => (hr u).trans (he u) |>.symm)
    change μ.map (fun ω => cell (3 / 2) c (ξ ω)) = M.map (g ∘ φ)
    rw [Measure.map_congr hZg, ← Measure.map_map hg hZ.measurable, hZ.map_eq,
      ← Measure.map_map hg hφarray.measurable, hφarray.map_eq]
  have hYlaw (p : ℕ) (hp : 1 ≤ p) : (mapWithClocksLaw p).map (mapAgeTwig A p) = M.map (Y p) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let flat (e : Ulam → ℕ → ℝ) (i : Ulam × ℕ) := e i.1 i.2
    have hflat : MeasurePreserving flat Q₀ (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1) :=
      ⟨(MeasurableEquiv.curry Ulam ℕ ℝ).symm.measurable, Measure.infinitePi_map_curry_symm _⟩
    let f (z : (Ulam → X) × (Ulam × ℕ → ℝ)) (u : Ulam) :=
      poissonCareer p (markedCell p (seed z.1) u, fun k => z.2 (u, k))
    have hf : Measurable f := by
      have hsm : Measurable seed := Measurable.of_eval fun u => Measurable.of_eval fun m =>
        (hW m).measurable.comp (measurable_pi_apply u)
      apply Measurable.of_eval
      intro u
      apply Measurable.of_eval
      intro t
      have hmark : Measurable (fun z : (Ulam → X) × (Ulam × ℕ → ℝ) =>
          markedCell p (seed z.1) u) :=
        (measurable_markedCell p u).comp (hsm.comp measurable_fst)
      have hgap : Measurable (fun z : (Ulam → X) × (Ulam × ℕ → ℝ) =>
          fun k => z.2 (u, k)) := Measurable.of_eval fun k =>
        (measurable_pi_apply (u, k)).comp measurable_snd
      exact (measurable_poissonCareer p).comp ((hmark.prodMk hgap).prodMk measurable_const)
    have hG := (MeasurePreserving.id P₀).prod hflat
    have hmap := mapAgeTwig_driven_law A hA P₀ seed hseed p hp
    change (mapWithClocksLaw p).map (mapAgeTwig A p) = M.map (f ∘ Prod.map id flat)
    rw [← Measure.map_map hf hG.measurable, hG.map_eq]
    exact hmap
  intro F
  let r (z : Ulam → ℝ≥0 → ℝ) (t : ℝ≥0) (u : F) := z u t
  have hr : Measurable r := Measurable.of_eval fun t => Measurable.of_eval fun u =>
    (measurable_pi_apply t).comp (measurable_pi_apply (u : Ulam))
  have hAY (p : ℕ) : AEPath M (fun ω => r (Y p ω)) := by
    refine ⟨fun t => (Measurable.of_eval fun (u : F) => hYm p u t).aemeasurable, ?_⟩
    filter_upwards [ae_all_iff.2 fun u : F => hYcad p u] with ω hω
    exact isCadlag_pi_paths hω
  have hAV : AEPath M (fun ω => r (V ω)) := by
    refine ⟨fun t => (Measurable.of_eval fun (u : F) => ?_).aemeasurable,
      ae_of_all _ fun ω => isCadlag_pi_paths fun u : F => (hreg ω u).2.1⟩
    exact (measurable_cell (fun ω => (hyreg ω).cadlag) hy hc hyreg u).comp
      (measurable_id.prodMk measurable_const)
  have hAZ : AEPath μ (fun ω => r (cell (3 / 2) c (ξ ω))) := by
    refine ⟨fun t => aemeasurable_pi_iff.mpr fun u : F =>
      CellLaw.Driving.aemeasurable_cell_apply hξ hγ hc u t, ?_⟩
    filter_upwards [CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hw
    exact isCadlag_pi_paths fun u : F => (hw u).2.1
  have hL : TendstoInLawJoint atTop (fun _ => M) (fun p ω => r (Y p ω))
      (fun _ _ (_ : F) => ()) M (fun ω => r (V ω)) (fun _ _ => ()) := by
    apply tendstoInLawJoint_of_subseq_ae hAY (fun _ => aemeasurable_const) hAV aemeasurable_const
    intro ns hns
    let p (n : ℕ) := ns (n + 1)
    have hp (n : ℕ) : 0 < p n := bot_le.trans_lt (hns (Nat.zero_lt_succ n))
    have hpt : Tendsto p atTop atTop := hns.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    obtain ⟨s, hs, hlim⟩ := finite_coupledPoissonCell_subseq hmatch A hA hUm hUi hU
      (ae_of_all _ hreg) (ae_of_all _ hcad) (ae_all_iff.2 hunit) F p hp hpt
    refine ⟨fun n => s n + 1, fun _ _ h => Nat.succ_lt_succ (hs h), ?_⟩
    filter_upwards [hlim, hdis] with ω hw hd
    exact ⟨j1Tendsto_finset_of_no_common_jump hw (fun u _ => (hreg ω u).2.1)
      (fun u _ v _ t hu hv => hd u v t hu hv), tendsto_const_nhds⟩
  refine tendstoInLawJoint_transfer_path_laws (fun _ : F => ()) hL
    (fun p => aePath_mapAgeTwig A hA p F) hAZ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
    have hm : AEMeasurable (mapAgeTwig A p) (mapWithClocksLaw p) :=
      aemeasurable_pi_iff.mpr fun u => (aePath_mapAgeTwig_coord A hA p u).aemeasurable
    have hm' : Measurable (Y p) := Measurable.of_eval fun u => Measurable.of_eval fun t => hYm p u t
    change (mapWithClocksLaw p).map (r ∘ mapAgeTwig A p) = M.map (r ∘ Y p)
    rw [← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hm,
      ← Measure.map_map hr hm', hYlaw p hp]
  · have hm : AEMeasurable (fun ω => cell (3 / 2) c (ξ ω)) μ := by
      apply aemeasurable_pi_iff.mpr
      intro u
      apply AEPath.aemeasurable
      refine ⟨CellLaw.Driving.aemeasurable_cell_apply hξ hγ hc u, ?_⟩
      exact (CellMoments.ae_cellPathRegularity μ hξ hγ hc).mono fun _ hw => (hw u).2.1
    have hm' : Measurable V := by
      refine Measurable.of_eval fun u => Measurable.of_eval fun t => ?_
      exact (measurable_cell (fun ω => (hyreg ω).cadlag) hy hc hyreg u).comp
        (measurable_id.prodMk measurable_const)
    change μ.map (r ∘ fun ω => cell (3 / 2) c (ξ ω)) = M.map (r ∘ V)
    rw [← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hm,
      ← Measure.map_map hr hm', hVlaw]

end Lemma17Node

/-- Lemma 17, conditional only on the deterministic ranked-mark matching input. -/
theorem lemma17_of_rankMatching (hmatch : MarkedRankMatching) : Lemma17.{u} := by
  intro A hA
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ D hD p hp F n w
    exact marked_twig_finite_dimensional_law A hA μ D hD p hp F n w
  · intro Ω _ μ _ ξ hξ
    exact tendstoInLawFamily_mapAgeTwig_of_rankMatching hmatch A hA hξ

end PlanarMapsGrowthFragmentations
