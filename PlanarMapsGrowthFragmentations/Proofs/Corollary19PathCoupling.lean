/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Coupling

/-!
# Joint representations of paths, marks, and their original samples
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- A joint path-and-mark limit gives a coupling over the original limit space, retaining a
measure-preserving discrete sample at every index. The discrete samples may be lifted through
standard Borel representatives. -/
theorem exists_coupledPaths_over_limit {E M Ω : Type*} {D C : ℕ → Type*}
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (C n)]
    [∀ n, StandardBorelSpace (C n)] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : ∀ n, Measure (D n)}
    [∀ n, IsProbabilityMeasure (ν n)] {ρ : ∀ n, Measure (C n)}
    [∀ n, IsProbabilityMeasure (ρ n)] {read : ∀ n, C n → D n}
    (hread : ∀ n, MeasurePreserving (read n) (ρ n) (ν n))
    {Y : ∀ n, D n → ℝ≥0 → E} {S : ∀ n, D n → M} {Z : Ω → ℝ≥0 → E} {R : Ω → M}
    (h : TendstoInLawJoint atTop ν Y S μ Z R) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ T : ∀ n, unitInterval × Ω → D n,
      (∀ n, MeasurePreserving (T n) P (ν n)) ∧
      ∀ᵐ w ∂P, J1Tendsto (fun n => Y n (T n w)) (Z w.2) ∧
        Tendsto (fun n => S n (T n w)) atTop (𝓝 (R w.2)) := by
  let W := CadlagPath E × M
  have hd (n : ℕ) : AEMeasurable (pairPath (Y n) (S n) ∘ read n) (ρ n) :=
    ((h.aePath n).aemeasurable_pairPath (h.aemeasurable_mark n)).comp_quasiMeasurePreserving
      (hread n).quasiMeasurePreserving
  let x (n : ℕ) : C n → W := (hd n).mk _
  have hx (n : ℕ) : Measurable (x n) := (hd n).measurable_mk
  have hz : AEMeasurable (pairPath Z R) μ :=
    h.aePath_limit.aemeasurable_pairPath h.aemeasurable_mark_limit
  let z : Ω → W := hz.mk _
  let J (n : ℕ) : ProbabilityMeasure (C n × W) :=
    ProbabilityMeasure.map ⟨ρ n, inferInstance⟩ (fun w => (w, x n w))
  have hmJ (n : ℕ) : Measurable (fun c : C n => (c, x n c)) :=
    measurable_id.prodMk (hx n)
  have hJ (n : ℕ) : (J n).map Prod.snd = jointLaw (ν n) (Y n) (S n) := by
    apply Subtype.ext
    change ((ρ n).map (fun c => (c, x n c))).map Prod.snd =
      (ν n).map (pairPath (Y n) (S n))
    rw [Measure.map_map measurable_snd (hmJ n)]
    change (ρ n).map (x n) = _
    have hm : AEMeasurable (pairPath (Y n) (S n)) ((ρ n).map (read n)) := by
      rw [(hread n).map_eq]
      exact (h.aePath n).aemeasurable_pairPath (h.aemeasurable_mark n)
    rw [Measure.map_congr (hd n).ae_eq_mk.symm,
      ← AEMeasurable.map_map_of_aemeasurable hm (hread n).aemeasurable, (hread n).map_eq]
  have hZ : ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) z =
      jointLaw μ Z R := by
    apply Subtype.ext
    exact Measure.map_congr hz.ae_eq_mk.symm
  obtain ⟨K, X, hK, hX, hKX, hconv⟩ := exists_coupling_over_limit (μ := μ) J z hz.measurable_mk
    (by simpa only [hJ, hZ] using h.tendsto_jointLaw)
  let P := (volume : Measure unitInterval).prod μ
  have hKlaw (n : ℕ) : MeasurePreserving (K n) P (ρ n) := by
    refine ⟨hK n, ?_⟩
    have hh := congrArg (Measure.map Prod.fst) (hKX n)
    rw [Measure.map_map measurable_fst ((hK n).prodMk (hX n)),
      show (J n : Measure _) = (ρ n).map (fun c => (c, x n c)) from rfl,
      Measure.map_map measurable_fst (hmJ n)] at hh
    change (P.map (K n)) = (ρ n).map id at hh
    rwa [Measure.map_id] at hh
  have hXX (n : ℕ) : ∀ᵐ w ∂P, X n w = x n (K n w) := by
    have hs : MeasurableSet {w : C n × W | w.2 = x n w.1} :=
      measurableSet_eq_fun measurable_snd ((hx n).comp measurable_fst)
    apply (ae_map_iff ((hK n).prodMk (hX n)).aemeasurable hs).mp
    rw [hKX n, show (J n : Measure _) = (ρ n).map (fun c => (c, x n c)) from rfl]
    exact (ae_map_iff (hmJ n).aemeasurable hs).mpr
      (ae_of_all _ fun _ => rfl)
  let T (n : ℕ) := read n ∘ K n
  have hT (n : ℕ) : MeasurePreserving (T n) P (ν n) := (hread n).comp (hKlaw n)
  have he (n : ℕ) : ∀ᵐ w ∂P, (⇑(X n w).1, (X n w).2) = (Y n (T n w), S n (T n w)) := by
    filter_upwards [hXX n, (hKlaw n).quasiMeasurePreserving.ae (hd n).ae_eq_mk,
      (hT n).quasiMeasurePreserving.ae (h.aePath n).ofFun_ae_eq] with w h₁ h₂ h₃
    change (pairPath (Y n) (S n) (T n w)) = x n (K n w) at h₂
    rw [h₁, ← h₂]
    exact Prod.ext h₃ rfl
  have hfst : MeasurePreserving (Prod.snd : unitInterval × Ω → Ω) P μ := measurePreserving_snd
  refine ⟨T, hT, ?_⟩
  filter_upwards [hconv, ae_all_iff.mpr he, hfst.quasiMeasurePreserving.ae hz.ae_eq_mk,
    hfst.quasiMeasurePreserving.ae h.aePath_limit.ofFun_ae_eq] with w hw hew hzw hz'
  change pairPath Z R w.2 = z w.2 at hzw
  rw [← hzw] at hw
  have hpath := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp ((continuous_fst.tendsto _).comp hw)
  have hpath_eq : (fun n => ⇑(X n w).1) = fun n => Y n (T n w) :=
    funext fun n => congrArg Prod.fst (hew n)
  change J1Tendsto (fun n => ⇑(X n w).1) (CadlagPath.ofFun (Z w.2)) at hpath
  rw [hpath_eq] at hpath
  change J1Tendsto (fun n => Y n (T n w)) (CadlagPath.ofFun (Z w.2)) at hpath
  rw [hz'] at hpath
  refine ⟨hpath, ?_⟩
  have hmarks := (continuous_snd.tendsto _).comp hw
  exact hmarks.congr fun n => congrArg Prod.snd (hew n)

end PlanarMapsGrowthFragmentations.Corollary19Node
