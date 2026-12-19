/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessInputs
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessIndependence
public import PlanarMapsGrowthFragmentations.Limit.CellLawGenerations
public import PlanarMapsGrowthFragmentations.Limit.XiPathLaw
public import PlanarMapsGrowthFragmentations.Limit.XiDrift
public import SelfSimilarMarkovChains.Bridges.LevyLaw
public import PlanarMapsGrowthFragmentations.Paths.LawBorel

/-!
# Restarted drivers for Lemma B5.1

The deterministic positive cut times and the shifted Lévy driver used to restart the ancestor.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open SelfSimilarMarkovChains BGW.Skorokhod
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.TailAtomless

/-- The sequence of deterministic positive cut times `1 / (n + 1)`. -/
noncomputable def cutTime (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹

/-- Every term of `cutTime` is strictly positive. -/
theorem cutTime_pos (n : ℕ) : 0 < cutTime n := by
  exact inv_pos_of_pos (by positivity)

/-- A driving path restarted after deterministic Lévy time `s`. -/
def futurePath (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 → ℝ :=
  fun t => y (s + t) - y s

/-- Restarting an `IsXi` driver at a deterministic time again gives an `IsXi` driver. -/
theorem isXi_futurePath {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (s : ℝ≥0) :
    IsXi (fun ω => futurePath (ξ ω) s) μ where
  measurable t := (hξ.measurable (s + t)).sub (hξ.measurable s)
  cadlag := by
    filter_upwards [hξ.cadlag] with ω hω
    have hshift : IsCadlag (fun t => ξ ω (s + t)) := isCadlag_comp_monotone hω
      (continuous_const.add continuous_id) (fun _ _ h => add_le_add_right h s)
    exact hshift.sub IsCadlag.const
  zero := by simp [futurePath]
  indep := by
    intro n t ht
    have hmono : Monotone (fun i => s + t i) := fun _ _ h => add_le_add_right (ht h) s
    have h := hξ.indep n (fun i => s + t i) hmono
    convert h using 1
    ext i ω
    simp only [futurePath]
    abel
  laplace a b hab q hq := by
    have h := hξ.laplace (s + a) (s + b) (add_le_add_right hab s) q hq
    simpa only [futurePath, sub_sub_sub_cancel_right, NNReal.coe_add,
      add_sub_add_left_eq_sub] using h

/-- The value at a deterministic time is independent of the whole restarted path. -/
theorem indepFun_eval_futurePath {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (s : ℝ≥0) :
    IndepFun (fun ω => ξ ω s) (fun ω => futurePath (ξ ω) s) μ := by
  obtain ⟨Z, hv, hZ⟩ := Xi.exists_isLevy_modification hξ
  have hpast : Measurable[pathFiltration Z hZ.measurable s] (Z s) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le le_rfl le_rfl))
  have hcomap : MeasurableSpace.comap
      (fun (ω : Ω) (t : ℝ≥0) => Z (s + t) ω - Z s ω) inferInstance =
      MeasurableSpace.comap (fun ω => DLoc.shift s (levyPath hZ 0 ω)) inferInstance := by
    change MeasurableSpace.comap (fun (ω : Ω) (t : ℝ≥0) => Z (s + t) ω - Z s ω)
        (⨆ t, MeasurableSpace.comap (Function.eval t) inferInstance) =
      MeasurableSpace.comap (fun ω => DLoc.shift s (levyPath hZ 0 ω))
        (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance)
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
    apply iSup_congr
    intro t
    congr 1
    funext ω
    change Z (s + t) ω - Z s ω = Z (s + t) ω + 0 - (Z s ω + 0)
    ring
  have hindZ : IndepFun (Z s) (fun ω t => Z (s + t) ω - Z s ω) μ := by
    rw [IndepFun_iff_Indep, hcomap]
    exact indep_of_indep_of_le_left (hZ.map_shift s).2 hpast.comap_le
  apply hindZ.congr
  · filter_upwards [hv] with ω hω
    exact hω s
  · filter_upwards [hv] with ω hω
    funext t
    rw [futurePath, hω, hω]

/-- The restarted driver has the same path law as the original driver. -/
theorem pathLaw_futurePath {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (s : ℝ≥0) :
    μ.map (fun ω => futurePath (ξ ω) s) = μ.map ξ :=
  Xi.pathLaw_eq (isXi_futurePath hξ s) hξ

/-- The subtype of non-root Ulam words. -/
abbrev NonRoot : Type := {u : Ulam // u ≠ []}

private theorem measurable_driver {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (u : Ulam) :
    Measurable (fun ω => ξ ω u) := measurable_pi_iff.2 (hξ.isXi u).measurable

/-- The whole root path is independent of the tuple of all non-root drivers. -/
theorem indepFun_root_nonRootDrivers {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) :
    IndepFun (fun ω => ξ ω []) (fun ω (u : NonRoot) => ξ ω u.1) μ := by
  let A : Set Ulam := {[]}
  let B : Set Ulam := {u | u ≠ []}
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro u hu hv
    have hu' : u = [] := by simpa only [A, mem_singleton_iff] using hu
    exact hv hu'
  have h := hξ.indep.indepFun_set A B hd (measurable_driver hξ)
  let root : A := ⟨[], by simp [A]⟩
  have hl : Measurable fun f : A → (ℝ≥0 → ℝ) => f root := measurable_pi_apply root
  have hr : Measurable fun f : B → (ℝ≥0 → ℝ) => fun u : B => f u :=
    measurable_pi_iff.2 fun u => measurable_pi_apply u
  exact h.comp hl hr

/-- The past value and future root path are jointly independent of all non-root drivers. -/
theorem indepFun_past_future_nonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) :
    IndepFun (fun ω => (ξ ω [] s, futurePath (ξ ω []) s))
      (fun ω (u : NonRoot) => ξ ω u.1) μ := by
  have hfuture : Measurable fun y : ℝ≥0 → ℝ => futurePath y s :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  have hmap : Measurable fun y : ℝ≥0 → ℝ => (y s, futurePath y s) :=
    (measurable_pi_apply s).prodMk hfuture
  exact (indepFun_root_nonRootDrivers hξ).comp hmap measurable_id

/-- The non-root drivers are mutually independent. -/
theorem iIndepFun_nonRootDrivers {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) :
    iIndepFun (fun (u : NonRoot) ω => ξ ω u.1) μ :=
  hξ.indep.precomp Subtype.val_injective

/-- Every non-root driver has the common driver path law. -/
theorem nonRootDriver_pathLaw {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (u v : NonRoot) : μ.map (fun ω => ξ ω u.1) = μ.map (fun ω => ξ ω v.1) :=
  Xi.pathLaw_eq (hξ.isXi u.1) (hξ.isXi v.1)


/-- The past value and the whole root path are jointly independent of all non-root drivers. -/
theorem indepFun_eval_root_nonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) :
    IndepFun (fun ω => (ξ ω [] s, ξ ω []))
      (fun ω (u : NonRoot) => ξ ω u.1) μ := by
  have hmap : Measurable fun y : ℝ≥0 → ℝ => (y s, y) :=
    (measurable_pi_apply s).prodMk measurable_id
  exact (indepFun_root_nonRootDrivers hξ).comp hmap measurable_id

/-- Non-root drivers after reindexing by a injection of the original root path. -/
def restartNonRootDrivers {Ω : Type u} (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) : Ω → NonRoot → (ℝ≥0 → ℝ) :=
  fun ω u => ξ ω (σ (ξ ω []) u).1

/-- The root path and its past value remain independent of the reranked non-root tuple. -/
theorem indepFun_eval_root_restartNonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    IndepFun (fun ω => (ξ ω [] s, ξ ω [])) (restartNonRootDrivers σ ξ) μ := by
  exact indepFun_random_embedding_of_pair (measurable_driver hξ [])
    ((hξ.isXi []).measurable s) (fun u => measurable_driver hξ u.1)
    (indepFun_eval_root_nonRootDrivers hξ s) (iIndepFun_nonRootDrivers hξ)
    (nonRootDriver_pathLaw hξ) σ hσ

/-- The reranked non-root tuple has its original joint law. -/
theorem map_restartNonRootDrivers {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    μ.map (restartNonRootDrivers σ ξ) = μ.map (fun ω (u : NonRoot) => ξ ω u.1) := by
  exact map_random_embedding (measurable_driver hξ [])
    (fun u => measurable_driver hξ u.1) (indepFun_root_nonRootDrivers hξ)
    (iIndepFun_nonRootDrivers hξ) (nonRootDriver_pathLaw hξ) σ hσ

/-- The future root is independent of the reranked non-root tuple. -/
theorem indepFun_futurePath_restartNonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    IndepFun (fun ω => futurePath (ξ ω []) s) (restartNonRootDrivers σ ξ) μ := by
  have hfuture : Measurable fun y : ℝ≥0 → ℝ => futurePath y s :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  exact (indepFun_eval_root_restartNonRootDrivers hξ s σ hσ).comp
    (hfuture.comp measurable_snd) measurable_id

/-- The future root and reranked non-root tuple have the original root/non-root joint law. -/
theorem map_futurePath_restartNonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    μ.map (fun ω => (futurePath (ξ ω []) s, restartNonRootDrivers σ ξ ω)) =
      μ.map (fun ω => (ξ ω [], fun u : NonRoot => ξ ω u.1)) := by
  have hfuture : Measurable fun y : ℝ≥0 → ℝ => futurePath y s :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  have hmRestart : Measurable (restartNonRootDrivers σ ξ) :=
    hσ.comp ((measurable_driver hξ []).prodMk
      (measurable_pi_iff.2 fun u => measurable_driver hξ u.1))
  have hroot : IdentDistrib (fun ω => futurePath (ξ ω []) s) (fun ω => ξ ω []) μ μ :=
    ⟨(hfuture.comp (measurable_driver hξ [])).aemeasurable,
      (measurable_driver hξ []).aemeasurable, pathLaw_futurePath (hξ.isXi []) s⟩
  have hnon : IdentDistrib (restartNonRootDrivers σ ξ)
      (fun ω (u : NonRoot) => ξ ω u.1) μ μ :=
    ⟨hmRestart.aemeasurable,
      (measurable_pi_iff.2 fun u : NonRoot => measurable_driver hξ u.1).aemeasurable,
      map_restartNonRootDrivers hξ σ hσ⟩
  exact (hroot.prodMk hnon (indepFun_futurePath_restartNonRootDrivers hξ s σ hσ)
    (indepFun_root_nonRootDrivers hξ)).map_eq

/-- Assemble a root path and a non-root tuple into a full driving system. -/
def assembleDrivers (root : ℝ≥0 → ℝ) (nonroot : NonRoot → (ℝ≥0 → ℝ)) :
    Ulam → ℝ≥0 → ℝ := fun u => if h : u = [] then root else nonroot ⟨u, h⟩

/-- The full system with a restarted root and reranked non-root drivers. -/
def restartDrivers {Ω : Type u} (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) : Ω → Ulam → ℝ≥0 → ℝ :=
  fun ω => assembleDrivers (futurePath (ξ ω []) s) (restartNonRootDrivers σ ξ ω)

private theorem measurable_assembleDrivers :
    Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      assembleDrivers p.1 p.2 := by
  apply measurable_pi_iff.2
  intro u
  by_cases hu : u = []
  · subst u
    simpa [assembleDrivers] using measurable_fst
  · convert ((measurable_pi_apply (⟨u, hu⟩ : NonRoot) :
      Measurable fun f : NonRoot → (ℝ≥0 → ℝ) => f ⟨u, hu⟩).comp measurable_snd) using 1
    ext p
    simp [assembleDrivers, hu]

/-- The restarted full driving system has the original joint driver law. -/
theorem map_restartDrivers {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    μ.map (restartDrivers s σ ξ) = μ.map ξ := by
  have hmap := map_futurePath_restartNonRootDrivers hξ s σ hσ
  have hcomp := congrArg (fun m => m.map fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
    assembleDrivers p.1 p.2) hmap
  have hfuture : Measurable fun ω => futurePath (ξ ω []) s := by
    apply measurable_pi_iff.2
    intro t
    exact ((hξ.isXi []).measurable (s + t)).sub ((hξ.isXi []).measurable s)
  have hmRestart : Measurable (restartNonRootDrivers σ ξ) :=
    hσ.comp ((measurable_driver hξ []).prodMk
      (measurable_pi_iff.2 fun u => measurable_driver hξ u.1))
  have hmOld : Measurable (fun ω (u : NonRoot) => ξ ω u.1) :=
    measurable_pi_iff.2 fun u => measurable_driver hξ u.1
  rw [Measure.map_map measurable_assembleDrivers (hfuture.prodMk hmRestart),
    Measure.map_map measurable_assembleDrivers ((measurable_driver hξ []).prodMk hmOld)] at hcomp
  have horiginal : (fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      assembleDrivers p.1 p.2) ∘ (fun ω => (ξ ω [], fun u : NonRoot => ξ ω u.1)) = ξ := by
    funext ω u
    by_cases hu : u = []
    · subst u
      simp [assembleDrivers]
    · simp [assembleDrivers, hu]
  rw [horiginal] at hcomp
  exact hcomp


/-- The past value is independent of the joint future-root and reranked non-root system. -/
theorem indepFun_eval_futurePath_restartNonRootDrivers {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) (s : ℝ≥0) (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u)) :
    IndepFun (fun ω => ξ ω [] s)
      (fun ω => (futurePath (ξ ω []) s, restartNonRootDrivers σ ξ ω)) μ := by
  change IndepFun (fun ω => ξ ω [] s)
    (fun ω => (futurePath (ξ ω []) s, fun u : NonRoot => ξ ω (σ (ξ ω []) u).1)) μ
  have hf : Measurable fun y : ℝ≥0 → ℝ => futurePath y s :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  have hmRestart : Measurable (restartNonRootDrivers σ ξ) :=
    hσ.comp ((measurable_driver hξ []).prodMk
      (measurable_pi_iff.2 fun u => measurable_driver hξ u.1))
  have hG := (indepFun_futurePath_restartNonRootDrivers hξ s σ hσ).map_prod_eq_prod_map_map
    ((hf.comp (measurable_driver hξ [])).aemeasurable) hmRestart.aemeasurable
  rw [map_restartNonRootDrivers hξ σ hσ] at hG
  exact indepFun_future_random_embedding (μ := μ)
    (Y := fun ω (u : NonRoot) => ξ ω u.1) (σ := σ)
    (f := fun y : ℝ≥0 → ℝ => futurePath y s)
    ((hξ.isXi []).measurable s) (measurable_driver hξ []) hf
    (fun u => measurable_driver hξ u.1) (indepFun_eval_root_nonRootDrivers hξ s)
    (indepFun_eval_futurePath (hξ.isXi []) s) (iIndepFun_nonRootDrivers hξ)
    (nonRootDriver_pathLaw hξ) hσ hG

/-- Every measurable functional of the future/restarted joint system is independent of the past. -/
theorem indepFun_eval_comp_futurePath_restartNonRootDrivers {Ω : Type u} {E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) (s : ℝ≥0)
    (σ : (ℝ≥0 → ℝ) → NonRoot ↪ NonRoot)
    (hσ : Measurable fun p : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) =>
      fun u => p.2 (σ p.1 u))
    (F : (ℝ≥0 → ℝ) × (NonRoot → (ℝ≥0 → ℝ)) → E) (hF : Measurable F) :
    IndepFun (fun ω => ξ ω [] s)
      (fun ω => F (futurePath (ξ ω []) s, restartNonRootDrivers σ ξ ω)) μ := by
  exact (indepFun_eval_futurePath_restartNonRootDrivers hξ s σ hσ).comp measurable_id hF


end PlanarMapsGrowthFragmentations.TailAtomless
