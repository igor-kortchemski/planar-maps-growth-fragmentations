/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutEmbedding

/-!
# Law of the canonical post-cut driving family
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellCanonical

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

def assemblePaths (p : DLoc × (NonRoot → DLoc)) (u : Ulam) : DLoc :=
  if h : u = [] then p.1 else p.2 ⟨u, h⟩

private theorem measurable_assemblePaths : Measurable assemblePaths := by
  apply measurable_pi_iff.mpr
  intro u
  by_cases hu : u = []
  · simpa only [assemblePaths, hu, dite_eq_left] using
      (measurable_fst : Measurable (Prod.fst : DLoc × (NonRoot → DLoc) → DLoc))
  · convert (measurable_pi_apply (⟨u, hu⟩ : NonRoot)).comp measurable_snd using 1
    ext p
    simp [assemblePaths, hu]

/-- The restarted canonical family uses the shifted root and the injection selecting the
post-cut daughter subtrees. -/
noncomputable def canonicalRestart (c s : ℝ≥0) (z : PathFamily) : PathFamily :=
  assemblePaths (DLoc.shift s (z []), fun u => z (relabelNonRoot
    (canonicalCutEmbedding R c s (z [])) u).1)

@[simp] theorem canonicalRestart_nil (c s : ℝ≥0) (z : PathFamily) :
    canonicalRestart R c s z [] = DLoc.shift s (z []) := by
  simp [canonicalRestart, assemblePaths]

theorem canonicalRestart_of_ne_nil (c s : ℝ≥0) (z : PathFamily) {u : Ulam} (hu : u ≠ []) :
    canonicalRestart R c s z u = z (relabelWord (canonicalCutEmbedding R c s (z [])) u) := by
  unfold canonicalRestart assemblePaths
  rw [dite_eq_right hu]
  rfl

variable [IsProbabilityMeasure ν] (hν : IsXi (fun p t => p.1 t) ν)

private theorem measurable_shift_fixed (s : ℝ≥0) : Measurable (DLoc.shift s) :=
  DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)

include hν

/-- Centered shifts at deterministic times preserve the driver law on càdlàg paths. -/
theorem map_shift_eq (s : ℝ≥0) : ν.map (DLoc.shift s) = ν := by
  simpa only [Measure.map_id] using CellLaw.Independence.dlocLaw_eq
    (isXi_futurePath hν s) hν (measurable_shift_fixed s) measurable_id
    (ae_of_all _ fun _ _ => rfl) (ae_of_all _ fun _ _ => rfl)

private theorem indepFun_dloc_shift (s : ℝ≥0) :
    IndepFun (fun p : DLoc => p.1 s) (DLoc.shift s) ν := by
  have h := indepFun_eval_futurePath hν s
  rw [IndepFun_iff_Indep] at h ⊢
  convert h using 1
  change MeasurableSpace.comap (DLoc.shift s)
      (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) =
    MeasurableSpace.comap (fun p : DLoc => futurePath p.1 s)
      (⨆ t, MeasurableSpace.comap (Function.eval t) inferInstance)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

omit hν in
private theorem indepFun_root_nonRootPaths :
    IndepFun (fun z : PathFamily => z []) (fun z (u : NonRoot) => z u.1) (productLaw ν) := by
  let A : Set Ulam := {[]}
  let B : Set Ulam := {u | u ≠ []}
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro u hu hv
    exact hv (by simpa only [A, mem_singleton_iff] using hu)
  have hind : iIndepFun (fun u (z : PathFamily) => z u) (productLaw ν) :=
    iIndepFun_infinitePi (P := fun _ : Ulam => ν) (X := fun _ => id) fun _ => measurable_id
  exact (hind.indepFun_set A B hd (fun u => measurable_pi_apply u)).comp
    (measurable_pi_apply ⟨[], by simp [A]⟩) measurable_id

/-- The canonical restart preserves the product law and is independent of the past
root value at the deterministic cut. -/
theorem canonicalRestart_law_indep (hc : 0 < c) (s : ℝ≥0) :
    MeasurePreserving (canonicalRestart R c s) (productLaw ν) (productLaw ν) ∧
      IndepFun (fun z : PathFamily => (z []).1 s) (canonicalRestart R c s) (productLaw ν) := by
  let P := productLaw ν
  let root (z : PathFamily) := z []
  let Y (z : PathFamily) (u : NonRoot) := z u.1
  let σ (p : DLoc) := relabelNonRoot (canonicalCutEmbedding R c s p)
  let Y' (z : PathFamily) (u : NonRoot) := Y z (σ (root z) u)
  let f := DLoc.shift s
  let V (z : PathFamily) := (root z).1 s
  have hroot : Measurable root := measurable_pi_apply []
  have hVm : Measurable V := (DLoc.measurable_eval s).comp hroot
  have hf : Measurable f := measurable_shift_fixed s
  have hY (u : NonRoot) : Measurable fun z => Y z u := measurable_pi_apply u.1
  have hR : Measurable fun p : DLoc × (NonRoot → DLoc) => fun u => p.2 (σ p.1 u) :=
    measurable_canonicalRerank R hc s
  have hmY : Measurable Y := measurable_pi_iff.mpr hY
  have hY'm : Measurable Y' := hR.comp (hroot.prodMk hmY)
  have hind : iIndepFun (fun u (z : PathFamily) => z u) P :=
    iIndepFun_infinitePi (P := fun _ : Ulam => ν) (X := fun _ => id) fun _ => measurable_id
  have hn := hind.precomp (g := (Subtype.val : NonRoot → Ulam)) Subtype.val_injective
  have hl (u v : NonRoot) : P.map (fun z => Y z u) = P.map (fun z => Y z v) :=
    (Measure.infinitePi_map_eval (fun _ : Ulam => ν) u.1).trans
      (Measure.infinitePi_map_eval (fun _ : Ulam => ν) v.1).symm
  have hrootY : IndepFun root Y P := indepFun_root_nonRootPaths
  have hY'law : P.map Y' = P.map Y := map_random_embedding hroot hY hrootY hn hl σ hR
  have hrootY' : IndepFun root Y' P := indepFun_random_embedding hroot hY hrootY hn hl σ hR
  have hrootlaw : P.map root = ν := Measure.infinitePi_map_eval (fun _ : Ulam => ν) []
  have hflaw : P.map (fun z => f (root z)) = P.map root := by
    rw [← Function.comp_def, ← Measure.map_map hf hroot, hrootlaw, map_shift_eq hν]
  have hmF : Measurable fun z => f (root z) := hf.comp hroot
  have hpair := (hrootY'.comp hf measurable_id).map_prod_eq_prod_map_map
    hmF.aemeasurable hY'm.aemeasurable
  have hpairlaw : P.map (fun z => (f (root z), Y' z)) = P.map (fun z => (root z, Y z)) := by
    rw [hpair, hY'law, hflaw, hrootY.map_prod_eq_prod_map_map hroot.aemeasurable
      (measurable_pi_iff.mpr hY).aemeasurable]
  have hI : IndepFun V (fun z => (f (root z), Y' z)) P := by
    have hVroot : IndepFun (fun z => (V z, root z)) Y P :=
      hrootY.comp ((DLoc.measurable_eval s).prodMk measurable_id) measurable_id
    have hVf : IndepFun V (fun z => f (root z)) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hmF.aemeasurable]
      let e (p : DLoc) := p.1 s
      have he : Measurable e := DLoc.measurable_eval s
      change P.map ((fun p => (e p, f p)) ∘ root) =
        (P.map (e ∘ root)).prod (P.map (f ∘ root))
      rw [← Measure.map_map (he.prodMk hf) hroot, ← Measure.map_map he hroot,
        ← Measure.map_map hf hroot, hrootlaw]
      exact (indepFun_dloc_shift hν s).map_prod_eq_prod_map_map he.aemeasurable hf.aemeasurable
    exact indepFun_future_random_embedding hVm hroot hf hY hVroot hVf hn hl σ hR
      (hpair.trans (congrArg (fun m => (P.map fun z => f (root z)).prod m) hY'law))
  refine ⟨⟨measurable_assemblePaths.comp (hmF.prodMk hY'm), ?_⟩,
    hI.comp measurable_id measurable_assemblePaths⟩
  change P.map (assemblePaths ∘ (fun z => (f (root z), Y' z))) = P
  rw [← Measure.map_map measurable_assemblePaths (hmF.prodMk hY'm), hpairlaw,
    Measure.map_map measurable_assemblePaths (hroot.prodMk hmY)]
  have hid : assemblePaths ∘ (fun z => (root z, Y z)) = id := by
    funext z u
    by_cases hu : u = []
    · subst u
      simp [assemblePaths, root]
    · simp [assemblePaths, Y, hu]
  rw [hid, Measure.map_id]

end PlanarMapsGrowthFragmentations.TailAtomless
