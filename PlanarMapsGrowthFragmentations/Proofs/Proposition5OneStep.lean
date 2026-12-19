/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition5Potential
public import PlanarMapsGrowthFragmentations.Counting.RootStepProbability
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteGeometry
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport

/-!
# One peeling step for the expected inner volume

The measurable truncations in this file are canonical on the finite maps of a fixed perimeter. The
root decomposition identifies their one-step laws with the corresponding observables of the
fillings.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition5OneStep

open PeelingD2 WithHoles RootStep Counting BoltzmannProbability Triangulation

/-- Finite maps of perimeter `p` and inner volume `n`. -/
noncomputable def finiteLevel (p n : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}

private lemma finiteLevel_eq_iUnion (p n : ℕ) :
    finiteLevel p n = ⋃ x : {x : Census p // x.1 = n}, isoClass x.val.rep := by
  ext T
  constructor
  · rintro ⟨hfin, hp, hn⟩
    obtain ⟨x, hx⟩ := Census.exists_rep T hfin hp
    obtain ⟨e⟩ := iso_mapIso hx
    have hxn : x.1 = n := x.spec.2.2.symm.trans (e.innerVertices.trans hn)
    exact Set.mem_iUnion.mpr ⟨⟨x, hxn⟩, hx⟩
  · intro hT
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hT
    obtain ⟨e⟩ := iso_mapIso hx
    let : Finite x.val.rep.Dart := x.val.spec.1
    have hs := x.val.spec
    exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans hs.2.1,
      e.innerVertices.symm.trans (hs.2.2.trans x.property)⟩

/-- Finite volume levels are measurable. -/
theorem measurableSet_finiteLevel (p n : ℕ) : MeasurableSet (finiteLevel p n) := by
  rw [finiteLevel_eq_iUnion]
  exact MeasurableSet.iUnion fun x => measurableSet_isoClass _ x.val.spec.1

/-- The canonical inner-volume observable on maps of a fixed perimeter. -/
noncomputable def canonicalInner (p : ℕ) (T : Triangulation) : ℕ :=
  if Finite T.Dart ∧ T.perimeter = p then T.innerVertices else 0

/-- The canonical truncation of the inner volume. -/
noncomputable def truncatedInner (p N : ℕ) (T : Triangulation) : ℕ := min (canonicalInner p T) N

private lemma preimage_canonicalInner (p n : ℕ) :
    canonicalInner p ⁻¹' {n} =
      (if n = 0 then {T : Triangulation | ¬ (Finite T.Dart ∧ T.perimeter = p)} else ∅) ∪
        finiteLevel p n := by
  ext T
  constructor
  · intro hT
    by_cases hfin : Finite T.Dart ∧ T.perimeter = p
    · exact Set.mem_union_right _ ⟨hfin.1, hfin.2, by simpa [canonicalInner, hfin] using hT⟩
    · apply Set.mem_union_left
      have hn : n = 0 := by simpa [canonicalInner, hfin] using hT.symm
      simp only [hn, ↓reduceIte, mem_ofPred_eq]
      exact hfin
  · intro hT
    rcases hT with hbad | hgood
    · by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, mem_ofPred_eq] at hbad
        simp [canonicalInner, hbad, hn]
      · simp [hn] at hbad
    · simp [canonicalInner, hgood.1, hgood.2.1, hgood.2.2]

/-- The canonical inner-volume observable is measurable. -/
theorem measurable_canonicalInner (p : ℕ) : Measurable (canonicalInner p) := by
  apply measurable_to_countable'
  intro n
  rw [preimage_canonicalInner]
  apply MeasurableSet.union
  · split_ifs
    · exact (BoltzmannProbability.measurableSet_finite_perimeter p).compl
    · exact MeasurableSet.empty
  · exact measurableSet_finiteLevel p n

/-- Every truncation is measurable. -/
theorem measurable_truncatedInner (p N : ℕ) : Measurable (truncatedInner p N) := by
  unfold truncatedInner
  exact (measurable_canonicalInner p).min measurable_const

private lemma canonicalInner_ae (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, canonicalInner p T = T.innerVertices := by
  filter_upwards [ae_finite_perimeter p] with T hT
  simp [canonicalInner, hT.1, hT.2]

private lemma truncatedInner_ae (p N : ℕ) :
    ∀ᵐ T ∂boltzmann p, truncatedInner p N T = min T.innerVertices N := by
  filter_upwards [canonicalInner_ae p] with T hT
  simp [truncatedInner, hT]

private lemma root_getElem_zero (T : Triangulation) : T.boundary[0]? = some T.root := by
  rw [boundary_eq_root_cons]
  rfl

lemma growsAt_zero_iff {U t : Triangulation} : GrowsAt 0 U t ↔ GrowsTo U t := by
  unfold GrowsAt GrowsTo
  simp only [root_getElem_zero, Option.some.injEq]
  constructor
  · rintro ⟨d, rfl, he, h⟩; exact ⟨he, h⟩
  · rintro ⟨he, h⟩; exact ⟨U.root, rfl, he, h⟩

lemma splitsAt_zero_iff {U s t : Triangulation} {j : ℕ} :
    SplitsAt 0 U j s t ↔ SplitsTo U j s t := by
  unfold SplitsAt SplitsTo
  simp only [root_getElem_zero, Option.some.injEq]
  constructor
  · rintro ⟨d, rfl, he, h⟩; exact ⟨he, h⟩
  · rintro ⟨he, h⟩; exact ⟨U.root, rfl, he, h⟩

private lemma peeled_reachable (U : Triangulation) :
    ((start U.toRootedMap).peel U.root).Reachable :=
  WithHoles.Reachable.peel _ _ WithHoles.Reachable.start
    ⟨U.boundary, (by change U.boundary ∈ [U.boundary]; simp), root_mem_boundary U⟩

private lemma peeled_inner_grow {U : Triangulation}
    (he : event U.root (after U.root U.boundary) = .grow) :
    ((start U.toRootedMap).peel U.root).innerVertices = 1 := by
  have h := innerVertices_peel (WithHoles.Reachable.start (T := U.toRootedMap))
    (by change U.boundary ∈ [U.boundary]; simp) (root_mem_boundary U)
  rw [he, Proposition3Finite.innerVertices_start] at h
  simpa using h



/-- Growth adds exactly one inner vertex to its filling. -/
theorem innerVertices_growsTo {U t : Triangulation} (hU : Finite U.Dart) (h : GrowsTo U t) :
   
    U.innerVertices = t.innerVertices + 1 := by
  let : Finite U.Dart := hU
  obtain ⟨he, c, hc, hfill⟩ := h
  obtain ⟨R, hR⟩ := PeelingD2.reachableRegions U _ (peeled_reachable U)
  have hvalid := valid_of_reachable (peeled_reachable U)
  have hts : List.Forall₂ U.IsFilling ((start U.toRootedMap).peel U.root).holes [t] := by
    rw [hc]
    exact .cons hfill .nil
  have hvol := innerVertices_eq_add_sum_fillings hR hvalid hts
  rw [peeled_inner_grow he] at hvol
  simpa [Nat.add_comm] using hvol

/-- Splitting has the sum of the inner volumes of its two ordered fillings. -/
theorem innerVertices_splitsTo {U s t : Triangulation} {j : ℕ} (hU : Finite U.Dart)
    (h : SplitsTo U j s t) :
    U.innerVertices = s.innerVertices + t.innerVertices := by
  let : Finite U.Dart := hU
  obtain ⟨he, c₁, c₂, hc, hfill₁, hfill₂⟩ := h
  obtain ⟨R, hR⟩ := PeelingD2.reachableRegions U _ (peeled_reachable U)
  have hvalid := valid_of_reachable (peeled_reachable U)
  have hts : List.Forall₂ U.IsFilling ((start U.toRootedMap).peel U.root).holes [s, t] := by
    rw [hc]
    exact .cons hfill₁ (.cons hfill₂ .nil)
  have hvol := innerVertices_eq_add_sum_fillings hR hvalid hts
  have hpeel := innerVertices_peel (WithHoles.Reachable.start (T := U.toRootedMap))
    (by change U.boundary ∈ [U.boundary]; simp) (root_mem_boundary U)
  rw [he, Proposition3Finite.innerVertices_start] at hpeel
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpeel
  rw [hpeel] at hvol
  simpa using hvol

/-- A closing root event has zero inner volume. -/
theorem innerVertices_of_close {U : Triangulation}
    (he : event U.root (after U.root U.boundary) = .close) : U.innerVertices = 0 := by
  have hi := iso_singleEdge_of_external U ((event_close_iff_external U (root_mem_boundary U)).mp he)
    ((boundary_mem U.perimeter_pos U.root).mp (root_mem_boundary U))
  obtain ⟨e⟩ := iso_mapIso hi
  exact e.innerVertices.trans singleEdge_innerVertices

/-- The filling relation at index zero preserves inner volume after a unit shift. -/
theorem innerVertices_growsAt_zero {U t : Triangulation} (hU : Finite U.Dart)
    (h : GrowsAt 0 U t) :
    U.innerVertices = t.innerVertices + 1 :=
  innerVertices_growsTo hU (growsAt_zero_iff.mp h)

/-- The split relation at index zero adds the two inner volumes. -/
theorem innerVertices_splitsAt_zero {U s t : Triangulation} {j : ℕ} (hU : Finite U.Dart)
    (h : SplitsAt 0 U j s t) : U.innerVertices = s.innerVertices + t.innerVertices :=
  innerVertices_splitsTo hU (splitsAt_zero_iff.mp h)


private lemma growsTo_unique {U t t' : Triangulation} (h : GrowsTo U t) (h' : GrowsTo U t') :
    t.Iso t' := by
  obtain ⟨_, c, hc, hfill⟩ := h
  obtain ⟨_, d, hd, hfill'⟩ := h'
  rw [hc] at hd
  obtain rfl := (List.cons.inj hd).1
  exact (isFilling_iff_iso hfill).mp hfill'

private lemma splitsTo_unique {U s t s' t' : Triangulation} {j : ℕ}
    (h : SplitsTo U j s t) (h' : SplitsTo U j s' t') : s.Iso s' ∧ t.Iso t' := by
  obtain ⟨_, c, d, hcd, hc, hd⟩ := h
  obtain ⟨_, c', d', hcd', hc', hd'⟩ := h'
  rw [hcd] at hcd'
  obtain ⟨rfl, he⟩ := List.cons.inj hcd'
  obtain rfl := (List.cons.inj he).1
  exact ⟨(isFilling_iff_iso hc).mp hc', (isFilling_iff_iso hd).mp hd'⟩

private lemma specs_growsTo {U t : Triangulation} (hU : Finite U.Dart) (h : GrowsTo U t) :
    Finite t.Dart ∧ t.perimeter = U.perimeter + 1 := by
  let : Finite U.Dart := hU
  obtain ⟨s, fs, ds, hp, hps, hn, hi⟩ := decompose_grow U h.1
  have hcan : GrowsTo U s := growsTo_of_iso_insert hp hi
  obtain ⟨e⟩ := iso_mapIso (growsTo_unique h hcan)
  let : Finite s.Dart := Finite.of_fintype _
  exact ⟨Finite.of_equiv _ e.darts.symm, e.perimeter.trans hps⟩

private lemma specs_splitsTo {U s t : Triangulation} {j : ℕ} (hU : Finite U.Dart)
    (h : SplitsTo U j s t) : Finite s.Dart ∧ Finite t.Dart ∧
      s.perimeter = j + 1 ∧ t.perimeter = U.perimeter - j := by
  let : Finite U.Dart := hU
  obtain ⟨s', t', fs, ft, ds, dt, hps, hpt, hn, hi⟩ := decompose_split U h.1
  have hcan : SplitsTo U (s'.perimeter - 1) s' t' := splitsTo_of_iso_split hi
  have he : event U.root (after U.root U.boundary) = .split (s'.perimeter - 1) := hcan.1
  rw [h.1] at he
  obtain rfl := Event.split.inj he
  obtain ⟨hs, ht⟩ := splitsTo_unique h hcan
  obtain ⟨es⟩ := iso_mapIso hs
  obtain ⟨et⟩ := iso_mapIso ht
  let : Finite s'.Dart := Finite.of_fintype _
  let : Finite t'.Dart := Finite.of_fintype _
  exact ⟨Finite.of_equiv _ es.darts.symm, Finite.of_equiv _ et.darts.symm,
    es.perimeter.trans hps, et.perimeter.trans hpt⟩

/-- The truncation after a growth step, seen on the enlarged filling. -/
noncomputable def shiftedTruncated (p N : ℕ) (T : Triangulation) : ℕ :=
  min (canonicalInner p T + 1) N

lemma measurable_shiftedTruncated (p N : ℕ) : Measurable (shiftedTruncated p N) := by
  unfold shiftedTruncated
  exact ((measurable_canonicalInner p).add measurable_const).min measurable_const

private lemma grow_level (q N n : ℕ) :
    (truncatedInner q N ⁻¹' {n}) ∩ growEvent q 0 Set.univ =ᵐ[boltzmann q]
      growEvent q 0 (shiftedTruncated (q + 1) N ⁻¹' {n}) := by
  filter_upwards [ae_finite_perimeter q] with U hU
  apply propext
  constructor
  · rintro ⟨hn, hq, t, ht, hAt⟩
    have hs := specs_growsTo hU.1 (growsAt_zero_iff.mp hAt)
    have hv := innerVertices_growsAt_zero hU.1 hAt
    refine ⟨hq, t, ?_, hAt⟩
    change shiftedTruncated (q + 1) N t = n
    change truncatedInner q N U = n at hn
    simpa [shiftedTruncated, truncatedInner, canonicalInner, hU.1, hU.2, hs.1, hs.2, hv] using hn
  · rintro ⟨hq, t, ht, hAt⟩
    have hs := specs_growsTo hU.1 (growsAt_zero_iff.mp hAt)
    have hv := innerVertices_growsAt_zero hU.1 hAt
    refine ⟨?_, hq, t, Set.mem_univ _, hAt⟩
    change truncatedInner q N U = n
    change shiftedTruncated (q + 1) N t = n at ht
    simpa [shiftedTruncated, truncatedInner, canonicalInner, hU.1, hU.2, hs.1, hs.2, hv] using ht

/-- Growth transports every truncated inner-volume law to its shifted law on the filling. -/
theorem map_grow (q N : ℕ) (hq : 1 ≤ q) :
    ((boltzmann q).restrict (growEvent q 0 Set.univ)).map (truncatedInner q N) =
      ENNReal.ofReal (bNew q) •
        (boltzmann (q + 1)).map (shiftedTruncated (q + 1) N) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_truncatedInner q N) (measurableSet_singleton n),
    Measure.smul_apply, Measure.map_apply (measurable_shiftedTruncated (q + 1) N)
      (measurableSet_singleton n),
    Measure.restrict_apply ((measurable_truncatedInner q N) (measurableSet_singleton n)),
    measure_congr (grow_level q N n),
    boltzmann_grow (fun _ _ _ _ => isFilling_iff_iso) (by omega)
      ((measurable_shiftedTruncated (q + 1) N) (measurableSet_singleton n))]
  rfl

/-- The one-step integral formula for growth. -/
theorem integral_grow (q N : ℕ) (hq : 1 ≤ q) :
    ∫⁻ U in growEvent q 0 Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q =
      ENNReal.ofReal (bNew q) *
        ∫⁻ t, (shiftedTruncated (q + 1) N t : ℝ≥0∞) ∂boltzmann (q + 1) := by
  have hc : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := by fun_prop
  calc
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂
        (((boltzmann q).restrict (growEvent q 0 Set.univ)).map (truncatedInner q N)) :=
      (lintegral_map hc (measurable_truncatedInner q N)).symm
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂(ENNReal.ofReal (bNew q) •
        (boltzmann (q + 1)).map (shiftedTruncated (q + 1) N)) := by rw [map_grow q N hq]
    _ = ENNReal.ofReal (bNew q) * ∫⁻ n, (n : ℝ≥0∞) ∂
        ((boltzmann (q + 1)).map (shiftedTruncated (q + 1) N)) := by
      rw [lintegral_smul_measure]
      rfl
    _ = _ := by rw [lintegral_map hc (measurable_shiftedTruncated (q + 1) N)]


private lemma canonicalInner_congr {p : ℕ} {T U : Triangulation} (h : T.Iso U) :
    canonicalInner p T = canonicalInner p U := by
  obtain ⟨e⟩ := iso_mapIso h
  by_cases hT : Finite T.Dart ∧ T.perimeter = p
  · let : Finite T.Dart := hT.1
    have hU : Finite U.Dart ∧ U.perimeter = p :=
      ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans hT.2⟩
    simp [canonicalInner, hT, hU, e.innerVertices]
  · have hU : ¬ (Finite U.Dart ∧ U.perimeter = p) := by
      rintro ⟨hf, hp⟩
      exact hT ⟨Finite.of_equiv _ e.darts.symm, e.perimeter.trans hp⟩
    simp [canonicalInner, hT, hU]

lemma growEvent_iso {q : ℕ} {B : Set Triangulation} {V W : Triangulation}
    (h : V.Iso W) (hV : V ∈ growEvent q 0 B) : W ∈ growEvent q 0 B := by
  obtain ⟨hp, t, ht, hAt⟩ := hV
  obtain ⟨e⟩ := iso_mapIso h
  refine ⟨e.perimeter.symm.trans hp, t, ht, growsAt_zero_iff.mpr ?_⟩
  obtain ⟨he, c, hc, hfill⟩ := growsAt_zero_iff.mp hAt
  obtain ⟨hev, hh⟩ := map_root_peel e
  refine ⟨hev ▸ he, c.map e.darts, ?_, Proposition3Finite.map_filling e hfill⟩
  rw [← hh, hc]
  rfl

lemma splitEvent_iso {q j : ℕ} {A B : Set Triangulation} {V W : Triangulation}
    (h : V.Iso W) (hV : V ∈ splitEvent q 0 j A B) : W ∈ splitEvent q 0 j A B := by
  obtain ⟨hp, s, hs, t, ht, hAt⟩ := hV
  obtain ⟨e⟩ := iso_mapIso h
  refine ⟨e.perimeter.symm.trans hp, s, hs, t, ht, splitsAt_zero_iff.mpr ?_⟩
  obtain ⟨he, c₁, c₂, hc, hfill₁, hfill₂⟩ := splitsAt_zero_iff.mp hAt
  obtain ⟨hev, hh⟩ := map_root_peel e
  refine ⟨hev ▸ he, c₁.map e.darts, c₂.map e.darts, ?_, Proposition3Finite.map_filling e hfill₁,
    Proposition3Finite.map_filling e hfill₂⟩
  rw [← hh, hc]
  rfl

/-- The split truncation on the product of the two ordered fillings. -/
noncomputable def splitTruncated (p q N : ℕ) (z : Triangulation × Triangulation) : ℕ :=
  min (canonicalInner p z.1 + canonicalInner q z.2) N

lemma measurable_splitTruncated (p q N : ℕ) : Measurable (splitTruncated p q N) := by
  unfold splitTruncated
  exact (((measurable_canonicalInner p).comp measurable_fst).add
    ((measurable_canonicalInner q).comp measurable_snd)).min measurable_const

private abbrev splitFiberIndex (N n : ℕ) := {z : ℕ × ℕ // min (z.1 + z.2) N = n}

private noncomputable def splitFiber (q j N n : ℕ) (z : splitFiberIndex N n) : Set Triangulation :=
  splitEvent q 0 j (canonicalInner (j + 1) ⁻¹' {z.1.1}) (canonicalInner (q - j) ⁻¹' {z.1.2})

private noncomputable def productFiber (q j N n : ℕ) (z : splitFiberIndex N n) :
    Set (Triangulation × Triangulation) :=
  (canonicalInner (j + 1) ⁻¹' {z.1.1}) ×ˢ (canonicalInner (q - j) ⁻¹' {z.1.2})

private lemma split_level (q j N n : ℕ) :
    (truncatedInner q N ⁻¹' {n}) ∩ splitEvent q 0 j Set.univ Set.univ =ᵐ[boltzmann q]
      ⋃ z : splitFiberIndex N n, splitFiber q j N n z := by
  filter_upwards [ae_finite_perimeter q] with U hU
  apply propext
  constructor
  · rintro ⟨hn, hq, s, hs, t, ht, hAt⟩
    have hsp := specs_splitsTo hU.1 (splitsAt_zero_iff.mp hAt)
    have hv := innerVertices_splitsAt_zero hU.1 hAt
    have hval : min (s.innerVertices + t.innerVertices) N = n := by
      rw [← hv]
      simpa [truncatedInner, canonicalInner, hU.1, hU.2] using hn
    let z : splitFiberIndex N n := ⟨(s.innerVertices, t.innerVertices), hval⟩
    apply Set.mem_iUnion.mpr
    refine ⟨z, hq, s, ?_, t, ?_, hAt⟩
    · change canonicalInner (j + 1) s = s.innerVertices
      simp [canonicalInner, hsp.1, hsp.2.2.1]
    · change canonicalInner (q - j) t = t.innerVertices
      simp [canonicalInner, hsp.2.1, hsp.2.2.2, hq]
  · intro h
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp h
    obtain ⟨hq, s, hs, t, ht, hAt⟩ := hz
    have hsp := specs_splitsTo hU.1 (splitsAt_zero_iff.mp hAt)
    have hv := innerVertices_splitsAt_zero hU.1 hAt
    have hcs : canonicalInner (j + 1) s = s.innerVertices := by
      simp [canonicalInner, hsp.1, hsp.2.2.1]
    have hct : canonicalInner (q - j) t = t.innerVertices := by
      simp [canonicalInner, hsp.2.1, hsp.2.2.2, hq]
    have hzs : z.1.1 = s.innerVertices := hs.symm.trans hcs
    have hzt : z.1.2 = t.innerVertices := ht.symm.trans hct
    have hzval : min (s.innerVertices + t.innerVertices) N = n := by
      simpa only [hzs, hzt] using z.property
    refine ⟨?_, hq, s, Set.mem_univ _, t, Set.mem_univ _, hAt⟩
    change truncatedInner q N U = n
    simp [truncatedInner, canonicalInner, hU.1, hU.2, hv, hzval]

private lemma product_level (q j N n : ℕ) :
    splitTruncated (j + 1) (q - j) N ⁻¹' {n} =
      ⋃ z : splitFiberIndex N n, productFiber q j N n z := by
  ext z
  constructor
  · intro hz
    let w : splitFiberIndex N n := ⟨(canonicalInner (j + 1) z.1, canonicalInner (q - j) z.2), hz⟩
    exact Set.mem_iUnion.mpr ⟨w, rfl, rfl⟩
  · intro hz
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hz
    change canonicalInner (j + 1) z.1 = w.1.1 ∧
      canonicalInner (q - j) z.2 = w.1.2 at hw
    change min (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) N = n
    rw [hw.1, hw.2]
    exact w.property

private lemma splitFiber_disjoint {q j N n : ℕ} :
    Pairwise (Disjoint on splitFiber q j N n) := by
  intro z w hzw
  apply Set.disjoint_left.mpr
  intro U hz hw
  obtain ⟨_, s, hs, t, ht, hAt⟩ := hz
  obtain ⟨_, s', hs', t', ht', hAt'⟩ := hw
  obtain ⟨hss, htt⟩ := splitsTo_unique (splitsAt_zero_iff.mp hAt) (splitsAt_zero_iff.mp hAt')
  apply hzw
  apply Subtype.ext
  apply Prod.ext
  · exact hs.symm.trans ((canonicalInner_congr hss).trans hs')
  · exact ht.symm.trans ((canonicalInner_congr htt).trans ht')

private lemma productFiber_disjoint {q j N n : ℕ} :
    Pairwise (Disjoint on productFiber q j N n) := by
  intro z w hzw
  apply Set.disjoint_left.mpr
  intro x hz hw
  apply hzw
  apply Subtype.ext
  apply Prod.ext
  · exact hz.1.symm.trans hw.1
  · exact hz.2.symm.trans hw.2

private lemma measure_splitFiber (q j N n : ℕ) (hj : j < q) (z : splitFiberIndex N n) :
    boltzmann q (splitFiber q j N n z) = ENNReal.ofReal (bSplit q j) *
      (boltzmann (j + 1) (canonicalInner (j + 1) ⁻¹' {z.1.1}) *
        boltzmann (q - j) (canonicalInner (q - j) ⁻¹' {z.1.2})) := by
  change boltzmann q (splitEvent q 0 j (canonicalInner (j + 1) ⁻¹' {z.1.1})
    (canonicalInner (q - j) ⁻¹' {z.1.2})) = _
  rw [boltzmann_split (fun _ _ _ _ => isFilling_iff_iso) (by omega) hj
    ((measurable_canonicalInner (j + 1)) (measurableSet_singleton _))
    ((measurable_canonicalInner (q - j)) (measurableSet_singleton _))]
  rw [mul_assoc]

/-- The mass formula on every split level of a truncated inner volume. -/
theorem measure_split_level (q j N n : ℕ) (hj : j < q) :
    boltzmann q ((truncatedInner q N ⁻¹' {n}) ∩ splitEvent q 0 j Set.univ Set.univ) =
      ENNReal.ofReal (bSplit q j) * ((boltzmann (j + 1)).prod (boltzmann (q - j)))
        (splitTruncated (j + 1) (q - j) N ⁻¹' {n}) := by
  let := boltzmannProbability (j + 1) (by omega)
  let := boltzmannProbability (q - j) (by omega)
  rw [measure_congr (split_level q j N n), measure_iUnion₀ splitFiber_disjoint.aedisjoint]
  · rw [product_level, measure_iUnion productFiber_disjoint]
    · refine (tsum_congr fun z => measure_splitFiber q j N n hj z).trans
        (ENNReal.tsum_mul_left.trans (congrArg (ENNReal.ofReal (bSplit q j) * ·) ?_))
      apply tsum_congr
      intro z
      change _ = ((boltzmann (j + 1)).prod (boltzmann (q - j)))
        ((canonicalInner (j + 1) ⁻¹' {z.1.1}) ×ˢ (canonicalInner (q - j) ⁻¹' {z.1.2}))
      exact (Measure.prod_prod _ _).symm
    · intro z
      exact ((measurable_canonicalInner (j + 1)) (measurableSet_singleton _)).prod
        ((measurable_canonicalInner (q - j)) (measurableSet_singleton _))
  · intro z
    exact Proposition3Finite.nullMeasurableSet_of_iso q _ (fun {_ _} h hU => splitEvent_iso h hU)

/-- Splitting transports the truncated inner-volume law to the product of the two fillings. -/
theorem map_split (q j N : ℕ) (hj : j < q) :
    ((boltzmann q).restrict (splitEvent q 0 j Set.univ Set.univ)).map (truncatedInner q N) =
      ENNReal.ofReal (bSplit q j) • ((boltzmann (j + 1)).prod (boltzmann (q - j))).map
        (splitTruncated (j + 1) (q - j) N) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_truncatedInner q N) (measurableSet_singleton n),
    Measure.smul_apply, Measure.map_apply (measurable_splitTruncated (j + 1) (q - j) N)
      (measurableSet_singleton n),
    Measure.restrict_apply ((measurable_truncatedInner q N) (measurableSet_singleton n)),
    measure_split_level q j N n hj]
  rfl

/-- The one-step integral formula for splitting. -/
theorem integral_split (q j N : ℕ) (hj : j < q) :
    ∫⁻ U in splitEvent q 0 j Set.univ Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q =
      ENNReal.ofReal (bSplit q j) *
        ∫⁻ z, (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞) ∂
          (boltzmann (j + 1)).prod (boltzmann (q - j)) := by
  have hc : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := by fun_prop
  calc
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂(((boltzmann q).restrict
        (splitEvent q 0 j Set.univ Set.univ)).map (truncatedInner q N)) :=
      (lintegral_map hc (measurable_truncatedInner q N)).symm
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂(ENNReal.ofReal (bSplit q j) •
        ((boltzmann (j + 1)).prod (boltzmann (q - j))).map
          (splitTruncated (j + 1) (q - j) N)) := by rw [map_split q j N hj]
    _ = ENNReal.ofReal (bSplit q j) * ∫⁻ n, (n : ℝ≥0∞) ∂
        (((boltzmann (j + 1)).prod (boltzmann (q - j))).map
          (splitTruncated (j + 1) (q - j) N)) := by rw [lintegral_smul_measure]; rfl
    _ = _ := by rw [lintegral_map hc (measurable_splitTruncated (j + 1) (q - j) N)]

end Proposition5OneStep
end PlanarMapsGrowthFragmentations
