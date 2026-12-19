/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18PeelingMesh
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Measurable
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDistinctAges
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalFluctuation
public import Mathlib.Data.Set.Finite.List

/-!
# Birth perimeter bounds and chronological representatives
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs LampertiPath Lemma17Node Proposition12Node
open CellLaw.Measurable CellLaw.Driving

/-- The normalized perimeter at the birth of a ranked twig. -/
noncomputable def birthPerimeterScale (A : PeelingAlgorithm) (p : ℕ) (u : Ulam)
    (T : Triangulation) : ℝ := ((A.cycle T u 0).length : ℝ) / p

theorem aemeasurable_birthPerimeterScale (A : PeelingAlgorithm) (p : ℕ) (u : Ulam) :
    AEMeasurable (birthPerimeterScale A p u) (boltzmann p) := by
  apply aemeasurable_boltzmann_of_iso
  intro T U h
  obtain ⟨e⟩ := Counting.iso_mapIso h
  have he := congrArg List.length (twig_cycle_map e A u 0)
  simp only [List.length_map] at he
  simp only [birthPerimeterScale, he]

private theorem tendsto_eval_zero_of_j1 {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) : Tendsto (fun n => f n 0) atTop (𝓝 (g 0)) := by
  obtain ⟨c, -, h⟩ := h
  have he := (h 1).tendsto_at (show (0 : ℝ≥0) ∈ Iic 1 by simp)
  have hc (n : ℕ) : c n 0 = 0 := (c n).map_bot
  simpa only [hc] using he

private theorem eventually_measure_lt_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ℕ → Set Ω} (hS : ∀ n, NullMeasurableSet (S n) μ)
    {B : Set Ω} {r : ℝ≥0∞} (hB : μ B < r)
    (h : ∀ᵐ w ∂μ, w ∉ B → ∀ᶠ n in atTop, w ∉ S n) :
    ∀ᶠ n in atTop, μ (S n) < r := by
  let U (N : ℕ) := ⋃ n : ℕ, ⋃ _ : N ≤ n, S n
  have hU (N : ℕ) : NullMeasurableSet (U N) μ :=
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hS n
  have hm : Antitone U := by
    intro N M hNM w hw
    simp only [U, mem_iUnion] at hw ⊢
    obtain ⟨n, hn, he⟩ := hw
    exact ⟨n, hNM.trans hn, he⟩
  have hz : μ (⋂ N, U N) ≤ μ B := by
    apply measure_mono_ae
    filter_upwards [h] with w hw hmem
    by_contra ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw ht)
    obtain ⟨n, hn, he⟩ : ∃ n ≥ N, w ∈ S n := by
      simpa only [U, mem_iUnion, exists_prop] using mem_iInter.mp hmem N
    exact hN n hn he
  have ht := tendsto_measure_iInter_atTop (μ := μ) hU hm ⟨0, measure_ne_top _ _⟩
  filter_upwards [ht.eventually (Iio_mem_nhds (hz.trans_lt hB))] with n hn
  exact (measure_mono (subset_iUnion₂ n le_rfl)).trans_lt hn

/-- A closed birth-size event with probability strictly below r for the limit also has
probability below r for all sufficiently large initial perimeters. -/
theorem eventually_measure_birthPerimeterScale_lt (A : PeelingAlgorithm) (hA : A.IsLayers)
    {ν : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ν]
    (hν : IsXi (fun (f : CadlagPath ℝ) t => f t) ν)
    (u : Ulam) {C : Set ℝ} (hC : IsClosed C) {r : ℝ≥0∞}
    (hr : (Measure.infinitePi (fun _ : Ulam => ν))
      {D | cell (3 / 2) (2 * tTri) (fun v t => D v t) u 0 ∈ C} < r) :
    ∀ᶠ p : ℕ in atTop, boltzmann p {T | birthPerimeterScale A p u T ∈ C} < r := by
  by_contra! h
  obtain ⟨p, hp, hbad⟩ := extraction_of_frequently_atTop
    (h.and_eventually (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨s, hs, T, D, hT, hD, hconv⟩ :=
    exists_floorPeeling_representation A hA {u} (fun n => (hbad n).2) hp.tendsto_atTop hν
  let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
  let Q : Measure (Ulam → CadlagPath ℝ) := Measure.infinitePi (fun _ : Ulam => ν)
  let Y (d : Ulam → CadlagPath ℝ) := cell (3 / 2) (2 * tTri) (fun v t => d v t) u 0
  let B : Set (unitInterval × unitInterval) := {w | Y (D w) ∈ C}
  let S (n : ℕ) : Set (unitInterval × unitInterval) :=
    {w | birthPerimeterScale A (p (s n)) u (T n w) ∈ C}
  have hξ : IsDriving (fun (d : Ulam → CadlagPath ℝ) v t => d v t) Q := by
    refine ⟨fun v => isXi_comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : Ulam => ν) v) hν, ?_⟩
    exact iIndepFun_infinitePi (fun _ => CadlagPath.measurable_coe)
  have hY : AEMeasurable Y Q :=
    aemeasurable_cell_apply hξ (by norm_num) peelingSpeed_pos u 0
  have hB : V B < r :=
    (hD.measure_preimage (hY.nullMeasurable hC.measurableSet)).trans_lt hr
  have hpre (n : ℕ) := (aemeasurable_birthPerimeterScale A (p (s n)) u).nullMeasurable
    hC.measurableSet
  have hS (n : ℕ) : NullMeasurableSet (S n) V :=
    ((aemeasurable_birthPerimeterScale A (p (s n)) u).comp_quasiMeasurePreserving
      (hT n).quasiMeasurePreserving).nullMeasurable hC.measurableSet
  have he : ∀ᵐ w ∂V, w ∉ B → ∀ᶠ n in atTop, w ∉ S n := by
    filter_upwards [hconv] with w hw hwB
    have hc := tendsto_eval_zero_of_j1 (hw u (by simp))
    have ht : Tendsto (fun n => birthPerimeterScale A (p (s n)) u (T n w)) atTop
        (𝓝 (Y (D w))) := by simpa [birthPerimeterScale, Y] using hc
    exact ht.eventually (hC.isOpen_compl.mem_nhds hwB)
  obtain ⟨n, hn⟩ := (eventually_measure_lt_of_ae_eventually hS hB he).exists
  have hm := (hT n).measure_preimage (hpre n)
  change V (S n) = _ at hm
  exact ((hbad (s n)).1.not_gt) (hm ▸ hn)

private theorem finite_boundedWords (L K : ℕ) :
    {w : Ulam | w.length ≤ L ∧ ∀ j ∈ w, j < K}.Finite := by
  let S : Set (List (Fin K)) := {w | w.length ≤ L}
  apply ((List.finite_length_le (α := Fin K) (n := L)).image (List.map Fin.val)).subset
  rintro w ⟨hl, hw⟩
  let v := w.attach.map fun j => (⟨j.1, hw _ j.2⟩ : Fin K)
  refine ⟨v, by simpa [S, v] using hl, ?_⟩
  simp [v, List.map_map, Function.comp_def]

/-- Every finite family of ranked twigs has chronological representatives in a fixed
finite family with arbitrarily high probability as the initial perimeter grows. -/
theorem exists_eventually_chronological_representatives (A : PeelingAlgorithm) (hA : A.IsLayers)
    (F : Finset Ulam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Finset Ulam, ∀ᶠ p : ℕ in atTop,
      boltzmann p {T | ¬ ∀ u ∈ F, ∃ v ∈ V,
        chronologicalTwigStart A T (ε * p) v = A.twigStart T u} < ENNReal.ofReal δ := by
  obtain ⟨ν, hν⟩ := exists_cadlag_driver_law
  let Q : Measure (Ulam → CadlagPath ℝ) :=
    Measure.infinitePi (fun _ : Ulam => (ν : Measure (CadlagPath ℝ)))
  let ξ (x : Ulam → CadlagPath ℝ) (u : Ulam) (t : ℝ≥0) := x u t
  let Y (u : Ulam) (x : Ulam → CadlagPath ℝ) := cell (3 / 2) (2 * tTri) (ξ x) u 0
  have hξ : IsDriving ξ Q := by
    refine ⟨fun u => isXi_comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : Ulam => (ν : Measure (CadlagPath ℝ))) u) hν, ?_⟩
    exact iIndepFun_infinitePi (fun _ => CadlagPath.measurable_coe)
  have hc : 0 < 2 * tTri := peelingSpeed_pos
  have hy (u : Ulam) : AEMeasurable (Y u) Q :=
    aemeasurable_cell_apply hξ (by norm_num) hc u 0
  have hreg := ae_regularCellDrivers hξ (by norm_num : (0 : ℝ) < 3 / 2)
  let W := F.biUnion fun u => u.tails.toFinset
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let d := δ / (2 * ((W.card : ℝ) + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hlow (w : Ulam) : ∀ᶠ n in atTop, Q {x | Y w x ≤ a n} < ENNReal.ofReal d := by
    apply eventually_measure_lt_of_ae_eventually
      (B := ∅) (fun n => (hy w).nullMeasurable isClosed_Iic.measurableSet)
    · simpa using ENNReal.ofReal_pos.mpr hd
    · filter_upwards [hreg] with x hx _
      have hY : 0 < Y w x := (cell_has_regular_path hc hx w).1
      filter_upwards [ha.eventually_lt_const hY] with n hn
      exact hn.not_ge
  obtain ⟨n, hn⟩ := (W.eventually_all.mpr fun w _ => hlow w).exists
  let ε := a n
  have hε : 0 < ε := by dsimp [ε, a]; positivity
  have htend (w : Ulam) : ∀ᵐ x ∂Q, Tendsto (fun k => Y (k :: w) x) atTop (𝓝 0) := by
    filter_upwards [hreg] with x hx
    obtain ⟨_, hcad, hnon, ⟨R, _, _, h0, _⟩, _, hinf⟩ :=
      cell_has_regular_path hc hx w
    have hzero (k : ℕ) : Y (k :: w) x = jumpSize (cell (3 / 2) (2 * tTri) (ξ x) w) k := by
      simp [Y, cell, lamperti_zero (hx.cadlag _) (hx.zero _)]
    simpa only [hzero] using tendsto_jumpSize hcad h0 hinf hnon
  have hhigh (w : Ulam) : ∀ᶠ K in atTop, Q {x | ε ≤ Y (K :: w) x} < ENNReal.ofReal d := by
    apply eventually_measure_lt_of_ae_eventually
      (B := ∅) (fun K => (hy (K :: w)).nullMeasurable isClosed_Ici.measurableSet)
    · simpa using ENNReal.ofReal_pos.mpr hd
    · filter_upwards [htend w] with x hx _
      filter_upwards [hx.eventually_lt_const hε] with n hn
      exact hn.not_ge
  obtain ⟨K, hK⟩ := (W.eventually_all.mpr fun w _ => hhigh w).exists
  let L := F.sup List.length
  let V := (finite_boundedWords L K).toFinset
  refine ⟨ε, hε, V, ?_⟩
  have hlow' : ∀ᶠ p in atTop, ∀ w ∈ W,
      boltzmann p {T | birthPerimeterScale A p w T ≤ ε} < ENNReal.ofReal d :=
    W.eventually_all.mpr fun w hw =>
      eventually_measure_birthPerimeterScale_lt A hA hν w isClosed_Iic (hn w hw)
  have hhigh' : ∀ᶠ p in atTop, ∀ w ∈ W,
      boltzmann p {T | ε ≤ birthPerimeterScale A p (K :: w) T} < ENNReal.ofReal d :=
    W.eventually_all.mpr fun w hw =>
      eventually_measure_birthPerimeterScale_lt A hA hν (K :: w) isClosed_Ici (hK w hw)
  filter_upwards [hlow', hhigh', eventually_ge_atTop (1 : ℕ)] with p hl hh hp
  let B (w : Ulam) := {T | birthPerimeterScale A p w T ≤ ε}
  let C (w : Ulam) := {T | ε ≤ birthPerimeterScale A p (K :: w) T}
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsub : {T | ¬ ∀ u ∈ F, ∃ v ∈ V,
      chronologicalTwigStart A T (ε * p) v = A.twigStart T u} ⊆
      (⋃ w ∈ W, B w) ∪ (⋃ w ∈ W, C w) := by
    intro T ht
    by_contra hgood
    apply ht
    intro u hu
    have hw (w : Ulam) (hw : w <:+ u) : w ∈ W :=
      Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr hw)⟩
    have hsize (w : Ulam) (hs : w <:+ u) : ε * p < (A.cycle T w 0).length := by
      apply (lt_div_iff₀ hpR).mp
      exact lt_of_not_ge (fun h => hgood (Or.inl (mem_iUnion₂.mpr ⟨w, hw w hs, h⟩)))
    cases hx : A.twigStart T u with
    | none =>
      have h := hsize u List.suffix_rfl
      simp [PeelingAlgorithm.cycle, hx, not_lt_of_ge (mul_nonneg hε.le hpR.le)] at h
    | some x =>
      obtain ⟨v, hv, hvK, hrep⟩ := exists_chronologicalTwigStart_of_rank (K := K)
        (cutoff := ε * p) hx
        (fun {w j y z} hs hwy hz => by
          have hstart : A.twigStart T (j :: w) = some z := by
            simp [PeelingAlgorithm.twigStart, hwy, hz]
          have he : (A.cycle T (j :: w) 0).length = z.2.length := by
            simp [PeelingAlgorithm.cycle, hstart, PeelingAlgorithm.twigFrom]
          rw [← he]
          exact (hsize _ hs).le)
        (fun {w j y z} hs hwy hz => by
          have hsw : w <:+ u := (List.suffix_cons j w).trans hs
          have hstart : A.twigStart T (K :: w) = some z := by
            simp [PeelingAlgorithm.twigStart, hwy, hz]
          have he : (A.cycle T (K :: w) 0).length = z.2.length := by
            simp [PeelingAlgorithm.cycle, hstart, PeelingAlgorithm.twigFrom]
          rw [← he]
          apply (div_lt_iff₀ hpR).mp
          exact lt_of_not_ge (fun h => hgood (Or.inr (mem_iUnion₂.mpr ⟨w, hw w hsw, h⟩))))
      exact ⟨v, (Set.Finite.mem_toFinset _).mpr ⟨hv.trans_le (Finset.le_sup hu), hvK⟩, hrep⟩
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  refine (add_le_add (measure_biUnion_finset_le W B) (measure_biUnion_finset_le W C)).trans_lt ?_
  have hsum (E : Ulam → Set Triangulation) (he : ∀ w ∈ W, boltzmann p (E w) < .ofReal d) :
      ∑ w ∈ W, boltzmann p (E w) ≤ ENNReal.ofReal ((W.card : ℝ) * d) := by
    calc
      _ ≤ ∑ _w ∈ W, ENNReal.ofReal d := Finset.sum_le_sum fun w hw => (he w hw).le
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
          (Nat.cast_nonneg _)]
  refine (add_le_add (hsum B hl) (hsum C hh)).trans_lt ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
  dsimp [d]
  have hw : (0 : ℝ) < 2 * ((W.card : ℝ) + 1) := by positivity
  rw [← add_mul, ← mul_div_assoc, div_lt_iff₀ hw]
  nlinarith

/-- The chronological fluctuation estimate and tightness of representatives give the
ranked fluctuation estimate, uniformly in the initial height profile. -/
theorem twigFluctuationEstimate : TwigFluctuationEstimate := by
  intro A hA u ε hε L r hr b B hb hbB
  let E (p : ℕ) := {T | ∃ N ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
    r * √(p : ℝ) ≤ |centeredTwigHeight A T u (ε * p) N|}
  change Tendsto (fun p => boltzmann p ({T | BirthPerimeterIn A u p b B T} ∩ E p))
    atTop (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro d hd
  let a := (min 1 (d / 2)).toReal
  have ha : 0 < a := ENNReal.toReal_pos (lt_min zero_lt_one
    (ENNReal.div_pos hd.ne' (by simp))).ne'
      (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))
  have ha' : ENNReal.ofReal a ≤ d / 2 := by
    dsimp [a]
    rw [ENNReal.ofReal_toReal (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))]
    exact min_le_right _ _
  obtain ⟨cutoff, hcutoff, V, hV⟩ :=
    exists_eventually_chronological_representatives A hA {u} ha
  let R (p : ℕ) := {T | ∃ v ∈ V,
    chronologicalTwigStart A T (cutoff * p) v = A.twigStart T u}
  have he := (tendsto_measure_rankedFluctuation_with_representative A hA u V hε
    (fun p => cutoff * p) L hr).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr ha))
  filter_upwards [hV, he] with p hp hq
  have hp' : boltzmann p (R p)ᶜ < ENNReal.ofReal a := by
    have heq : (R p)ᶜ = {T | ¬ ∀ w ∈ ({u} : Finset Ulam), ∃ v ∈ V,
        chronologicalTwigStart A T (cutoff * p) v = A.twigStart T w} := by
      ext T
      simp [R]
    rw [heq]
    exact hp
  have hq' : boltzmann p (R p ∩ E p) < ENNReal.ofReal a := hq
  refine (measure_mono (t := (R p)ᶜ ∪ R p ∩ E p) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (hp'.le.trans ha') (hq'.le.trans ha')).trans ?_))
  · intro T hT
    by_cases h : T ∈ R p
    · exact Or.inr ⟨h, hT.2⟩
    · exact Or.inl h
  · rw [← mul_two, ENNReal.div_mul_cancel (by norm_num) (by simp)]

end PlanarMapsGrowthFragmentations.Corollary18Node
