/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3Infinite

/-!
# Fixed-volume filling classes for Proposition 3
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation WithHoles BoltzmannProbability RootStep PeelingD2 Counting

variable (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)

local notation "H" => A.explore T₀ n
local notation "I" => Fin (List.length (WithHoles.holes (A.explore T₀ n)))

/-- The event specifying the rooted isomorphism class in every hole. -/
def classEvent (ts : ℕ → Triangulation) : Set Triangulation :=
  fillingEvent A n H (fun i => isoClass (ts i))

private theorem reachable (T : Triangulation) : (A.explore T n).Reachable :=
  explore_reachable A T n

/-- Prescribing all filling classes determines the ambient rooted isomorphism class. -/
theorem iso_of_mem_classEvent (hR : ReachableRegions) {ts : ℕ → Triangulation}
    {T U : Triangulation} (hT : T ∈ classEvent A T₀ n ts)
    (hU : U ∈ classEvent A T₀ n ts) : T.Iso U := by
  have rT := reachable A n T
  have rU := reachable A n U
  have r₀ := reachable A n T₀
  have hs := same_trans (valid_of_reachable rT)
    (same_symm (valid_of_reachable r₀) (valid_of_reachable rT) hT.1) hU.1
  apply iso_of_same_of_fillings hR rT rU hs
  intro i c c' hc hc'
  obtain ⟨t, ht, hct⟩ := hT.2 i c hc
  obtain ⟨u, hu, hcu⟩ := hU.2 i c' hc'
  exact ⟨t, u, hct, hcu, isoSetoid.iseqv.trans (isoSetoid.iseqv.symm ht) hu⟩

/-- A finite map in the prescribed class event has the exposed volume plus the filling volumes. -/
theorem innerVertices_of_mem_classEvent (hR : ReachableRegions) {ts : ℕ → Triangulation}
    {T : Triangulation} [Finite T.Dart] (hT : T ∈ classEvent A T₀ n ts) :
    T.innerVertices = (H).innerVertices + ∑ i : I, (ts i).innerVertices := by
  let J := A.explore T n
  have hJ := reachable A n T
  obtain ⟨R, hr⟩ := hR T J hJ
  have hv := valid_of_reachable hJ
  have hs : (H).Same J := hT.1
  rw [innerVertices_eq_add_sum hr hv, same_innerVertices hR (reachable A n T₀) hJ hs]
  congr 1
  have hlen : (H).holes.length = J.holes.length := same_hole_count hs
  have hlist : (J.holes.map fun c => T.volumeInside c) =
      List.ofFn (fun i : I => (ts i).innerVertices) := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_ofFn] using hlen.symm
    · intro i hi hi'
      have hiJ : i < J.holes.length := by simpa only [List.length_map] using hi
      obtain ⟨t, ht, hct⟩ := hT.2 i J.holes[i] (List.getElem?_eq_getElem hiJ)
      obtain ⟨e⟩ := iso_mapIso ht
      have hvol := volumeInside_eq (hr.encloses hv.external (List.getElem_mem hiJ)) hct
      simpa only [List.getElem_map, List.getElem_ofFn] using hvol.trans e.innerVertices.symm
  rw [hlist, List.sum_ofFn]

private theorem hole_length_pos (i : I) : 0 < (H).holes[i].length :=
  List.length_pos_iff.mpr
    ((valid_of_reachable (reachable A n T₀)).nonempty _ (List.getElem_mem i.isLt))

/-- The finite branching law supplies a representative for every tuple of finite fillings
of the prescribed perimeters. -/
theorem exists_finite_mem_classEvent (hfin : FiniteLaw) (ts : ℕ → Triangulation)
    (hts : ∀ i, Finite (ts i).Dart) (hper : ∀ i : I, (ts i).perimeter = (H).holes[i].length) :
    ∃ T ∈ classEvent A T₀ n ts, Finite T.Dart ∧ T.perimeter = T₀.perimeter := by
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hz (q : ℕ) (hq : 0 < q) : 0 < Z q := Z_pos partitionFunction hq
  have hB : 0 < boltzmannWeight T₀.perimeter H := by
    unfold boltzmannWeight
    apply mul_pos (div_pos (pow_pos hw _) (hz _ T₀.perimeter_pos))
    apply List.prod_pos
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hz _ (List.length_pos_iff.mpr
      ((valid_of_reachable (reachable A n T₀)).nonempty c hc))
  have hm : 0 < boltzmann T₀.perimeter (classEvent A T₀ n ts) := by
    unfold classEvent
    rw [(hfin A T₀ n).2 _ (fun i => measurableSet_isoClass _ (hts i))]
    apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hB).ne'
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [boltzmann_isoClass _ _ (hts i), ite_eq_left (hper i)]
    exact (ENNReal.ofReal_pos.mpr
      (div_pos (pow_pos hw _) (hz _ (hole_length_pos A T₀ n i)))).ne'
  by_contra! h
  have hz' : ∀ᵐ T ∂boltzmann T₀.perimeter, T ∉ classEvent A T₀ n ts :=
    (ae_finite_perimeter _).mono fun T hT hmem => h T hmem hT.1 hT.2
  exact hm.ne' (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hz')

/-- The finite support of the census of volume `m` and perimeter `p`. -/
def censusEvent (m p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = m}

theorem measurableSet_censusEvent (m p : ℕ) : MeasurableSet (censusEvent m p) := by
  let := (Enumeration.finite_triangulations m p).to_subtype
  have heq : censusEvent m p = ⋃ x : triangulations m p, isoClass (Quotient.out x.val) := by
    ext T
    simp only [censusEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      let x : triangulations m p := ⟨Quotient.mk _ T, (mk_mem_triangulations_iff T m p).mpr h⟩
      exact ⟨x, Quotient.exact (Quotient.out_eq x.val)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨e⟩ := iso_mapIso hx
      obtain ⟨hf, hp, hn⟩ := out_spec x
      exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans hp, e.innerVertices.symm.trans hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun x => measurableSet_isoClass _ (out_spec x).1

/-- On a fixed census, the Boltzmann measure is the counting measure times the common atom mass. -/
theorem boltzmann_inter_census (m p : ℕ) {B : Set Triangulation} (hB : MeasurableSet B) :
    boltzmann p (B ∩ censusEvent m p) = atomWeight p m * countingLaw m p B := by
  have hC := measurableSet_censusEvent m p
  have hcount (k : ℕ) : countingLaw k p (B ∩ censusEvent m p) =
      if k = m then countingLaw k p B else 0 := by
    rw [countingLaw, Measure.sum_apply _ (hB.inter hC), Measure.sum_apply _ hB]
    by_cases hk : k = m
    · rw [ite_eq_left hk]
      apply tsum_congr
      intro q
      rw [Measure.dirac_apply' _ (hB.inter hC), Measure.dirac_apply' _ hB]
      have hq : Quotient.out q.val ∈ censusEvent m p := by
        subst k
        exact out_spec q
      simp [Set.indicator_apply, hq]
    · rw [ite_eq_right hk]
      rw [← tsum_zero (β := triangulations k p) (α := ℝ≥0∞)]
      apply tsum_congr
      intro q
      have hq : Quotient.out q.val ∉ censusEvent m p := fun h =>
        hk ((out_spec q).2.2.symm.trans h.2.2)
      simp [Measure.dirac_apply' _ (hB.inter hC), hq]
  rw [boltzmann, Measure.sum_apply _ (hB.inter hC)]
  simp only [Measure.smul_apply, smul_eq_mul, hcount, mul_ite, mul_zero,
    tsum_ite_eq, atomWeight]

/-- The event specifying every filling class except at the indicated hole. -/
def mixedEvent (j : I) (ts : ℕ → Triangulation) (B : Set Triangulation) : Set Triangulation :=
  fillingEvent A n H (fun i => if i = j.val then B else isoClass (ts i))

/-- The volume used by the state and by the prescribed fillings. -/
noncomputable def fixedVolume (j : I) (ts : ℕ → Triangulation) : ℕ :=
  (H).innerVertices + ∑ i ∈ (Finset.univ : Finset I).erase j, (ts i).innerVertices

theorem mem_mixedEvent_census_iff (hR : ReachableRegions) {T : Triangulation} [Finite T.Dart]
    (j : I) (ts : ℕ → Triangulation) (B : Set Triangulation) (m : ℕ) :
    T ∈ mixedEvent A T₀ n j ts (B ∩ censusEvent m (H).holes[j].length) ↔
      T ∈ mixedEvent A T₀ n j ts B ∧ T.innerVertices = fixedVolume A T₀ n j ts + m := by
  have volume (hT : T ∈ mixedEvent A T₀ n j ts B) :
      ∃ c t, (A.explore T n).holes[j.val]? = some c ∧ t ∈ B ∧ T.IsFilling c t ∧
        T.innerVertices = fixedVolume A T₀ n j ts + t.innerVertices := by
    have hj : j.val < (A.explore T n).holes.length := (same_hole_count hT.1) ▸ j.isLt
    let c := (A.explore T n).holes[j.val]
    have hc : (A.explore T n).holes[j.val]? = some c := List.getElem?_eq_getElem hj
    obtain ⟨t, ht, hct⟩ := hT.2 j c hc
    have htB : t ∈ B := by simpa using ht
    let us : ℕ → Triangulation := fun i => if i = j.val then t else ts i
    have hu : T ∈ classEvent A T₀ n us := by
      refine ⟨hT.1, ?_⟩
      intro i d hd
      by_cases hi : i = j.val
      · subst i
        have hdc : d = c := Option.some.inj (hd.symm.trans hc)
        subst d
        exact ⟨t, by simpa [us] using (show t ∈ isoClass t from isoSetoid.iseqv.refl t), hct⟩
      · obtain ⟨u, hum, hdu⟩ := hT.2 i d hd
        exact ⟨u, by simpa [us, hi] using hum, hdu⟩
    refine ⟨c, t, hc, htB, hct, ?_⟩
    rw [innerVertices_of_mem_classEvent A T₀ n hR hu, fixedVolume, add_assoc,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    congr 1
    rw [show (us j).innerVertices = t.innerVertices by simp [us]]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    simp [us, show i.val ≠ j.val from fun he => hij (Fin.ext he)]
  have narrow {D E : Set Triangulation} (hle : D ⊆ E) :
      mixedEvent A T₀ n j ts D ⊆ mixedEvent A T₀ n j ts E := by
    intro U hU
    refine ⟨hU.1, fun i c hc => ?_⟩
    obtain ⟨t, ht, hct⟩ := hU.2 i c hc
    refine ⟨t, ?_, hct⟩
    by_cases hi : i = j.val
    · simpa only [ite_eq_left hi] using hle (by simpa only [ite_eq_left hi] using ht)
    · simpa only [ite_eq_right hi] using ht
  constructor
  · intro hT
    have h' := narrow inter_subset_left hT
    obtain ⟨c, t, hc, -, ht, hvol⟩ := volume h'
    obtain ⟨u, hu, hcu⟩ := hT.2 j c hc
    have hu' : u ∈ B ∩ censusEvent m (H).holes[j].length := by
      simpa using hu
    obtain ⟨e⟩ := iso_mapIso (isFilling_unique ht hcu)
    exact ⟨h', hvol.trans (congrArg (_ + ·) (e.innerVertices.trans hu'.2.2.2))⟩
  · rintro ⟨hT, hvol⟩
    obtain ⟨c, t, hc, ht, hct, he⟩ := volume hT
    have htm : t.innerVertices = m := Nat.add_left_cancel (he.symm.trans hvol)
    have hj : j.val < (A.explore T n).holes.length := (same_hole_count hT.1) ▸ j.isLt
    have hc' : c = (A.explore T n).holes[j.val] :=
      Option.some.inj (hc.symm.trans (List.getElem?_eq_getElem hj))
    have hper : t.perimeter = (H).holes[j].length := by
      rw [isFilling_perimeter hct, hc']
      have hlen := same_perimeters hT.1
      have hh := congrArg (fun l : List ℕ => l[j.val]?) hlen
      simpa only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,
        List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, Fin.getElem_fin]
        using hh.symm
    obtain ⟨u, hu, -, -, huf, -⟩ := exists_filling_unique hR (reachable A n T)
      (List.mem_of_getElem? hc)
    have htfin : Finite t.Dart := by
      obtain ⟨e⟩ := iso_mapIso (isFilling_unique hu hct)
      let := huf (inferInstance : Finite T.Dart)
      exact Finite.of_equiv _ e.darts
    refine ⟨hT.1, ?_⟩
    intro i d hd
    by_cases hi : i = j.val
    · subst i
      have hdc : d = c := Option.some.inj (hd.symm.trans hc)
      subst d
      exact ⟨t, by simpa using
        (show t ∈ B ∩ censusEvent m (H).holes[j].length from ⟨ht, htfin, hper, htm⟩), hct⟩
    · obtain ⟨u, hu, hdu⟩ := hT.2 i d hd
      exact ⟨u, by simpa only [ite_eq_right hi] using hu, hdu⟩

/-- The state and filling atom weights multiply to the atom weight of the completed map. -/
theorem atomWeight_factor (j : I) (ts : ℕ → Triangulation) (m : ℕ) :
    ENNReal.ofReal (boltzmannWeight T₀.perimeter H) *
      (∏ i ∈ (Finset.univ : Finset I).erase j,
        atomWeight (H).holes[i].length (ts i).innerVertices) *
      atomWeight (H).holes[j].length m = atomWeight T₀.perimeter (fixedVolume A T₀ n j ts + m) := by
  let ℓ : I → ℕ := fun i => (H).holes[i].length
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hz : ∀ i, 0 < Z (ℓ i) := fun i => Z_pos partitionFunction (hole_length_pos A T₀ n i)
  have hzp := Z_pos partitionFunction T₀.perimeter_pos
  have hprod : ((H).holes.map fun c => Z c.length).prod = ∏ i, Z (ℓ i) := by
    simp only [← List.ofFn_getElem_eq_map, List.prod_ofFn, ℓ, Fin.getElem_fin]
  unfold boltzmannWeight atomWeight fixedVolume
  change ENNReal.ofReal (criticalWeight ^ (H).innerVertices / Z T₀.perimeter *
      ((H).holes.map fun c => Z c.length).prod) *
      (∏ i ∈ (Finset.univ : Finset I).erase j,
        ENNReal.ofReal (criticalWeight ^ (ts i).innerVertices / Z (ℓ i))) *
      ENNReal.ofReal (criticalWeight ^ m / Z (ℓ j)) = _
  have hpnon : 0 ≤ criticalWeight ^ (H).innerVertices / Z T₀.perimeter *
      ∏ i, Z (ℓ i) :=
    mul_nonneg (div_nonneg (pow_nonneg hw.le _) hzp.le)
      (Finset.prod_nonneg fun i _ => (hz i).le)
  have hnon : ∀ i : I, 0 ≤ criticalWeight ^ (ts i).innerVertices / Z (ℓ i) :=
    fun i => div_nonneg (pow_nonneg hw.le _) (hz i).le
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnon i),
    ← ENNReal.ofReal_mul hpnon,
    ← ENNReal.ofReal_mul (mul_nonneg hpnon (Finset.prod_nonneg fun i _ => hnon i)),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [pow_add]
  have hden : (∏ i ∈ (Finset.univ : Finset I).erase j, Z (ℓ i)) ≠ 0 :=
    (Finset.prod_pos fun i _ => hz i).ne'
  field_simp [hden, (hz j).ne', hzp.ne']

/-- At fixed total volume, the marked filling has the counting law at the remaining volume.
Measurability of the mixed event is the local-information input. -/
theorem countingLaw_mixedEvent (hR : ReachableRegions) (hfin : FiniteLaw)
    (j : I) (ts : ℕ → Triangulation) (hts : ∀ i, Finite (ts i).Dart)
    (hper : ∀ i : I, i ≠ j → (ts i).perimeter = (H).holes[i].length)
    (m : ℕ) (B : Set Triangulation) (hB : MeasurableSet B)
    (hE : MeasurableSet (mixedEvent A T₀ n j ts B)) :
    countingLaw (fixedVolume A T₀ n j ts + m) T₀.perimeter (mixedEvent A T₀ n j ts B) =
      countingLaw m (H).holes[j].length B := by
  let p := T₀.perimeter
  let M := fixedVolume A T₀ n j ts + m
  let ℓ : I → ℕ := fun i => (H).holes[i].length
  let D := B ∩ censusEvent m (ℓ j)
  have hD : MeasurableSet D := hB.inter (measurableSet_censusEvent _ _)
  have heq : mixedEvent A T₀ n j ts B ∩ censusEvent M p
      =ᵐ[boltzmann p] mixedEvent A T₀ n j ts D := by
    filter_upwards [ae_finite_perimeter p] with T hT
    have := hT.1
    have he := mem_mixedEvent_census_iff A T₀ n hR (T := T) j ts B m
    change (T ∈ mixedEvent A T₀ n j ts B ∧
        Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = M) = _
    simp only [hT.1, hT.2, true_and]
    exact propext he.symm
  have h := (hfin A T₀ n).2 (fun i => if i = j.val then D else isoClass (ts i)) (by
    intro i
    by_cases hi : i = j.val
    · simpa [hi] using hD
    · simpa [hi] using measurableSet_isoClass _ (hts i))
  change boltzmann p (mixedEvent A T₀ n j ts D) =
    ENNReal.ofReal (boltzmannWeight p H) *
      ∏ i : I, boltzmann (ℓ i) (if i.val = j.val then D else isoClass (ts i)) at h
  rw [← measure_congr heq, boltzmann_inter_census _ _ hE,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)] at h
  have hprod :
      (∏ i ∈ (Finset.univ : Finset I).erase j,
        boltzmann (ℓ i) (if i.val = j.val then D else isoClass (ts i))) =
      ∏ i ∈ (Finset.univ : Finset I).erase j, atomWeight (ℓ i) (ts i).innerVertices := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    rw [ite_eq_right (fun he => hij (Fin.ext he)), boltzmann_isoClass _ _ (hts i),
      ite_eq_left (hper i hij)]
    rfl
  rw [hprod] at h
  simp only [ite_true] at h
  have hDj : boltzmann (ℓ j) D = atomWeight (ℓ j) m * countingLaw m (ℓ j) B :=
    boltzmann_inter_census _ _ hB
  rw [hDj, ← mul_assoc, ← mul_assoc, atomWeight_factor A T₀ n j ts m] at h
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hz := Z_pos partitionFunction T₀.perimeter_pos
  exact (ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (div_pos (pow_pos hw M) hz)).ne' ENNReal.ofReal_ne_top).mp h

/-- At fixed total volume, the marked filling has the uniform law at the remaining volume,
multiplied by the count ratio. -/
theorem uniformLaw_mixedEvent (hR : ReachableRegions) (hfin : FiniteLaw)
    (j : I) (ts : ℕ → Triangulation) (hts : ∀ i, Finite (ts i).Dart)
    (hper : ∀ i : I, i ≠ j → (ts i).perimeter = (H).holes[i].length)
    (m : ℕ) (hm : 0 < (triangulations m (H).holes[j].length).ncard)
    (B : Set Triangulation) (hB : MeasurableSet B)
    (hE : MeasurableSet (mixedEvent A T₀ n j ts B)) :
    uniformLaw (fixedVolume A T₀ n j ts + m) T₀.perimeter (mixedEvent A T₀ n j ts B) =
      ((triangulations m (H).holes[j].length).ncard : ℝ≥0∞) /
        (triangulations (fixedVolume A T₀ n j ts + m) T₀.perimeter).ncard *
        uniformLaw m (H).holes[j].length B := by
  simp only [uniformLaw, Measure.smul_apply, smul_eq_mul,
    countingLaw_mixedEvent A T₀ n hR hfin j ts hts hper m B hB hE]
  let c : ℝ≥0∞ := (triangulations m (H).holes[j].length).ncard
  let d : ℝ≥0∞ := (triangulations (fixedVolume A T₀ n j ts + m) T₀.perimeter).ncard
  let x := countingLaw m (H).holes[j].length B
  change d⁻¹ * x = c / d * (c⁻¹ * x)
  have hc : c * c⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by dsimp [c]; exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _)
  rw [div_eq_mul_inv, show (c * d⁻¹) * (c⁻¹ * x) = (c * c⁻¹) * (d⁻¹ * x) by ac_rfl,
    hc, one_mul]

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
