/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteLimit
public import PlanarMapsGrowthFragmentations.Counting.RootStepClose
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Disjoint UIPT filling events for Proposition 3
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation BoltzmannProbability RootStep PeelingD2 Counting

/-- The UIPT has infinitely many darts almost surely, since the finite triangulations
are covered by the countably many finite census classes. -/
theorem uipt_ae_infinite {p : ℕ} {μ : Measure Triangulation} (hμ : IsUIPT p μ) :
    ∀ᵐ T ∂μ, ¬ Finite T.Dart := by
  apply ae_iff.mpr
  have hc : {T : Triangulation | ¬ ¬ Finite T.Dart} ⊆
      ⋃ q : ℕ, ⋃ x : Census q, isoClass x.rep := by
    intro T hT
    obtain ⟨x, hx⟩ := Census.exists_rep T (not_not.mp hT) rfl
    exact mem_iUnion.mpr ⟨T.perimeter, mem_iUnion.mpr ⟨x, hx⟩⟩
  apply measure_mono_null hc
  apply measure_iUnion_null
  intro q
  apply measure_iUnion_null
  intro x
  let := x.spec.1
  exact uipt_isoClass_eq_zero hμ x.rep

/-- The set of infinite triangulations is measurable. -/
theorem measurableSet_infiniteDarts : MeasurableSet {T : Triangulation | ¬ Finite T.Dart} := by
  have heq : {T : Triangulation | Finite T.Dart} =
      ⋃ q : ℕ, {T : Triangulation | Finite T.Dart ∧ T.perimeter = q} := by
    ext T
    simp
  exact (heq ▸ MeasurableSet.iUnion measurableSet_finite_perimeter).compl

variable (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)

local notation "H" => A.explore T₀ n
local notation "I" => Fin (List.length (WithHoles.holes (A.explore T₀ n)))

/-- The family of finite census classes in the holes other than the marked one. -/
abbrev SideClasses (j : I) := ∀ i : {i : I // i ≠ j}, Census (H).holes[i.val].length

/-- Read the prescribed side classes as triangulations indexed by natural numbers. -/
noncomputable def sideRepresentatives (j : I) (x : SideClasses A T₀ n j) (i : ℕ) :
    Triangulation :=
  if hi : i < (H).holes.length then
    if hj : (⟨i, hi⟩ : I) ≠ j then x ⟨⟨i, hi⟩, hj⟩ |>.rep else singleEdge
  else singleEdge

theorem sideRepresentatives_finite (j : I) (x : SideClasses A T₀ n j) (i : ℕ) :
    Finite (sideRepresentatives A T₀ n j x i).Dart := by
  unfold sideRepresentatives
  split
  · split
    · exact (Census.spec _).1
    · exact (show Finite Bool from inferInstance)
  · exact (show Finite Bool from inferInstance)

theorem sideRepresentatives_apply (j : I) (x : SideClasses A T₀ n j)
    (i : I) (hi : i ≠ j) :
    sideRepresentatives A T₀ n j x i = (x ⟨i, hi⟩).rep := by
  rw [sideRepresentatives, dite_eq_left i.isLt, dite_eq_left hi]

theorem sideRepresentatives_perimeter (j : I) (x : SideClasses A T₀ n j)
    (i : I) (hi : i ≠ j) :
    (sideRepresentatives A T₀ n j x i).perimeter = (H).holes[i].length := by
  rw [sideRepresentatives_apply A T₀ n j x i hi]
  exact (Census.spec _).2.1

/-- The event with one infinite marked filling and prescribed finite classes elsewhere. -/
def markedEvent (j : I) (x : SideClasses A T₀ n j) (B : Set Triangulation) :
    Set Triangulation :=
  mixedEvent A T₀ n j (sideRepresentatives A T₀ n j x)
    (B ∩ {T : Triangulation | ¬ Finite T.Dart})

/-- The infinite mark does not change the marked filling mass in the UIPT limit. -/
theorem uipt_markedEvent (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (j : I) (x : SideClasses A T₀ n j)
    {μ ν : Measure Triangulation} (hμ : IsUIPT T₀.perimeter μ)
    (hν : IsUIPT (H).holes[j].length ν) {B : Set Triangulation} (hB : MeasurableSet B) :
    μ (markedEvent A T₀ n j x B) =
      mixedCoefficient A T₀ n j (sideRepresentatives A T₀ n j x) * ν B := by
  rw [markedEvent, uipt_mixedEvent A T₀ n hR hfin hlocal j _
    (sideRepresentatives_finite A T₀ n j x) (sideRepresentatives_perimeter A T₀ n j x)
    hμ hν (hB.inter measurableSet_infiniteDarts)]
  congr 1
  apply measure_congr
  filter_upwards [uipt_ae_infinite hν] with T ht
  exact propext ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩

/-- At fixed history, the events with an infinite marked filling and finite side
classes are pairwise disjoint. -/
theorem pairwiseDisjoint_markedEvent (B : ℕ → Set Triangulation) :
    Pairwise (fun a b : Σ j : I, SideClasses A T₀ n j =>
      Disjoint (markedEvent A T₀ n a.1 a.2 (B a.1))
        (markedEvent A T₀ n b.1 b.2 (B b.1))) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ hne
  apply Set.disjoint_left.mpr
  intro T hx hy
  have index (i : I) : i.val < (A.explore T n).holes.length :=
    (same_hole_count hx.1) ▸ i.isLt
  have atHole (i : I) : ∃ c, (A.explore T n).holes[i.val]? = some c :=
    ⟨_, List.getElem?_eq_getElem (index i)⟩
  by_cases hjk : j = k
  · subst k
    apply hne
    congr 1
    funext i
    obtain ⟨c, hc⟩ := atHole i.val
    obtain ⟨u, hu, hcu⟩ := hx.2 i.val c hc
    obtain ⟨v, hv, hcv⟩ := hy.2 i.val c hc
    have hi : i.val.val ≠ j.val := fun h => i.property (Fin.ext h)
    have hxu : (x i).rep.Iso u := by
      simpa only [isoClass, mem_ofPred_eq, Subtype.coe_eta, ite_eq_right hi,
        sideRepresentatives_apply A T₀ n j x i.val i.property] using hu
    have hyv : (y i).rep.Iso v := by
      simpa only [isoClass, mem_ofPred_eq, Subtype.coe_eta, ite_eq_right hi,
        sideRepresentatives_apply A T₀ n j y i.val i.property] using hv
    exact Census.eq_of_iso (isoSetoid.iseqv.trans hxu
      (isoSetoid.iseqv.trans (isFilling_unique hcu hcv) (isoSetoid.iseqv.symm hyv)))
  · obtain ⟨c, hc⟩ := atHole j
    obtain ⟨u, hu, hcu⟩ := hx.2 j c hc
    obtain ⟨v, hv, hcv⟩ := hy.2 j c hc
    have hu' : ¬ Finite u.Dart := (show u ∈ B j ∩ {T | ¬ Finite T.Dart} by simpa using hu).2
    have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    have hv' : (sideRepresentatives A T₀ n k y j).Iso v := by
      simpa only [isoClass, mem_ofPred_eq, ite_eq_right hjk'] using hv
    obtain ⟨e⟩ := iso_mapIso (isoSetoid.iseqv.trans hv' (isFilling_unique hcv hcu))
    let := sideRepresentatives_finite A T₀ n k y j
    exact hu' (Finite.of_equiv _ e.darts)

/-- The multiplicative change of measure for the mark at a given hole. -/
noncomputable def markFactor (j : I) : ℝ≥0∞ :=
  ENNReal.ofReal (cycleWeight (H).holes[j].length / cycleWeight T₀.perimeter)

private theorem positive_Z (i : I) : 0 < Z (H).holes[i].length :=
  Z_pos partitionFunction (List.length_pos_iff.mpr
    ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _ (List.getElem_mem i.isLt)))

/-- The UIPT coefficient is the Boltzmann mass for the prescribed side classes
multiplied by the change-of-measure factor for the mark. -/
theorem mixedCoefficient_eq_boltzmann (hfin : FiniteLaw) (j : I) (x : SideClasses A T₀ n j) :
    mixedCoefficient A T₀ n j (sideRepresentatives A T₀ n j x) =
      markFactor A T₀ n j * boltzmann T₀.perimeter
        (mixedEvent A T₀ n j (sideRepresentatives A T₀ n j x) univ) := by
  let ts := sideRepresentatives A T₀ n j x
  let p := T₀.perimeter
  let q := (H).holes[j].length
  let d := fixedVolume A T₀ n j ts
  let P := ∏ i ∈ (Finset.univ : Finset I).erase j,
    atomWeight (H).holes[i].length (ts i).innerVertices
  have hp : 0 < Z p := Z_pos partitionFunction T₀.perimeter_pos
  have hq : 0 < Z q := positive_Z A T₀ n j
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hC (r : ℕ) (hr : 0 < r) : 0 < C r := by
    unfold C
    have : 0 < (r : ℝ) := by exact_mod_cast hr
    positivity
  have hCp := hC p T₀.perimeter_pos
  have hCq := hC q (List.length_pos_iff.mpr
    ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _ (List.getElem_mem j.isLt)))
  have hmeas : ∀ i : ℕ, MeasurableSet (if i = j.val then univ else isoClass (ts i)) := by
    intro i
    by_cases hi : i = j.val
    · simp [hi]
    · simpa [hi] using measurableSet_isoClass _ (sideRepresentatives_finite A T₀ n j x i)
  have he := (hfin A T₀ n).2 _ hmeas
  change boltzmann p (mixedEvent A T₀ n j ts univ) = ENNReal.ofReal (boltzmannWeight p H) *
    ∏ i : I, boltzmann (H).holes[i].length (if i.val = j.val then univ else isoClass (ts i)) at he
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)] at he
  have heP : (∏ i ∈ (Finset.univ : Finset I).erase j,
      boltzmann (H).holes[i].length (if i.val = j.val then univ else isoClass (ts i))) = P := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    rw [ite_eq_right (fun h => hij (Fin.ext h)), boltzmann_isoClass _ _
      (sideRepresentatives_finite A T₀ n j x i),
      ite_eq_left (sideRepresentatives_perimeter A T₀ n j x i hij)]
    rfl
  have : IsProbabilityMeasure (boltzmann q) :=
    boltzmannProbability _ (List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _ (List.getElem_mem j.isLt)))
  simp only [heP, ite_true] at he
  change boltzmann p (mixedEvent A T₀ n j ts univ) =
    ENNReal.ofReal (boltzmannWeight p H) * (P * boltzmann q univ) at he
  rw [measure_univ, mul_one] at he
  have hf := atomWeight_factor A T₀ n j ts 0
  change ENNReal.ofReal (boltzmannWeight p H) * P * atomWeight q 0 = atomWeight p (d + 0) at hf
  have hmass : ENNReal.ofReal (boltzmannWeight p H) * P =
      ENNReal.ofReal (criticalWeight ^ d * Z q / Z p) := by
    apply (ENNReal.mul_left_inj
      (ENNReal.ofReal_pos.mpr (div_pos (pow_pos hw 0) hq)).ne' ENNReal.ofReal_ne_top).mp
    change ENNReal.ofReal (boltzmannWeight p H) * P * atomWeight q 0 =
      ENNReal.ofReal (criticalWeight ^ d * Z q / Z p) * atomWeight q 0
    rw [hf]
    simp only [atomWeight, pow_zero, Nat.add_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hp.ne', hq.ne']
  change ENNReal.ofReal (criticalWeight ^ d * C q / C p) =
    ENNReal.ofReal (C q / Z q / (C p / Z p)) * boltzmann p (mixedEvent A T₀ n j ts univ)
  rw [he, hmass, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hp.ne', hq.ne', hCp.ne']

/-- The prescribed side classes that pass all the requested side-filling tests. -/
abbrev AcceptedSideClasses (j : I) (B : ℕ → Set Triangulation) :=
  {x : SideClasses A T₀ n j // ∀ i : {i : I // i ≠ j}, (x i).rep ∈ B i.val}

/-- The event testing the side fillings while leaving the marked filling unrestricted. -/
def sideEvent (j : I) (B : ℕ → Set Triangulation) : Set Triangulation :=
  fillingEvent A n H (fun i => if i = j.val then univ else B i)

private theorem sideEvents_ae_partition (hR : ReachableRegions)
    (j : I) (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    sideEvent A T₀ n j B =ᵐ[boltzmann T₀.perimeter]
      ⋃ x : AcceptedSideClasses A T₀ n j B,
        mixedEvent A T₀ n j (sideRepresentatives A T₀ n j x.val) univ := by
  filter_upwards [ae_finite_perimeter T₀.perimeter] with T hT
  apply propext
  simp only [mem_iUnion]
  constructor
  · intro hm
    let J := A.explore T n
    have hlen : (H).holes.length = J.holes.length := same_hole_count hm.1
    have hex (i : {i : I // i ≠ j}) : ∃ x : Census (H).holes[i.val].length,
        x.rep ∈ B i.val ∧ ∃ c, J.holes[i.val.val]? = some c ∧ T.IsFilling c x.rep := by
      have hi : i.val.val < J.holes.length := hlen ▸ i.val.isLt
      let c := J.holes[i.val.val]
      have hc : J.holes[i.val.val]? = some c := List.getElem?_eq_getElem hi
      obtain ⟨t, ht, hct⟩ := hm.2 i.val c hc
      have htB : t ∈ B i.val := by
        simpa [show i.val.val ≠ j.val from fun he => i.property (Fin.ext he)] using ht
      obtain ⟨u, hu, -, -, huf, -⟩ := exists_filling_unique hR (explore_reachable A T n)
        (List.mem_of_getElem? hc)
      obtain ⟨e⟩ := iso_mapIso (isFilling_unique hu hct)
      let := huf hT.1
      have htfin : Finite t.Dart := Finite.of_equiv _ e.darts
      have htper : t.perimeter = (H).holes[i.val].length := by
        rw [isFilling_perimeter hct]
        have he := congrArg (fun l : List ℕ => l[i.val.val]?) (same_perimeters hm.1)
        change _ = (H).holes[i.val].length
        have hc' : (A.explore T n).holes[i.val.val]? = some c := hc
        simpa only [List.getElem?_map, List.getElem?_eq_getElem i.val.isLt, hc',
          Option.map_some, Option.some.injEq, Fin.getElem_fin] using he.symm
      obtain ⟨x, hx⟩ := Census.exists_rep t htfin htper
      exact ⟨x, (mem_iff_of_measurableSet (hB i.val) hx).mpr htB, c, hc,
        isFilling_of_iso hct (isoSetoid.iseqv.symm hx)⟩
    let x : SideClasses A T₀ n j := fun i => (hex i).choose
    refine ⟨⟨x, fun i => (hex i).choose_spec.1⟩, hm.1, ?_⟩
    intro i c hc
    by_cases hij : i = j.val
    · obtain ⟨t, -, ht⟩ := hm.2 i c hc
      exact ⟨t, by simp [hij], ht⟩
    · have hi : i < (H).holes.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp hc).choose
      let k : I := ⟨i, hi⟩
      have hk : k ≠ j := fun h => hij (congrArg Fin.val h)
      obtain ⟨d, hd, hdx⟩ := (hex ⟨k, hk⟩).choose_spec.2
      have hdc : d = c := Option.some.inj (hd.symm.trans hc)
      subst d
      refine ⟨(x ⟨k, hk⟩).rep, ?_, hdx⟩
      have hr := sideRepresentatives_apply A T₀ n j x k hk
      change _ ∈ (if i = j.val then univ else isoClass (sideRepresentatives A T₀ n j x i))
      simp only [ite_eq_right hij]
      change (x ⟨k, hk⟩).rep ∈ isoClass (sideRepresentatives A T₀ n j x k)
      rw [hr]
      exact isoSetoid.iseqv.refl _
  · rintro ⟨x, hx⟩
    refine ⟨hx.1, ?_⟩
    intro i c hc
    obtain ⟨t, ht, hct⟩ := hx.2 i c hc
    refine ⟨t, ?_, hct⟩
    by_cases hij : i = j.val
    · simp [hij]
    · have hi : i < (H).holes.length :=
        (same_hole_count hx.1).symm ▸ (List.getElem?_eq_some_iff.mp hc).choose
      let k : I := ⟨i, hi⟩
      have hk : k ≠ j := fun he => hij (congrArg Fin.val he)
      have hr := sideRepresentatives_apply A T₀ n j x.val k hk
      have hxt : (sideRepresentatives A T₀ n j x.val k).Iso t := by
        simpa only [ite_eq_right hij, isoClass, mem_ofPred_eq] using ht
      rw [hr] at hxt
      simpa only [ite_eq_right hij] using (mem_iff_of_measurableSet (hB i) hxt).mp
        (x.property ⟨k, hk⟩)

private theorem pairwiseDisjoint_sideClasses (j : I) (B : ℕ → Set Triangulation) :
    Pairwise (fun x y : AcceptedSideClasses A T₀ n j B =>
      Disjoint (mixedEvent A T₀ n j (sideRepresentatives A T₀ n j x.val) univ)
        (mixedEvent A T₀ n j (sideRepresentatives A T₀ n j y.val) univ)) := by
  intro x y hne
  apply Set.disjoint_left.mpr
  intro T hx hy
  apply hne
  apply Subtype.ext
  funext i
  have hi : i.val.val < (A.explore T n).holes.length :=
    (same_hole_count hx.1) ▸ i.val.isLt
  have hc := List.getElem?_eq_getElem (l := (A.explore T n).holes) hi
  obtain ⟨u, hu, hcu⟩ := hx.2 i.val _ hc
  obtain ⟨v, hv, hcv⟩ := hy.2 i.val _ hc
  have hij : i.val.val ≠ j.val := fun he => i.property (Fin.ext he)
  have hxu : (x.val i).rep.Iso u := by
    simpa only [isoClass, mem_ofPred_eq, Subtype.coe_eta, ite_eq_right hij,
      sideRepresentatives_apply A T₀ n j x.val i.val i.property] using hu
  have hyv : (y.val i).rep.Iso v := by
    simpa only [isoClass, mem_ofPred_eq, Subtype.coe_eta, ite_eq_right hij,
      sideRepresentatives_apply A T₀ n j y.val i.val i.property] using hv
  exact Census.eq_of_iso (isoSetoid.iseqv.trans hxu
    (isoSetoid.iseqv.trans (isFilling_unique hcu hcv) (isoSetoid.iseqv.symm hyv)))

/-- The union of the disjoint events in which exactly one filling is infinite,
and all fillings pass the requested tests. -/
def markedUnion (B : ℕ → Set Triangulation) : Set Triangulation :=
  ⋃ a : Σ j : I, AcceptedSideClasses A T₀ n j B,
    markedEvent A T₀ n a.1 a.2.val (B a.1)

/-- The marked union is contained in the original filling event. -/
theorem markedUnion_subset_fillingEvent (B : ℕ → Set Triangulation)
    (hB : ∀ i, MeasurableSet (B i)) :
    markedUnion A T₀ n B ⊆ fillingEvent A n H B := by
  intro T hT
  obtain ⟨⟨j, x⟩, hx⟩ := mem_iUnion.mp hT
  refine ⟨hx.1, ?_⟩
  intro i c hc
  obtain ⟨t, ht, hct⟩ := hx.2 i c hc
  refine ⟨t, ?_, hct⟩
  by_cases hij : i = j.val
  · subst i
    exact (show t ∈ B j ∩ {T | ¬ Finite T.Dart} by simpa using ht).1
  · have hi : i < (H).holes.length :=
      (same_hole_count hx.1).symm ▸ (List.getElem?_eq_some_iff.mp hc).choose
    let k : I := ⟨i, hi⟩
    have hk : k ≠ j := fun he => hij (congrArg Fin.val he)
    have ht' : (sideRepresentatives A T₀ n j x.val k).Iso t := by
      simpa only [ite_eq_right hij, isoClass, mem_ofPred_eq] using ht
    rw [sideRepresentatives_apply A T₀ n j x.val k hk] at ht'
    exact (mem_iff_of_measurableSet (hB i) ht').mp (x.property ⟨k, hk⟩)

/-- Summing the disjoint marked events yields their total contribution to the UIPT law. -/
theorem uipt_markedUnion (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    U T₀.perimeter (markedUnion A T₀ n B) =
      ∑ j : I, markFactor A T₀ n j * U (H).holes[j].length (B j) *
        boltzmann T₀.perimeter (sideEvent A T₀ n j B) := by
  classical
  have hp := hU _ T₀.perimeter_pos
  have hq (j : I) : IsUIPT (H).holes[j].length (U (H).holes[j].length) :=
    hU _ (List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _ (List.getElem_mem j.isLt)))
  have meas (j : I) (x : SideClasses A T₀ n j) (D : Set Triangulation)
      (hD : MeasurableSet D) :
      MeasurableSet (mixedEvent A T₀ n j (sideRepresentatives A T₀ n j x) D) :=
    (hlocal A T₀ n j _ (sideRepresentatives_finite A T₀ n j x)
      (sideRepresentatives_perimeter A T₀ n j x)).1 D hD
  have hd : Pairwise (fun a b : Σ j : I, AcceptedSideClasses A T₀ n j B =>
      Disjoint (markedEvent A T₀ n a.1 a.2.val (B a.1))
        (markedEvent A T₀ n b.1 b.2.val (B b.1))) := by
    let f : (Σ j : I, AcceptedSideClasses A T₀ n j B) → (Σ j : I, SideClasses A T₀ n j) :=
      fun a => ⟨a.1, a.2.val⟩
    have hfi : Function.Injective f := by
      rintro ⟨j, x⟩ ⟨k, y⟩ h
      have hj : j = k := congrArg Sigma.fst h
      subst k
      exact congrArg (Sigma.mk j) (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    exact (pairwiseDisjoint_markedEvent A T₀ n B).comp_of_injective hfi
  rw [markedUnion, measure_iUnion hd (fun a => meas a.1 a.2.val _
    ((hB a.1).inter measurableSet_infiniteDarts)), ENNReal.tsum_sigma', tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [uipt_markedEvent A T₀ n hR hfin hlocal j _ hp (hq j) (hB j),
    mixedCoefficient_eq_boltzmann A T₀ n hfin j]
  have hpartition := measure_congr (sideEvents_ae_partition A T₀ n hR j B hB)
  rw [measure_iUnion (pairwiseDisjoint_sideClasses A T₀ n j B)
    (fun x => meas j x.val _ MeasurableSet.univ)] at hpartition
  rw [hpartition, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  ac_rfl

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
