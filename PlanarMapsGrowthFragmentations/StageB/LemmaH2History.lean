/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary8
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3
public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Stateful
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingHistoryWeights

/-!
# Cycle-weight densities for UIPT peeling histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open MartingaleNode PeelingD2 Proposition3Infinite Proposition3Finite WithHoles

/-- On a deterministic exploration history, the density of the UIPT relative to the
Boltzmann law is the total cycle weight normalized by the initial cycle weight. -/
theorem history_cycle_density (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation)
    (p : ℕ) (hp : 1 ≤ p) (μ : Measure Triangulation) (hμ : IsUIPT p μ) :
    let S := historyEvent A T n
    boltzmann p S * ENNReal.ofReal (A.M n T) = ENNReal.ofReal (cycleWeight p) * μ S := by
  let S := historyEvent A T n
  have hm := measurableSet_filtration_history measurableSet_history A n T
  have he : (fun U => ENNReal.ofReal (A.M n U)) =ᵐ[(boltzmann p).restrict S]
      fun _ => ENNReal.ofReal (A.M n T) :=
    (ae_restrict_iff' (measurableSet_history A T n)).mpr
      (Filter.Eventually.of_forall fun _ hU => congrArg ENNReal.ofReal (M_eq A hU).symm)
  have h := lintegral_M_uipt measurableSet_history uipt_history
    (fun _ => cycleWeight_pos) A p hp μ hμ n hm
  change (∫⁻ U in S, ENNReal.ofReal (A.M n U) ∂boltzmann p) = _ at h
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ] at h
  simpa only [S, Proposition3Infinite.historyEvent,
    mul_comm (ENNReal.ofReal (A.M n T))] using h

/-- The stateful history on the full triangulation space. Its restriction to the finite
monogon support is the Boltzmann history used by the finite trial lemmas. -/
def policyHistory {σ : Type*} (P : StatefulPeeling.Policy σ) (T : Triangulation) (n : ℕ) :
    Set Triangulation :=
  {V | P.SameHistory T V n}

private theorem policyHistory_eq_replay {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) {A : PeelingAlgorithm}
    (hA : ∀ V i, i ≤ n → A.explore V i = (P.run V i).1) :
    policyHistory P T n = Proposition3Infinite.historyEvent A T n := by
  ext V
  change P.SameHistory T V n ↔ (A.explore T n).Same (A.explore V n)
  constructor
  · intro h
    simpa only [hA T n le_rfl, hA V n le_rfl] using h n le_rfl
  · intro h i hi
    have hh := explore_same_of_le reachableRegions A h i hi
    simpa only [hA T i hi, hA V i hi] using hh

/-- Finite-horizon replay makes the full stateful history measurable. -/
theorem measurableSet_policyHistory {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) : MeasurableSet (policyHistory P T n) := by
  obtain ⟨A, hA, _⟩ := StageB.LemmaE2.exists_algorithm_replay P n
  rw [policyHistory_eq_replay P T n hA]
  exact measurableSet_history A T n

/-- The cycle-weight density also applies to the full history of a stateful policy. -/
theorem policy_history_cycle_density {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) (μ : Measure Triangulation) (hμ : IsUIPT 1 μ) :
    let S := policyHistory P T n
    boltzmann 1 S * ENNReal.ofReal
      (((P.run T n).1.holes.map fun c => cycleWeight c.length).sum) =
        ENNReal.ofReal (cycleWeight 1) * μ S := by
  obtain ⟨A, hA, _⟩ := StageB.LemmaE2.exists_algorithm_replay P n
  simpa only [policyHistory_eq_replay P T n hA, PeelingAlgorithm.M, hA T n le_rfl] using
    history_cycle_density A n T 1 le_rfl μ hμ

/-- A stopping history with a specified infinite filling and prescribed finite side classes.
An additional test inside the marked filling factors against the fresh UIPT law. -/
theorem marked_history_restart (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (x : SideClasses A T n j)
    {μ ν : Measure Triangulation} (hμ : IsUIPT T.perimeter μ)
    (hν : IsUIPT (A.explore T n).holes[j].length ν)
    {B : Set Triangulation} (hB : MeasurableSet B) :
    μ (markedEvent A T n j x B) = μ (markedEvent A T n j x univ) * ν B := by
  let hlocal := mixedLocality_of_reachableRegions reachableRegions
  have : IsProbabilityMeasure ν := hν.1
  rw [uipt_markedEvent A T n reachableRegions finiteLaw hlocal j x hμ hν hB,
    uipt_markedEvent A T n reachableRegions finiteLaw hlocal j x hμ hν MeasurableSet.univ,
    measure_univ, mul_one]

/-- The history and filling tests with the infinite filling at the specified hole. -/
def markedFillingEvent (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (B : ℕ → Set Triangulation) : Set Triangulation :=
  fillingEvent A n (A.explore T n)
    (fun i => if i = j.val then B i ∩ {U | ¬ Finite U.Dart} else B i)

private theorem markedUnion_ae_history (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    markedUnion A T n (fun _ => univ) =ᵐ[U T.perimeter]
      Proposition3Infinite.historyEvent A T n := by
  let hlocal := mixedLocality_of_reachableRegions reachableRegions
  have ha := uipt_markedUnion_univ A T n reachableRegions finiteLaw hlocal U hU
  have hm := (infiniteLaw_holds A T n U hU).1
  have : IsProbabilityMeasure (U T.perimeter) := (hU _ T.perimeter_pos).1
  apply ae_eq_of_subset_of_measure_ge _ (hm.trans ha.symm).le
    (measurableSet_markedUnion A T n hlocal _ (fun _ => MeasurableSet.univ)).nullMeasurableSet
    (measure_ne_top _ _)
  exact fun _ h => (markedUnion_subset_fillingEvent A T n _ (fun _ => MeasurableSet.univ) h).1

/-- Filling tests have a measurable representative under the UIPT, obtained by imposing
the unique infinite mark and enumerating the finite side fillings. -/
theorem nullMeasurableSet_uipt_fillingEvent (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    NullMeasurableSet (fillingEvent A n (A.explore T n) B) (U T.perimeter) := by
  let hlocal := mixedLocality_of_reachableRegions reachableRegions
  refine (measurableSet_markedUnion A T n hlocal B hB).nullMeasurableSet.congr ?_
  rw [markedUnion_eq_inter A T n B hB]
  filter_upwards [markedUnion_ae_history A T n U hU] with V hV
  exact propext ⟨fun h => h.2, fun h => ⟨hV.mpr h.1, h⟩⟩

/-- In a history with a unique infinite filling the different choices of mark are
disjoint up to UIPT null sets. -/
theorem aedisjoint_markedFillingEvent (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (j k : Fin (A.explore T n).holes.length) (hjk : j ≠ k)
    (B D : ℕ → Set Triangulation) :
    AEDisjoint (U T.perimeter) (markedFillingEvent A T n j B) (markedFillingEvent A T n k D) := by
  apply measure_mono_null_ae (t := (∅ : Set Triangulation)) _ (measure_empty)
  filter_upwards [markedUnion_ae_history A T n U hU] with V hV
  rintro ⟨hj, hk⟩
  obtain ⟨⟨a, x⟩, hx⟩ := mem_iUnion.mp (hV.mpr hj.1)
  have no_other (i : Fin (A.explore T n).holes.length) (B : ℕ → Set Triangulation)
      (hi : V ∈ markedFillingEvent A T n i B) : i = a := by
    by_contra hne
    have hi' : i.val < (A.explore V n).holes.length := (same_hole_count hi.1) ▸ i.isLt
    have hc := List.getElem?_eq_getElem (l := (A.explore V n).holes) hi'
    obtain ⟨t, ht, hct⟩ := hi.2 i.val _ hc
    obtain ⟨u, hu, hcu⟩ := hx.2 i.val _ hc
    have hne' : i.val ≠ a.val := fun e => hne (Fin.ext e)
    have hti : ¬ Finite t.Dart := by
      change t ∈ (if i.val = i.val then B i ∩ {W | ¬ Finite W.Dart} else B i) at ht
      exact (show t ∈ B i ∩ {W | ¬ Finite W.Dart} by simpa only [ite_true] using ht).2
    have hiu : (x.val ⟨i, hne⟩).rep.Iso u := by
      simpa only [BoltzmannProbability.isoClass, mem_ofPred_eq, Subtype.coe_eta,
        ite_eq_right hne', sideRepresentatives_apply A T n a x.val i hne] using hu
    obtain ⟨e⟩ := Counting.iso_mapIso (Triangulation.isoSetoid.iseqv.trans hiu
      (isFilling_unique hcu hct))
    have inst : Finite (x.val ⟨i, hne⟩).rep.Dart := (RootStep.Census.spec _).1
    exact hti (Finite.of_equiv _ e.darts)
  exact (hjk ((no_other j B hj).trans (no_other k D hk).symm)).elim

/-- The countable marked cylinders with finite representatives cover almost every UIPT
at each finite exploration time. -/
theorem ae_exists_marked_history (A : PeelingAlgorithm) (n p : ℕ) (hp : 1 ≤ p)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) :
    ∀ᵐ V ∂U p, ∃ x : FiniteHistory A n p, ∃ j,
      V ∈ markedFillingEvent A (Quotient.out x).val n j (fun _ => univ) := by
  let I := FiniteHistory A n p
  let T (x : I) := (Quotient.out x).val
  have he (x : I) : markedUnion A (T x) n (fun _ => univ) =ᵐ[U p] historyClass x := by
    have h := markedUnion_ae_history A (T x) n U hU
    have ht : (T x).perimeter = p := (Quotient.out x).property.2
    simpa only [ht, T, Proposition3Infinite.historyEvent, historyClass] using h
  have hAll := ae_all_iff.mpr he
  filter_upwards [hAll, ae_uipt_perimeter measurableSet_history uipt_history A p hp (U p)
    (hU p hp)] with V hV hvp
  obtain ⟨W, hW⟩ := exists_finite_history A n V
  let x : I := Quotient.mk _ ⟨W.val, W.prop.1, W.prop.2.trans hvp⟩
  have hWV : W.val = ((⟨W.val, W.prop.1, W.prop.2.trans hvp⟩ : FinitePolygon p)).val := rfl
  have hx : (A.explore (T x) n).Same (A.explore W.val n) := by
    rw [hWV]
    exact Quotient.exact (Quotient.out_eq x)
  have hc : V ∈ historyClass x :=
    same_trans (valid_of_reachable (explore_reachable A (T x) n)) hx
      (same_symm (valid_of_reachable (explore_reachable A V n))
        (valid_of_reachable (explore_reachable A W.val n)) hW)
  obtain ⟨⟨j, z⟩, hz⟩ := mem_iUnion.mp ((hV x).mpr hc)
  refine ⟨x, j, hz.1, fun i c hc' => ?_⟩
  obtain ⟨t, ht, hfill⟩ := hz.2 i c hc'
  refine ⟨t, ?_, hfill⟩
  by_cases hi : i = j.val
  · have hinf : t ∈ univ ∩ {W | ¬ Finite W.Dart} := by
      simpa only [ite_eq_left hi] using ht
    simpa only [ite_eq_left hi] using hinf
  · simp only [ite_eq_right hi, mem_univ]

/-- Marking a hole replaces the total cycle weight in the history density by the cycle weight
of that hole. Tests in all other fillings use the Boltzmann laws of their respective polygons. -/
theorem marked_filling_density (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (U : ℕ → Measure Triangulation)
    (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) (B : ℕ → Set Triangulation)
    (hB : ∀ i, MeasurableSet (B i)) :
    let p := T.perimeter
    let ℓ : Fin (A.explore T n).holes.length → ℕ := fun i => (A.explore T n).holes[i].length
    U p (markedFillingEvent A T n j B) =
      boltzmann p (Proposition3Infinite.historyEvent A T n) *
        ENNReal.ofReal (cycleWeight (ℓ j) / cycleWeight p) *
          ∏ i, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i) := by
  classical
  intro p ℓ
  let I := Fin (A.explore T n).holes.length
  let S := Proposition3Infinite.historyEvent A T n
  let M := A.M n T
  let Inf : Set Triangulation := {V | ¬ Finite V.Dart}
  let D (i : ℕ) := if i = j.val then B i ∩ Inf else B i
  have hp : 1 ≤ p := T.perimeter_pos
  have hD (i : ℕ) : MeasurableSet (D i) := by
    by_cases hi : i = j.val
    · simpa only [D, ite_eq_left hi] using (hB i).inter measurableSet_infiniteDarts
    · simpa only [D, ite_eq_right hi] using hB i
  have hpos (i : I) : 1 ≤ ℓ i :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
      _ (List.getElem_mem i.isLt))
  have hsum : ∑ i : I, cycleWeight (ℓ i) = M := by
    simp only [M, PeelingAlgorithm.M, ← List.ofFn_getElem_eq_map, List.sum_ofFn,
      ℓ, Fin.getElem_fin]
    rfl
  have hM : 0 < M := by
    rw [← hsum]
    exact Finset.sum_pos (fun i _ => cycleWeight_pos (hpos i)) ⟨j, Finset.mem_univ _⟩
  have hfin : boltzmann (ℓ j) (D j) = 0 := by
    apply measure_mono_null (t := Inf)
    · exact fun V hV => (show V ∈ B (j : ℕ) ∩ Inf by simpa [D] using hV).2
    · have h := (BoltzmannProbability.ae_finite_perimeter (ℓ j)).mono fun _ hv => hv.1
      exact ae_iff.mp h
  have hinf : U (ℓ j) (D j) = U (ℓ j) (B j) := by
    apply measure_congr
    filter_upwards [uipt_ae_infinite (hU _ (hpos j))] with V hV
    exact propext ⟨fun h => (show V ∈ B (j : ℕ) ∩ Inf by simpa [D] using h).1,
      fun h => by simpa [D] using (show V ∈ B (j : ℕ) ∩ Inf from ⟨h, hV⟩)⟩
  have hf := (infiniteLaw_holds A T n U hU).2 D hD
  change U p (markedFillingEvent A T n j B) = U p S *
    ∑ k : I, ENNReal.ofReal (cycleWeight (ℓ k) / ∑ i : I, cycleWeight (ℓ i)) *
      ∏ i : I, if i = k then U (ℓ i) (D i) else boltzmann (ℓ i) (D i) at hf
  rw [hsum, Finset.sum_eq_single j] at hf
  · have hprod :
        (∏ i : I, if i = j then U (ℓ i) (D i) else boltzmann (ℓ i) (D i)) =
          ∏ i : I, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simpa only [ite_true] using hinf
      · have hv : (i : ℕ) ≠ j.val := fun e => hi (Fin.ext e)
        simp only [ite_eq_right hi, D, ite_eq_right hv]
    have hden := history_cycle_density A n T p hp (U p) (hU p hp)
    have h0 := cycleWeight_pos hp
    have hj0 := cycleWeight_pos (hpos j)
    have hratio : U p S * ENNReal.ofReal (cycleWeight (ℓ j) / M) =
        boltzmann p S * ENNReal.ofReal (cycleWeight (ℓ j) / cycleWeight p) := by
      have hh := congrArg (fun x : ℝ≥0∞ =>
        x * ENNReal.ofReal (cycleWeight (ℓ j) / (M * cycleWeight p))) hden
      change boltzmann p S * ENNReal.ofReal M * _ =
        ENNReal.ofReal (cycleWeight p) * U p S * _ at hh
      rw [mul_comm (ENNReal.ofReal (cycleWeight p)) (U p S), mul_assoc,
        mul_assoc (U p S), ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul h0.le] at hh
      have he₁ : M * (cycleWeight (ℓ j) / (M * cycleWeight p)) =
          cycleWeight (ℓ j) / cycleWeight p := by field_simp
      have he₂ : cycleWeight p * (cycleWeight (ℓ j) / (M * cycleWeight p)) =
          cycleWeight (ℓ j) / M := by field_simp
      rw [he₁, he₂] at hh
      exact hh.symm
    rw [hprod, ← mul_assoc, hratio] at hf
    exact hf
  · intro k _ hk
    have hzero : (∏ i : I, if i = k then U (ℓ i) (D i) else boltzmann (ℓ i) (D i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rwa [ite_eq_right (Ne.symm hk)])
    rw [hzero, mul_zero]
  · simp

/-- Without side tests the marked history density is the probability of the history
under the Boltzmann law, weighted by the marked perimeter. -/
theorem marked_filling_univ (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (U : ℕ → Measure Triangulation)
    (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    U T.perimeter (markedFillingEvent A T n j (fun _ => univ)) =
      boltzmann T.perimeter (Proposition3Infinite.historyEvent A T n) *
        ENNReal.ofReal (cycleWeight (A.explore T n).holes[j].length / cycleWeight T.perimeter) := by
  have h := marked_filling_density A T n j U hU _ (fun _ => MeasurableSet.univ)
  have he (i : Fin (A.explore T n).holes.length) :
      (if i = j then U (A.explore T n).holes[i].length univ
        else boltzmann (A.explore T n).holes[i].length univ) = 1 := by
    have hi : 1 ≤ (A.explore T n).holes[i].length :=
      List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
        _ (List.getElem_mem i.isLt))
    have := (hU _ hi).1
    have := boltzmannProbability _ hi
    split <;> exact measure_univ
  dsimp only at h
  simp only [he, Finset.prod_const_one, mul_one] at h
  exact h

/-- The probability multiplier for an ordered peel on a deterministic marked history.
The initial marked hole is the one peeled, and the final marked index is specified. -/
theorem marked_filling_succ (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length) (j : Fin (A.explore T (n + 1)).holes.length)
    {d : T.Dart} (hd : d ∈ (A.explore T n).holes[i]) (hn : A.next T (A.explore T n) = some d)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    let S := markedFillingEvent A T n i (fun _ => univ)
    let S' := markedFillingEvent A T (n + 1) j (fun _ => univ)
    let c := (A.explore T n).holes[i]
    U T.perimeter S' = U T.perimeter S *
      ENNReal.ofReal (eventWeight c.length (event d (after d c)) *
        (cycleWeight (A.explore T (n + 1)).holes[j].length / cycleWeight c.length)) := by
  intro S S' c
  have hc : c ∈ (A.explore T n).holes := List.getElem_mem i.isLt
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  have hq : 1 ≤ c.length := List.length_pos_of_mem hd
  have hp := cycleWeight_pos T.perimeter_pos
  have hf := cycleWeight_pos hq
  have he := eventWeight_nonneg hq (event_admissible hd)
  have hbol :
      boltzmann T.perimeter (Proposition3Infinite.historyEvent A T (n + 1)) =
        boltzmann T.perimeter (Proposition3Infinite.historyEvent A T n) *
          ENNReal.ofReal (eventWeight c.length (event d (after d c))) := by
    change boltzmann T.perimeter {V | (A.explore T (n + 1)).Same (A.explore V (n + 1))} =
      boltzmann T.perimeter {V | (A.explore T n).Same (A.explore V n)} *
        ENNReal.ofReal (eventWeight c.length (event d (after d c)))
    rw [(proposition3_finite reachableRegions A T (n + 1)).1,
      (proposition3_finite reachableRegions A T n).1, explore_succ_of_next A T n hn,
      boltzmannWeight_peel reachableRegions T.perimeter (explore_reachable A T n) hh hd,
      ENNReal.ofReal_mul he, mul_comm]
  rw [marked_filling_univ A T _ j U hU, marked_filling_univ A T _ i U hU, hbol]
  change _ = _ * ENNReal.ofReal (cycleWeight c.length / cycleWeight T.perimeter) * _
  rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul he,
    ← ENNReal.ofReal_mul (div_nonneg hf.le hp.le)]
  congr 2
  field_simp [hf.ne', hp.ne']

/-- A positive ordered outcome in the selected filling can be realized by a finite
representative of the next deterministic layer history. -/
theorem exists_algorithm_outcome (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length) {k : ℕ} (hk : k < (A.explore T n).holes[i].length)
    (hn : A.next T (A.explore T n) = some ((A.explore T n).holes[i][k]))
    (e : Event) (he : 0 < boltzmann (A.explore T n).holes[i].length
      (outcomeEvent (A.explore T n).holes[i].length k e)) :
    ∃ V : Triangulation, Finite V.Dart ∧ V.perimeter = T.perimeter ∧
      (A.explore T n).Same (A.explore V n) ∧ ∃ c : List V.Dart,
        (A.explore V n).holes[i.val]? = some c ∧
          ∃ hc : k < c.length, A.next V (A.explore V n) = some c[k] ∧
            event c[k] (after c[k] c) = e := by
  let c := (A.explore T n).holes[i]
  let B (j : ℕ) := if j = i.val then outcomeEvent c.length k e else univ
  let E := fillingEvent A n (A.explore T n) B
  have hB (j : ℕ) : MeasurableSet (B j) := by
    by_cases h : j = i.val
    · simpa only [B, ite_eq_left h] using measurableSet_outcomeEvent hk e
    · simpa only [B, ite_eq_right h] using MeasurableSet.univ
  have hE : boltzmann T.perimeter E ≠ 0 := by
    change boltzmann T.perimeter (fillingEvent A n (A.explore T n) B) ≠ 0
    rw [boltzmann_fillingEvent reachableRegions A T n B hB]
    apply mul_ne_zero
    · apply (ENNReal.ofReal_pos.mpr ?_).ne'
      unfold boltzmannWeight
      have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
      refine mul_pos (div_pos (pow_pos hw _) (Z_pos T.perimeter_pos)) (List.prod_pos ?_)
      rintro q hq
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      exact Z_pos (List.length_pos_iff.mpr
        ((valid_of_reachable (explore_reachable A T n)).nonempty l hl))
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      by_cases hj : j = i
      · subst j
        simpa only [B, ite_true] using he.ne'
      · have hp : 1 ≤ (A.explore T n).holes[j].length :=
          List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
            _ (List.getElem_mem j.isLt))
        have := boltzmannProbability _ hp
        have hji : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simpa only [B, ite_eq_right hji, measure_univ] using (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  obtain ⟨V, hV, hfin, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hE
    (ae_mono Measure.restrict_le_self (BoltzmannProbability.ae_finite_perimeter T.perimeter))
  obtain ⟨f, hf⟩ := hV.1
  let l := c.map (across f)
  have hl : (A.explore V n).holes[i.val]? = some l := by
    rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
    rfl
  have hk' : k < l.length := by
    rw [show l.length = c.length from List.length_map _]
    exact hk
  obtain ⟨F, hF, hfill⟩ := hV.2 i.val l hl
  obtain ⟨hFp, d, hd, he'⟩ : F ∈ outcomeEvent c.length k e := by
    simpa only [B, ite_true] using hF
  have hFb : k < F.boundary.length := by rwa [length_boundary, hFp]
  have hdc : F.boundary[k] = d := by
    rw [List.getElem?_eq_getElem hFb] at hd
    exact Option.some.inj hd
  refine ⟨V, hfin, hp, ⟨f, hf⟩, l, hl, hk', ?_, ?_⟩
  · rw [A.next_eq T V _ _ f (explore_reachable A T n) (explore_reachable A V n) hf,
      hn]
    simp only [Option.map_some, l, List.getElem_map]
    rfl
  · rw [event_peel_filling reachableRegions (explore_reachable A V n)
      (List.mem_of_getElem? hl) hfill hk' hFb, hdc]
    exact he'

/-- If the filling of a child of a peeled hole is infinite, the filling of its parent
is infinite. This transports the child mark back to the prefix history. -/
theorem infinite_parent_of_peel {T t u : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c c' : List T.Dart} {d : T.Dart}
    (hc : c ∈ H.holes) (hd : d ∈ c) (hc' : c' ∈ peelHole d (after d c))
    (ht : T.IsFilling c t) (hu : T.IsFilling c' u) (hinf : ¬ Finite u.Dart) :
    ¬ Finite t.Dart := by
  intro hfin
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  obtain ⟨G, hG, _, hstep⟩ := exists_peel_filling reachableRegions hH hh ht
  have hd' : d ∈ t.boundary.map G := hG.boundary.symm ▸ hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨_, hnew, hfill⟩ := hstep e he
  obtain ⟨_, hR⟩ := reachableRegions T H hH
  have hmid := (peel_holes_append hR hh hd).symm.trans hnew
  have hmid' : peelHole (G e) (after (G e) c) =
      ((start t.toRootedMap).peel e).holes.map (List.map G) := by
    simpa only [List.append_cancel_left_eq, List.append_cancel_right_eq] using hmid
  rw [hmid'] at hc'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc'
  have hu' := (hfill b hb u).mp hu
  have hreach : ((start t.toRootedMap).peel e).Reachable :=
    .peel _ _ .start ⟨_, List.mem_singleton_self _, he⟩
  obtain ⟨w, hw, _, _, hfw, _⟩ := exists_filling_unique reachableRegions hreach hb
  obtain ⟨iso⟩ := Counting.iso_mapIso (isFilling_unique hw hu')
  have : Finite w.Dart := hfw hfin
  exact hinf (Finite.of_equiv _ iso.darts)

/-- A successor cylinder marked at a child of the peeled hole is contained in the
prefix cylinder marked at the parent. Additional tests on the successor are allowed. -/
theorem marked_filling_succ_subset (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length) (j : Fin (A.explore T (n + 1)).holes.length)
    {d : T.Dart} (hd : d ∈ (A.explore T n).holes[i])
    (hn : A.next T (A.explore T n) = some d)
    {L R : List (List T.Dart)} (hh : (A.explore T n).holes =
      L ++ (A.explore T n).holes[i] :: R)
    (hlo : L.length ≤ j.val)
    (hhi : j.val < L.length +
      (peelHole d (after d (A.explore T n).holes[i])).length)
    (B : ℕ → Set Triangulation) :
    markedFillingEvent A T (n + 1) j B ⊆ markedFillingEvent A T n i (fun _ => univ) := by
  intro V hV
  let c := (A.explore T n).holes[i]
  obtain ⟨f, hf⟩ := hV.1
  let a := across f
  let l := c.map a
  let L' := L.map (List.map a)
  let R' := R.map (List.map a)
  have hpre := explore_isIso_of_le reachableRegions A (Nat.le_succ n) hf
  have hnV := explore_next_eq_of_le reachableRegions A (Nat.le_succ n) hf
  rw [hn, Option.map_some] at hnV
  have hhV : (A.explore V n).holes = L' ++ l :: R' := by
    rw [hpre.holes, hh, List.map_append, List.map_cons]
  have hl : (A.explore V n).holes[i.val]? = some l := by
    rw [hpre.holes, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
    rfl
  have hc : c ∈ (A.explore T n).holes := List.getElem_mem i.isLt
  have hdV : a d ∈ l := List.mem_map_of_mem hd
  have hlen : j.val < (A.explore V (n + 1)).holes.length :=
    (same_hole_count hV.1) ▸ j.isLt
  have hL : L'.length = L.length := List.length_map _
  have hev : event d (after d c) = event (a d) (after (a d) l) := by
    have hs : (A.explore T (n + 1)).Same (A.explore V (n + 1)) := hV.1
    rw [explore_succ_of_next A T n hn, explore_succ_of_next A V n hnV] at hs
    exact (same_peel_iff_event reachableRegions (explore_reachable A T n)
      (explore_reachable A V n) hpre hc hd).mp hs
  have hlen' : (peelHole (a d) (after (a d) l)).length =
      (peelHole d (after d c)).length := by
    have h₁ := replacement_perimeters _ hd _ rfl
    have h₂ := replacement_perimeters _ hdV _ rfl
    have hlc : l.length = c.length := List.length_map _
    rw [hlc, ← hev] at h₂
    simpa only [List.length_map] using congrArg List.length (h₂.trans h₁.symm)
  have hx : j.val < L'.length + (peelHole (a d) (after (a d) l)).length := by
    simpa only [hL, hlen', c] using hhi
  have hlow : L'.length ≤ j.val := hL.symm ▸ hlo
  let child := (A.explore V (n + 1)).holes[j.val]'hlen
  have hchild : child ∈ peelHole (a d) (after (a d) l) := by
    obtain ⟨_, hR⟩ := reachableRegions V _ (explore_reachable A V n)
    have hholes := peel_holes_append hR hhV hdV
    have hindex : j.val - L'.length < (peelHole (a d) (after (a d) l)).length := by omega
    have he : (A.explore V (n + 1)).holes[j.val]? =
        (peelHole (a d) (after (a d) l))[j.val - L'.length]? := by
      rw [explore_succ_of_next A V n hnV, hholes, List.append_assoc,
        List.getElem?_append_right hlow, List.getElem?_append_left hindex]
    rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hindex] at he
    change (A.explore V (n + 1)).holes[j.val]'hlen ∈ _
    rw [Option.some.inj he]
    exact List.getElem_mem hindex
  obtain ⟨u, hu, hfill⟩ := hV.2 j.val child (List.getElem?_eq_getElem hlen)
  have hinf : ¬ Finite u.Dart := by
    change u ∈ (if j.val = j.val then B j ∩ {W | ¬ Finite W.Dart} else B j) at hu
    exact (show u ∈ B j ∩ {W | ¬ Finite W.Dart} by simpa only [ite_true] using hu).2
  refine ⟨⟨f, hpre⟩, fun k q hq => ?_⟩
  obtain ⟨t, ht, _⟩ := exists_filling_unique reachableRegions (explore_reachable A V n)
    (List.mem_of_getElem? hq)
  by_cases hk : k = i.val
  · subst k
    have heq : q = l := Option.some.inj (hq.symm.trans hl)
    subst q
    refine ⟨t, ?_, ht⟩
    simp only [ite_true, Set.mem_inter_iff, Set.mem_univ, true_and]
    exact infinite_parent_of_peel (explore_reachable A V n)
      (List.mem_of_getElem? hl) hdV hchild ht hfill hinf
  · exact ⟨t, by simp only [ite_eq_right hk, Set.mem_univ], ht⟩

/-- A stateful history with a prescribed mark and filling tests. The index is in the
ordered hole list of the reference history. -/
def policyMarkedEvent {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n i : ℕ) (B : ℕ → Set Triangulation) : Set Triangulation :=
  {V ∈ policyHistory P T n | ∀ k c, (P.run V n).1.holes[k]? = some c →
    ∃ t ∈ B k, V.IsFilling c t ∧ (k = i → ¬ Finite t.Dart)}

/-- The marked filling density transfers to stateful policies by finite-horizon replay. -/
theorem policy_marked_density {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) (j : Fin (P.run T n).1.holes.length)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    let p := T.perimeter
    let ℓ : Fin (P.run T n).1.holes.length → ℕ := fun i => (P.run T n).1.holes[i].length
    U p (policyMarkedEvent P T n j B) =
      boltzmann p (policyHistory P T n) *
        ENNReal.ofReal (cycleWeight (ℓ j) / cycleWeight p) *
          ∏ i, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i) := by
  obtain ⟨A, hA, _⟩ := StageB.LemmaE2.exists_algorithm_replay P n
  let j' : Fin (A.explore T n).holes.length :=
    Fin.cast (congrArg (fun H : WithHoles T.toRootedMap => H.holes.length)
      (hA T n le_rfl)).symm j
  have hj : j'.val = j.val := rfl
  have he : policyMarkedEvent P T n j B = markedFillingEvent A T n j' B := by
    ext V
    rw [policyMarkedEvent, mem_ofPred_eq, policyHistory_eq_replay P T n hA, markedFillingEvent,
      fillingEvent, mem_ofPred_eq]
    apply and_congr_right
    intro _
    simp only [hA V n le_rfl, hj]
    constructor <;> intro H k c hc
    · obtain ⟨t, ht, hfill, hinf⟩ := H k c hc
      refine ⟨t, ?_, hfill⟩
      by_cases hk : k = j.val
      · simp only [ite_eq_left hk, Set.mem_inter_iff]
        exact ⟨ht, hinf hk⟩
      · simpa only [ite_eq_right hk] using ht
    · obtain ⟨t, ht, hfill⟩ := H k c hc
      by_cases hk : k = j.val
      · simp only [ite_eq_left hk, Set.mem_inter_iff] at ht
        exact ⟨t, ht.1, hfill, fun _ => ht.2⟩
      · exact ⟨t, by simpa only [ite_eq_right hk] using ht, hfill, fun h => (hk h).elim⟩
  rw [he, policyHistory_eq_replay P T n hA]
  let weight (H : WithHoles T.toRootedMap) (i : Fin H.holes.length) :=
    ENNReal.ofReal (cycleWeight H.holes[i].length / cycleWeight T.perimeter)
  let prod (H : WithHoles T.toRootedMap) (i : Fin H.holes.length) :=
    ∏ k : Fin H.holes.length, if k = i then U H.holes[k].length (B k)
      else boltzmann H.holes[k].length (B k)
  have change_state (H J : WithHoles T.toRootedMap) (h : H = J) (i : Fin J.holes.length) :
      let i' := Fin.cast (congrArg (fun K : WithHoles T.toRootedMap => K.holes.length) h).symm i
      weight H i' = weight J i ∧ prod H i' = prod J i := by
    subst J
    exact ⟨rfl, rfl⟩
  have heq := change_state _ _ (hA T n le_rfl) j
  have hd := marked_filling_density A T n j' U hU B hB
  change _ = _ * weight (P.run T n).1 j * prod (P.run T n).1 j
  change _ = _ * weight (A.explore T n) j' * prod (A.explore T n) j' at hd
  rwa [heq.1, heq.2] at hd

/-- On an unrestricted marked history the weight is just the Boltzmann history weight
times the ratio of the two cycle weights. -/
theorem policy_marked_univ {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) (j : Fin (P.run T n).1.holes.length)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    U T.perimeter (policyMarkedEvent P T n j (fun _ => univ)) =
      boltzmann T.perimeter (policyHistory P T n) *
        ENNReal.ofReal (cycleWeight (P.run T n).1.holes[j].length / cycleWeight T.perimeter) := by
  have h := policy_marked_density P T n j U hU (fun _ => univ) (fun _ => MeasurableSet.univ)
  have he (i : Fin (P.run T n).1.holes.length) :
      (if i = j then U (P.run T n).1.holes[i].length univ
        else boltzmann (P.run T n).1.holes[i].length univ) = 1 := by
    have hi : 1 ≤ (P.run T n).1.holes[i].length :=
      List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T n)).nonempty
        _ (List.getElem_mem i.isLt))
    have := (hU _ hi).1
    have := boltzmannProbability _ (show 0 < (P.run T n).1.holes[i].length from hi)
    split <;> exact measure_univ
  dsimp only at h
  simp only [he, Finset.prod_const_one, mul_one] at h
  exact h

/-- Conditional on the specified spine history, a test in one other hole has its fresh
Boltzmann probability. This applies to the bounded-height volume test on the daughter. -/
theorem policy_marked_side_mass {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n : ℕ) (j i : Fin (P.run T n).1.holes.length) (hij : i ≠ j)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (B : Set Triangulation) (hB : MeasurableSet B) :
    U T.perimeter (policyMarkedEvent P T n j (fun k => if k = i.val then B else univ)) =
      U T.perimeter (policyMarkedEvent P T n j (fun _ => univ)) *
        boltzmann (P.run T n).1.holes[i].length B := by
  let D (k : ℕ) := if k = i.val then B else univ
  have hD (k : ℕ) : MeasurableSet (D k) := by
    by_cases h : k = i.val <;> simp [D, h, hB]
  rw [policy_marked_univ P T n j U hU]
  have h := policy_marked_density P T n j U hU D hD
  dsimp only at h
  rw [Finset.prod_eq_single i] at h
  · simpa only [ite_eq_right hij, D, ite_true] using h
  · intro k _ hki
    have hk : 1 ≤ (P.run T n).1.holes[k].length :=
      List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T n)).nonempty
        _ (List.getElem_mem k.isLt))
    have := (hU _ hk).1
    have := boltzmannProbability _ (show 0 < (P.run T n).1.holes[k].length from hk)
    simp only [D, ite_eq_right (fun e => hki (Fin.ext e))]
    split <;> exact measure_univ
  · simp

/-- The probability multiplier between a realized prefix and successor with specified marks.
For a child of the peeled hole this is the ordered spine transition weight. -/
theorem policy_marked_succ {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) [Finite T.Dart] (n : ℕ)
    (hsteps : ∀ k < n + 1, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (i : Fin (P.run T n).1.holes.length) (j : Fin (P.run T (n + 1)).1.holes.length)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    U T.perimeter (policyMarkedEvent P T (n + 1) j (fun _ => univ)) =
      U T.perimeter (policyMarkedEvent P T n i (fun _ => univ)) *
        (P.selectedWeight T n * ENNReal.ofReal
          (cycleWeight (P.run T (n + 1)).1.holes[j].length /
            cycleWeight (P.run T n).1.holes[i].length)) := by
  rw [policy_marked_univ P T _ j U hU, policy_marked_univ P T _ i U hU, policyHistory,
    P.boltzmann_history_succ T hsteps]
  change _ = (boltzmann T.perimeter {V | P.SameHistory T V n} * _) * _
  have hi : 0 < cycleWeight (P.run T n).1.holes[i].length :=
    cycleWeight_pos (List.length_pos_iff.mpr
      ((valid_of_reachable (P.run_reachable T n)).nonempty _ (List.getElem_mem i.isLt)))
  have hp := cycleWeight_pos T.perimeter_pos
  rw [mul_assoc, mul_assoc, mul_left_comm (ENNReal.ofReal _) (P.selectedWeight T n),
    ← ENNReal.ofReal_mul (div_nonneg hi.le hp.le)]
  congr 2
  field_simp [hi.ne', hp.ne']

/-- Countably many disjoint first histories combine their conditional success bounds. -/
theorem first_history_lower {ι : Type*} [Countable ι] {μ : Measure Triangulation}
    {D E : Set Triangulation} {S : ι → Set Triangulation} {a : ℝ≥0∞}
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : D ≤ᵐ[μ] ⋃ i, S i) (hE : MeasurableSet E)
    (hlocal : ∀ i, μ (S i) * a ≤ μ (S i ∩ E)) :
    μ D * a ≤ μ E := by
  calc
    _ ≤ μ (⋃ i, S i) * a := mul_le_mul_left (measure_mono_ae hcover) a
    _ = ∑' i, μ (S i) * a := by rw [measure_iUnion hd hm, ENNReal.tsum_mul_right]
    _ ≤ ∑' i, μ (S i ∩ E) := ENNReal.tsum_le_tsum hlocal
    _ = μ (⋃ i, S i ∩ E) := by
      rw [measure_iUnion (fun i j h => (hd h).mono inter_subset_left inter_subset_left)
        (fun i => (hm i).inter hE)]
    _ ≤ μ E := measure_mono (iUnion_subset fun _ => inter_subset_right)

/-- First-history summation under the UIPT, with the mark retained in each stopping
cylinder. Only the stopping predicate has to be determined by the unmarked history. -/
theorem marked_first_history_lower (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    {D E : Set Triangulation} (hE : NullMeasurableSet E (U p)) (a : ℝ≥0∞)
    (good : Triangulation → ℕ → Prop)
    (hcover : ∀ᵐ T ∂U p, T ∈ D → ∃ n, good T n)
    (hgood : ∀ T V n, (A.explore T n).Same (A.explore V n) → good T n → good V n)
    (hlower : ∀ n (x : FiniteHistory A n p)
      (j : Fin (A.explore (Quotient.out x).val n).holes.length),
      good (Quotient.out x).val n → (∀ k < n, ¬ good (Quotient.out x).val k) →
        let S := markedFillingEvent A (Quotient.out x).val n j (fun _ => univ)
        U p S * a ≤ U p (S ∩ E)) :
    U p D * a ≤ U p E := by
  classical
  let μ := U p
  let I := {v : Σ n : ℕ, Σ x : FiniteHistory A n p,
      Fin (A.explore (Quotient.out x).val n).holes.length //
    good (Quotient.out v.2.1).val v.1 ∧ ∀ k < v.1, ¬ good (Quotient.out v.2.1).val k}
  let T (v : I) := (Quotient.out v.val.2.1).val
  let S (v : I) := markedFillingEvent A (T v) v.val.1 v.val.2.2 (fun _ => univ)
  have hper (v : I) : (T v).perimeter = p := (Quotient.out v.val.2.1).property.2
  have hm (v : I) : NullMeasurableSet (S v) μ := by
    have hh := nullMeasurableSet_uipt_fillingEvent A (T v) v.val.1 U hU
      (fun i => if i = v.val.2.2.val then univ ∩ {W | ¬ Finite W.Dart} else univ)
      (fun i => by
        by_cases hi : i = v.val.2.2.val
        · simpa only [ite_eq_left hi, Set.univ_inter] using measurableSet_infiniteDarts
        · simp only [ite_eq_right hi, MeasurableSet.univ])
    simpa only [S, μ, markedFillingEvent, hper v] using hh
  have lin {T V : Triangulation} {n : ℕ} (h : (A.explore T n).Same (A.explore V n))
      (hs : good T n ∧ ∀ k < n, ¬ good T k) : good V n ∧ ∀ k < n, ¬ good V k := by
    refine ⟨hgood T V n h hs.1, fun k hk hV => hs.2 k hk ?_⟩
    exact hgood V T k (explore_same_of_le reachableRegions A (same_symm
      (valid_of_reachable (explore_reachable A T n)) (valid_of_reachable
        (explore_reachable A V n)) h) k hk.le) hV
  have hd : Pairwise fun i j : I => AEDisjoint μ (S i) (S j) := by
    intro i j hij
    rcases i with ⟨⟨n, x, l⟩, hx⟩
    rcases j with ⟨⟨m, y, k⟩, hy⟩
    by_cases hnm : n = m
    · subst m
      by_cases hxy : x = y
      · subst y
        have hne : l ≠ k := fun he => hij (by subst k; rfl)
        have hTp : (Quotient.out x).val.perimeter = p := (Quotient.out x).property.2
        simpa only [hTp, μ, S, T] using
          aedisjoint_markedFillingEvent A (Quotient.out x).val n U hU l k hne
            (fun _ => univ) (fun _ => univ)
      · apply Disjoint.aedisjoint
        exact (historyClass_pairwiseDisjoint A n p hxy).mono
          (fun _ h => h.1) (fun _ h => h.1)
    · apply Disjoint.aedisjoint
      apply Set.disjoint_left.mpr
      intro V hV hV'
      have hn := lin (show (A.explore (Quotient.out x).val n).Same (A.explore V n) from hV.1) hx
      have hm' := lin (show (A.explore (Quotient.out y).val m).Same (A.explore V m) from hV'.1) hy
      rcases lt_or_gt_of_ne hnm with h | h
      · exact hm'.2 n h hn.1
      · exact hn.2 m h hm'.1
  have hall := ae_all_iff.mpr (fun n => ae_exists_marked_history A n p hp U hU)
  have hD : D ≤ᵐ[μ] ⋃ v, S v := by
    filter_upwards [hcover, hall] with V hV hmark hVD
    let n := Nat.find (hV hVD)
    obtain ⟨x, i, hx⟩ := hmark n
    have hs : good V n ∧ ∀ k < n, ¬ good V k :=
      ⟨Nat.find_spec (hV hVD), fun k hk => Nat.find_min (hV hVD) hk⟩
    have hb := lin (same_symm (valid_of_reachable (explore_reachable A (Quotient.out x).val n))
      (valid_of_reachable (explore_reachable A V n)) hx.1) hs
    exact mem_iUnion.mpr ⟨⟨⟨n, x, i⟩, hb⟩, hx⟩
  have hl (v : I) : μ (S v) * a ≤ μ (S v ∩ E) :=
    hlower v.val.1 v.val.2.1 v.val.2.2 v.property.1 v.property.2
  calc
    _ ≤ μ (⋃ v, S v) * a := mul_le_mul_left (measure_mono_ae hD) a
    _ = ∑' v, μ (S v) * a := by rw [measure_iUnion₀ hd hm, ← ENNReal.tsum_mul_right]
    _ ≤ ∑' v, μ (S v ∩ E) := ENNReal.tsum_le_tsum hl
    _ = μ (⋃ v, S v ∩ E) := by
      rw [measure_iUnion₀ (fun i j h => (hd h).mono inter_subset_left inter_subset_left)
        (fun i => (hm i).inter hE)]
    _ ≤ μ E := measure_mono (iUnion_subset fun _ => inter_subset_right)

end LemmaH2
end PlanarMapsGrowthFragmentations
