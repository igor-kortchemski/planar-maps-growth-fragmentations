/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma14
public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel

/-!
# Union bounds for the fillings of final holes
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace T2b

open PeelingAlgorithm PeelingD2 WithHoles Proposition3Finite MartingaleNode

private theorem stop_eq_iff (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    A.stopTime T = n ↔ A.next T (A.explore T n) = none ∧
      ∀ i < n, A.next T (A.explore T i) ≠ none := by
  classical
  unfold stopTime firstTime
  split_ifs with h
  · let P (i : ℕ) := A.next T (A.explore T i) = none
    let : DecidablePred P := fun i => Classical.propDecidable (P i)
    change ((Nat.find (p := P) h : ℕ) : WithTop ℕ) = (n : WithTop ℕ) ↔ _
    constructor
    · intro he
      have he' : Nat.find (p := P) h = n :=
        WithTop.coe_inj.mp (show WithTop.some (Nat.find (p := P) h) = WithTop.some n from he)
      subst n
      exact ⟨Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
    · intro hn
      exact congrArg (fun k : ℕ => (k : WithTop ℕ))
        (le_antisymm (Nat.find_min' (p := P) h hn.1)
          (le_of_not_gt fun hi => hn.2 _ hi (Nat.find_spec h)))
  · simp [show A.next T (A.explore T n) ≠ none from fun hn => h ⟨n, hn⟩]

private theorem stop_eq_of_same (A : PeelingAlgorithm) {T U : Triangulation} {n : ℕ}
    (h : (A.explore T n).Same (A.explore U n)) (ht : A.stopTime T = n) :
    A.stopTime U = n := by
  have hn (i : ℕ) (hi : i ≤ n) :
      A.next T (A.explore T i) = none ↔ A.next U (A.explore U i) = none := by
    obtain ⟨f, hf⟩ := explore_same_of_le reachableRegions A h i hi
    rw [A.next_eq T U _ _ _ (explore_reachable A T i) (explore_reachable A U i) hf]
    cases A.next T (A.explore T i) <;> simp
  rw [stop_eq_iff] at ht ⊢
  exact ⟨(hn n le_rfl).mp ht.1, fun i hi => (hn i hi.le).not.mp (ht.2 i hi)⟩

private abbrev FinalHistory (A : PeelingAlgorithm) (p : ℕ) :=
  Σ n : ℕ, {x : FiniteHistory A n p // A.stopTime (Quotient.out x).val = n}

private def finalClass {A : PeelingAlgorithm} {p : ℕ} (x : FinalHistory A p) : Set Triangulation :=
  historyClass x.2.val

private theorem stop_eq_of_mem_finalClass {A : PeelingAlgorithm} {p : ℕ} {x : FinalHistory A p}
    {T : Triangulation} (hT : T ∈ finalClass x) : A.stopTime T = x.1 :=
  stop_eq_of_same A hT x.2.property

private theorem finalClass_disjoint (A : PeelingAlgorithm) (p : ℕ) :
    Pairwise (fun x y : FinalHistory A p => Disjoint (finalClass x) (finalClass y)) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro T hx hy
  obtain ⟨n, x⟩ := x
  obtain ⟨m, y⟩ := y
  have hn : n = m := WithTop.coe_inj.mp ((stop_eq_of_mem_finalClass hx).symm.trans
    (stop_eq_of_mem_finalClass hy))
  subst m
  exact (Set.disjoint_left.mp (historyClass_pairwiseDisjoint A n p
    (fun h => hxy (congrArg (Sigma.mk n) (Subtype.ext h))))) hx hy

private theorem ae_mem_finalClass (A : PeelingAlgorithm) (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, T ∈ ⋃ x : FinalHistory A p, finalClass x := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p, ae_stopTime_lt_top A p] with T ht hs
  have ht' : A.stopTime T ≠ ⊤ := ne_of_lt hs
  lift A.stopTime T to ℕ using ht' with n hn
  let x : FiniteHistory A n p := Quotient.mk _ ⟨T, ht⟩
  have hx : (A.explore (Quotient.out x).val n).Same (A.explore T n) :=
    Quotient.exact (Quotient.out_eq x)
  have he := stop_eq_of_same A (same_symm (valid_of_reachable (explore_reachable A _ _))
    (valid_of_reachable (explore_reachable A _ _)) hx) hn.symm
  exact Set.mem_iUnion.mpr ⟨⟨n, ⟨x, he⟩⟩, hx⟩

/-- At a finite stopping time every final hole has perimeter strictly below the cutoff. -/
theorem final_hole_lt (A : PeelingAlgorithm) {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {T : Triangulation} (ht : A.stopTime T < ⊤) {c : List T.Dart} (hc : c ∈ (A.final T).holes) :
    (c.length : ℝ) < b := by
  have ht' := ne_of_lt ht
  lift A.stopTime T to ℕ using ht' with n hn
  have h := hA T n
  dsimp only at h
  rw [(stop_eq_iff A T n).mp hn.symm |>.1] at h
  change (A.explore T n).holes.filter (fun c => decide (b ≤ (c.length : ℝ))) = [] at h
  change c ∈ (A.exploreAt T (A.stopTime T)).holes at hc
  rw [← hn] at hc
  by_contra! hle
  have hm : c ∈ (A.explore T n).holes.filter (fun c => decide (b ≤ (c.length : ℝ))) :=
    List.mem_filter.mpr ⟨hc, decide_eq_true_eq.mpr hle⟩
  rw [h] at hm
  exact List.not_mem_nil hm

/-- The expected sum of squares of the final perimeters is at most `18 p²`. -/
theorem final_perimeter_sq (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) :
    (∫⁻ T, (((A.final T).holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum) ∂boltzmann p) ≤
      ENNReal.ofReal (18 * (p : ℝ) ^ 2) := by
  obtain ⟨hn, hz, hm⟩ := volume_martingale_of_weights measurableSet_history
    (fun _ => K1Weights.volumeWeight_pos) (fun _ => K1Weights.volumeWeight_mean partitionFunction)
    A p hp
  convert lintegral_final_perimeter_sq_le A p hp hm hn hz (a := 1 / 6) (b := 3)
    (by norm_num) (fun _ h => (K1Weights.volumeWeight_comparison h).1)
    (fun _ h => (K1Weights.volumeWeight_comparison h).2) using 1
  norm_num

private theorem measure_one_hole (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length) (B : Set Triangulation) (hB : MeasurableSet B) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    let E := {U ∈ S | ∃ c, (A.explore U n).holes[i.val]? = some c ∧
      ∃ t ∈ B, U.IsFilling c t}
    boltzmann T.perimeter E ≤
      boltzmann T.perimeter S * boltzmann ((A.explore T n).holes[i]).length B := by
  classical
  let C (j : ℕ) := if j = i.val then B else Set.univ
  have hC (j : ℕ) : MeasurableSet (C j) := by
    dsimp [C]
    split
    · exact hB
    · exact MeasurableSet.univ
  have h := (proposition3_finite reachableRegions A T n).2 C hC
  dsimp only at h ⊢
  refine (measure_mono (t := fillingEvent A n (A.explore T n) C) ?_).trans ?_
  · rintro U ⟨hU, d, hd, t, ht, ht'⟩
    refine ⟨hU, ?_⟩
    intro j c hc
    by_cases hj : j = i.val
    · subst j
      rw [hd] at hc
      obtain rfl := Option.some.inj hc
      exact ⟨t, by simpa [C] using ht, ht'⟩
    · obtain ⟨u, hu, _⟩ := exists_filling_unique reachableRegions (explore_reachable A U n)
        (List.mem_of_getElem? hc)
      exact ⟨u, by simp [C, hj], hu⟩
  rw [h]
  apply mul_le_mul_right
  apply le_of_eq
  rw [Finset.prod_eq_single i]
  · simp [C]
  · intro j _ hji
    have hj : j.val ≠ i.val := fun hj => hji (Fin.ext hj)
    have hlen : 1 ≤ ((A.explore T n).holes[j]).length := List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T n)).nonempty _ (List.getElem_mem j.isLt))
    let := boltzmannProbability _ hlen
    simp [C, hj]
  · simp

/-- A union bound over the final fillings. Each tail may be bounded using the squared
perimeter of its hole, with a coefficient common to all holes below the cutoff. -/
theorem measure_final_event_le (A : PeelingAlgorithm) {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    (p : ℕ) (hp : 1 ≤ p) (E B : Set Triangulation) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hB : ∀ ⦃V W : Triangulation⦄, V.Iso W → V ∈ B → W ∈ B)
    (hE : ∀ T : Triangulation, Finite T.Dart → T ∈ E →
      ∃ c ∈ (A.final T).holes, ∃ t ∈ B, T.IsFilling c t)
    (hbound : ∀ q : ℕ, 1 ≤ q → (q : ℝ) < b →
      boltzmann q B ≤ D * (q : ℝ≥0∞) ^ 2) :
    boltzmann p E ≤ D * ENNReal.ofReal (18 * (p : ℝ) ^ 2) := by
  classical
  let F (T : Triangulation) : ℝ≥0∞ :=
    D * (((A.final T).holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum)
  have hlocal (x : FinalHistory A p) :
      boltzmann p (E ∩ finalClass x) ≤ ∫⁻ U in finalClass x, F U ∂boltzmann p := by
    let T := (Quotient.out x.2.val).val
    let n := x.1
    let H := A.explore T n
    let S := finalClass x
    have hpT : T.perimeter = p := (Quotient.out x.2.val).property.2
    have hsT : A.stopTime T = n := x.2.property
    have hmeas : MeasurableSet S := measurableSet_history A T n
    let B' (q : ℕ) := {U : Triangulation | Finite U.Dart ∧ U.perimeter = q ∧ U ∈ B}
    let Y (i : Fin H.holes.length) :=
      {U ∈ S | ∃ c, (A.explore U n).holes[i.val]? = some c ∧
        ∃ t ∈ B' H.holes[i].length, U.IsFilling c t}
    have hcover : E ∩ S ≤ᵐ[boltzmann p] ⋃ i, Y i := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with U hU hmem
      have hh : H.Same (A.explore U n) := hmem.2
      have hu : A.stopTime U = (n : WithTop ℕ) := stop_eq_of_mem_finalClass hmem.2
      obtain ⟨c, hc, t, ht, hfill⟩ := hE U hU.1 hmem.1
      have hfinal : A.final U = A.explore U n := by
        unfold final
        rw [hu]
        rfl
      have hcu : c ∈ (A.explore U n).holes := hfinal ▸ hc
      obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hcu
      have hl := same_perimeters hh
      have hlenEq : H.holes.length = (A.explore U n).holes.length := by
        simpa only [List.length_map] using congrArg List.length hl
      have hi' : i < H.holes.length := hlenEq ▸ hi
      let j : Fin H.holes.length := ⟨i, hi'⟩
      have hlen : H.holes[j].length = c.length := by
        have h := congrArg (fun l : List ℕ => l[i]?) hl
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
          Option.map_some, Option.some.injEq] at h
        exact h.trans (congrArg List.length hci)
      obtain ⟨R, hr⟩ := reachableRegions U _ (explore_reachable A U n)
      have henc := hr.encloses (valid_of_reachable (explore_reachable A U n)).external hcu
      obtain ⟨g, hg⟩ := isFilling_iff.mp hfill
      let := hU.1
      have hf : Finite t.Dart := Finite.of_injective _ (hg.injective henc)
      refine mem_iUnion.mpr ⟨j, hmem.2, c, ?_, t, ⟨hf, hg.length.symm.trans hlen.symm, ht⟩, hfill⟩
      simpa only [j, List.getElem?_eq_getElem hi] using congrArg some hci
    have hY (i : Fin H.holes.length) : boltzmann p (Y i) ≤
        boltzmann p S * (D * (H.holes[i].length : ℝ≥0∞) ^ 2) := by
      have hlen : 1 ≤ H.holes[i].length := List.length_pos_iff.mpr
        ((valid_of_reachable (explore_reachable A T n)).nonempty _ (List.getElem_mem i.isLt))
      have hlt : (H.holes[i].length : ℝ) < b := by
        apply final_hole_lt A hA (by rw [hsT]; exact WithTop.coe_lt_top n)
        have hfinal : A.final T = H := by unfold final; rw [hsT]; rfl
        rw [hfinal]
        exact List.getElem_mem i.isLt
      have hY' := measure_one_hole A T n i (B' H.holes[i].length) (measurable_finite_event _ B hB)
      rw [hpT] at hY'
      exact hY'.trans (mul_le_mul_right ((measure_mono
        (show B' H.holes[i].length ⊆ B from fun _ h => h.2.2)).trans (hbound _ hlen hlt)) _)
    have hF : F =ᵐ[(boltzmann p).restrict S] fun _ =>
        D * ((H.holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum) := by
      apply (ae_restrict_iff' hmeas).mpr
      exact Filter.Eventually.of_forall fun U hU => by
        have he : A.stopTime U = (n : WithTop ℕ) := stop_eq_of_mem_finalClass hU
        have hh := same_perimeters (show H.Same (A.explore U n) from hU)
        have hfinal : A.final U = A.explore U n := by unfold final; rw [he]; rfl
        have h := congrArg (fun l : List ℕ => (l.map fun q : ℕ => (q : ℝ≥0∞) ^ 2).sum) hh
        simpa only [F, hfinal, List.map_map, Function.comp_def] using congrArg (D * ·) h.symm
    rw [lintegral_congr_ae hF, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    calc
      _ ≤ boltzmann p (⋃ i, Y i) := measure_mono_ae hcover
      _ ≤ ∑ i, boltzmann p (Y i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin H.holes.length, boltzmann p S * (D * (H.holes[i].length : ℝ≥0∞) ^ 2) :=
        Finset.sum_le_sum fun i _ => hY i
      _ = _ := by
        have hlist : (∑ i : Fin H.holes.length, (H.holes[i.val].length : ℝ≥0∞) ^ 2) =
            (H.holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum := by
          rw [← List.sum_ofFn]
          congr 1
          simpa only [List.map_ofFn, Function.comp_def] using congrArg
            (List.map fun c : List T.Dart => (c.length : ℝ≥0∞) ^ 2)
            (List.ofFn_getElem (xs := H.holes))
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact congrArg (fun z => boltzmann p S * (D * z)) hlist

  have hmeas (x : FinalHistory A p) : MeasurableSet (finalClass x) :=
    measurableSet_history A (Quotient.out x.2.val).val x.1
  calc
    boltzmann p E ≤ boltzmann p (⋃ x, E ∩ finalClass x) := by
      apply measure_mono_ae
      filter_upwards [ae_mem_finalClass A p] with T ht he
      obtain ⟨x, hx⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨x, he, hx⟩
    _ ≤ ∑' x, boltzmann p (E ∩ finalClass x) := measure_iUnion_le _
    _ ≤ ∑' x, ∫⁻ U in finalClass x, F U ∂boltzmann p := ENNReal.tsum_le_tsum hlocal
    _ = ∫⁻ U in ⋃ x, finalClass x, F U ∂boltzmann p :=
      (lintegral_iUnion hmeas (finalClass_disjoint A p) F).symm
    _ ≤ ∫⁻ U, F U ∂boltzmann p := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      rw [show (∫⁻ U, F U ∂boltzmann p) = D *
        (∫⁻ U, (((A.final U).holes.map fun c => (c.length : ℝ≥0∞) ^ 2).sum)
          ∂boltzmann p) from lintegral_const_mul' _ _ hD]
      exact mul_le_mul_right (final_perimeter_sq A p hp) _

end T2b
end PlanarMapsGrowthFragmentations
