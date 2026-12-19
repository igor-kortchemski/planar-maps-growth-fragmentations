/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteStep
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteWeights

/-!
# The exploration and its finite Boltzmann fillings in Proposition 3
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting RootStep

private theorem finite_of_filling (hR : ReachableRegions) {T t : Triangulation}
    (hT : Finite T.Dart) {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {c : List T.Dart} (hc : c ∈ H.holes) (ht : T.IsFilling c t) : Finite t.Dart := by
  obtain ⟨s, _, _, _, hs, hi⟩ := exists_filling_unique hR hH hc
  obtain ⟨e⟩ := iso_mapIso ((hi t).mp ht)
  let : Finite s.Dart := hs hT
  exact Finite.of_equiv _ e.darts

private theorem hasFillings_congr_finite {T : Triangulation} {L : List (List T.Dart)}
    {Bs Cs : List (Set Triangulation)}
    (hL : ∀ c ∈ L, ∀ t, T.IsFilling c t → Finite t.Dart)
    (hBC : List.Forall₂ (fun B C => ∀ t : Triangulation, Finite t.Dart → (t ∈ B ↔ t ∈ C))
      Bs Cs) : HasFillings T L Bs ↔ HasFillings T L Cs := by
  induction hBC generalizing L with
  | nil => rfl
  | cons h ht ih =>
    cases L with
    | nil => simp [HasFillings]
    | cons c L =>
      simp only [HasFillings, List.forall₂_cons]
      exact and_congr (exists_congr fun t => ⟨
        fun ⟨hb, hf⟩ => ⟨(h t (hL c List.mem_cons_self t hf)).mp hb, hf⟩,
        fun ⟨hb, hf⟩ => ⟨(h t (hL c List.mem_cons_self t hf)).mpr hb, hf⟩⟩)
        (ih fun c hc => hL c (List.mem_cons_of_mem _ hc))

theorem historyEvent_congr_finite (hR : ReachableRegions) (p : ℕ)
    (A : PeelingAlgorithm) (n : ℕ) {T : RootedMap} (h : WithHoles T)
    {Bs Cs : List (Set Triangulation)}
    (hBC : List.Forall₂ (fun B C => ∀ t : Triangulation, Finite t.Dart → (t ∈ B ↔ t ∈ C))
      Bs Cs) : historyEvent A n h Bs =ᵐ[boltzmann p] historyEvent A n h Cs := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with U hU
  exact propext (and_congr_right fun _ => hasFillings_congr_finite
    (fun _ hc _ hf => finite_of_filling hR hU.1 (explore_reachable A U n) hc hf) hBC)

theorem list_refl (Bs : List (Set Triangulation)) :
    List.Forall₂ (fun B C => ∀ t : Triangulation, Finite t.Dart → (t ∈ B ↔ t ∈ C)) Bs Bs := by
  induction Bs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ => Iff.rfl) ih

private theorem split_list_lengths {α : Type*} (Bs : List α) (a b c : ℕ)
    (h : Bs.length = a + b + c) :
    ∃ P M Q : List α, Bs = P ++ M ++ Q ∧ P.length = a ∧ M.length = b ∧ Q.length = c := by
  refine ⟨Bs.take a, (Bs.drop a).take b, (Bs.drop a).drop b, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp only [List.length_take]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_drop]; omega

/-- The factorization in Proposition 3, with the filling restrictions indexed by an ordered list. -/
theorem boltzmann_historyEvent (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) (Bs : List (Set Triangulation)) (hlen : (A.explore T n).holes.length = Bs.length)
    (hB : ∀ B ∈ Bs, MeasurableSet B) :
    boltzmann T.perimeter (historyEvent A n (A.explore T n) Bs) =
      ENNReal.ofReal (boltzmannWeight T.perimeter (A.explore T n)) *
        fillingProduct ((A.explore T n).holes.map List.length) Bs := by
  induction n generalizing Bs with
  | zero =>
    have hp := Z_pos T.perimeter_pos
    match Bs with
    | [] => simp [PeelingAlgorithm.explore, start] at hlen
    | _ :: _ :: _ => simp [PeelingAlgorithm.explore, start] at hlen
    | [B] =>
      have he : historyEvent A 0 (A.explore T 0) [B] =ᵐ[boltzmann T.perimeter] B := by
        filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
        have hmeas := hB B (by simp)
        change ((start T.toRootedMap).Same (start U.toRootedMap) ∧
          HasFillings U [U.boundary] [B]) = (U ∈ B)
        rw [start_same_iff, hU.2]
        simp only [true_and, HasFillings, List.forall₂_cons, List.Forall₂.nil, and_true]
        exact propext ⟨fun ⟨t, ht, hf⟩ =>
            (mem_iff_of_iso hmeas (isFilling_unique hf (isFilling_boundary U))).mp ht,
          fun h => ⟨U, h, isFilling_boundary U⟩⟩
      rw [measure_congr he]
      rw [PeelingAlgorithm.explore, boltzmannWeight, innerVertices_start]
      simp [start,
        fillingProduct, length_boundary, hp.ne']
  | succ n ih =>
    let H := A.explore T n
    cases hn : A.next T H with
    | none =>
      rw [historyEvent_stop hR A T n hn Bs, explore_succ_of_stop A T n hn]
      exact ih Bs (by simpa only [explore_succ_of_stop A T n hn] using hlen) hB
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole T H d hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
      subst d
      have hH := explore_reachable A T n
      obtain ⟨F, hF⟩ := hR T H hH
      let E := event c[k] (after c[k] c)
      let qs := replacementPerimeters c.length E
      have hper : (peelHole c[k] (after c[k] c)).map List.length = qs :=
        replacement_perimeters _ (List.getElem_mem hk) E rfl
      have hholes := peel_holes_append hF hh (List.getElem_mem hk)
      have hnext := explore_succ_of_next A T n hn
      have hqs : (A.explore T (n + 1)).holes.map List.length =
          L.map List.length ++ qs ++ R.map List.length := by
        rw [hnext, hholes, List.map_append, List.map_append, hper]
      have hlen' : Bs.length = L.length + qs.length + R.length := by
        have := congrArg List.length hqs
        simpa [hlen, Nat.add_assoc] using this
      obtain ⟨P, M, Q, rfl, hP, hM, hQ⟩ := split_list_lengths Bs _ _ _ hlen'
      let S := stepEvent c.length k E M
      let S' : Set Triangulation := {t | Finite t.Dart ∧ t.perimeter = c.length ∧ t ∈ S}
      have hS' : MeasurableSet S' :=
        measurable_finite_event _ _ (fun {_ _} h => stepEvent_mono_iso h)
      have hSS' (t : Triangulation) (ht : Finite t.Dart) : t ∈ S ↔ t ∈ S' :=
        ⟨fun h => ⟨ht, h.1, h⟩, fun h => h.2.2⟩
      have hmass : boltzmann c.length S' = boltzmann c.length S := by
        apply measure_congr
        filter_upwards [BoltzmannProbability.ae_finite_perimeter c.length] with t ht
        exact propext (hSS' t ht.1).symm
      have hBC : List.Forall₂ (fun B C => ∀ t : Triangulation, Finite t.Dart → (t ∈ B ↔ t ∈ C))
          (P ++ S :: Q) (P ++ S' :: Q) :=
        List.rel_append (list_refl P) (.cons hSS' (list_refl Q))
      have hI := ih (P ++ S' :: Q)
        (by simp [← hP, ← hQ, show (A.explore T n).holes = L ++ c :: R from hh])
        (by
          intro B h
          rcases List.mem_append.mp h with h | h
          · exact hB B (List.mem_append_left _ (List.mem_append_left _ h))
          · rcases List.mem_cons.mp h with rfl | h
            · exact hS'
            · exact hB B (List.mem_append_right _ h))
      have hE := event_admissible (List.getElem_mem hk : c[k] ∈ c)
      have hq := List.length_pos_of_mem (List.getElem_mem hk : c[k] ∈ c)
      have hstep := boltzmann_stepEvent hk hE hM.symm
        (fun B hb => hB B (List.mem_append_left _ (List.mem_append_right _ hb)))
      have hw := boltzmannWeight_peel hR T.perimeter hH hh (List.getElem_mem hk)
      rw [historyEvent_peel hR A T n hh hk hn hP.symm (E := E) rfl hM.symm,
        measure_congr (historyEvent_congr_finite hR T.perimeter A n _ hBC), hI, hqs, hnext, hw]
      rw [show (A.explore T n).holes = L ++ c :: R from hh]
      simp only [List.map_append, List.map_cons]
      rw [fillingProduct_append (by simpa using hP.symm)]
      rw [fillingProduct_append (by simp [hP, hM]), fillingProduct_append (by simpa using hP.symm)]
      simp only [fillingProduct, List.zipWith_cons_cons, List.prod_cons]
      rw [hmass, hstep, ENNReal.ofReal_mul (eventWeight_nonneg hq hE)]
      ac_rfl

private theorem historyEvent_ofFn (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (B : ℕ → Set Triangulation) :
    historyEvent A n (A.explore T n) (List.ofFn fun i : Fin (A.explore T n).holes.length => B i) =
      fillingEvent A n (A.explore T n) B := by
  ext U
  refine and_congr_right fun hs => ?_
  have hlen := same_hole_count hs
  rw [HasFillings, List.forall₂_iff_get]
  constructor
  · rintro ⟨_, h⟩ i c hc
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    simpa using h i hi (by simpa [← hlen] using hi)
  · intro h
    refine ⟨by simpa using hlen.symm, fun i hi hi' => ?_⟩
    simpa using h i _ (List.getElem?_eq_getElem hi)

private theorem fillingProduct_ofFn {α : Type*} (L : List α) (f : α → ℕ)
    (B : ℕ → Set Triangulation) :
    fillingProduct (L.map f) (List.ofFn fun i : Fin L.length => B i) =
      ∏ i : Fin L.length, boltzmann (f L[i]) (B i) := by
  rw [← List.prod_ofFn]
  unfold fillingProduct
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem_zipWith]

/-- Joint mass of an exploration history and measurable restrictions on its ordered fillings. -/
theorem boltzmann_fillingEvent (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ : Triangulation) (n : ℕ) (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i => h.holes[i].length
    boltzmann p (fillingEvent A n h B) =
      ENNReal.ofReal (boltzmannWeight p h) * ∏ i, boltzmann (ℓ i) (B i) := by
  dsimp only
  rw [← historyEvent_ofFn A T₀ n B]
  rw [boltzmann_historyEvent hR A T₀ n _ (by simp)]
  · rw [fillingProduct_ofFn]
  · intro C hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
    exact hB i

/-- With unrestricted filling sets the filling event is exactly the history class. -/
theorem fillingEvent_univ (hR : ReachableRegions) (A : PeelingAlgorithm) (n : ℕ)
    {T : RootedMap} (h : WithHoles T) :
    fillingEvent A n h (fun _ => Set.univ) =
      {U : Triangulation | h.Same (A.explore U n)} := by
  ext U
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, fun i c hc => ?_⟩
    obtain ⟨t, ht, _⟩ := exists_filling_unique hR (explore_reachable A U n)
      (List.mem_iff_getElem?.mpr ⟨i, hc⟩)
    exact ⟨t, Set.mem_univ _, ht⟩

/-- The finite half of Proposition 3. -/
theorem proposition3_finite (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ : Triangulation) (n : ℕ) :
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i => h.holes[i].length
    let S := {T : Triangulation | h.Same (A.explore T n)}
    (boltzmann p S = ENNReal.ofReal (boltzmannWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        boltzmann p (fillingEvent A n h B) = boltzmann p S * ∏ i, boltzmann (ℓ i) (B i)) := by
  dsimp only
  have hm := boltzmann_fillingEvent hR A T₀ n (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  dsimp only at hm
  rw [fillingEvent_univ hR] at hm
  have huniv (i : Fin (A.explore T₀ n).holes.length) :
      boltzmann ((A.explore T₀ n).holes[i].length) Set.univ = 1 := by
    let := boltzmannProbability _ (List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _ (List.getElem_mem i.isLt)))
    exact measure_univ
  simp only [huniv, Finset.prod_const_one, mul_one] at hm
  exact ⟨hm, fun B hB => hm.symm ▸ boltzmann_fillingEvent hR A T₀ n B hB⟩

/-- A history class is null measurable for every finite Boltzmann law. -/
theorem nullMeasurableSet_history (p : ℕ) (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ) :
    NullMeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)}
      (boltzmann p) := by
  apply nullMeasurableSet_of_iso
  intro T U hIso hT
  obtain ⟨e⟩ := iso_mapIso hIso
  exact same_trans (valid_of_reachable (explore_reachable A T₀ n)) hT ⟨_, explore_iso A e n⟩

/-- A joint history and fillings event is null measurable for every finite Boltzmann law.
The filling sets may be arbitrary because the event only depends on their isomorphism saturation. -/
theorem nullMeasurableSet_fillingEvent (p : ℕ) (A : PeelingAlgorithm) (T₀ : Triangulation)
    (n : ℕ) (B : ℕ → Set Triangulation) :
    NullMeasurableSet (fillingEvent A n (A.explore T₀ n) B) (boltzmann p) := by
  apply nullMeasurableSet_of_iso
  intro T U hIso hT
  obtain ⟨e⟩ := iso_mapIso hIso
  have he := explore_iso A e n
  refine ⟨same_trans (valid_of_reachable (explore_reachable A T₀ n)) hT.1 ⟨_, he⟩,
    fun i c hc => ?_⟩
  have hh := he.holes
  rw [across_darts e] at hh
  rw [hh, List.getElem?_map] at hc
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨t, ht, hf⟩ := hT.2 i d hd
  exact ⟨t, ht, map_filling e hf⟩

end Proposition3Finite
end PlanarMapsGrowthFragmentations
