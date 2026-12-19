/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingReplay
public import PlanarMapsGrowthFragmentations.StageB.Lemma25Conditioning

/-!
# Measurable stateful history pieces with a fresh selected filling

The Boltzmann filling law applies to a selected hole of a stateful history,
including histories that have already revealed the volume threshold.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

variable {σ : Type*} (P : Policy σ)

private theorem stateIso {T U : Triangulation} (e : Counting.MapIso T.toRootedMap U.toRootedMap)
    {h : WithHoles T.toRootedMap} {j : WithHoles U.toRootedMap}
    (hs : ∀ d, d ∈ h.sides ↔ e.darts d ∈ j.sides)
    (hh : j.holes = h.holes.map (List.map e.darts)) :
    IsIso e.darts h j where
  bijOn := ⟨fun d => (hs d).mp, e.darts.injective.injOn, by
    intro d hd
    obtain ⟨x, rfl⟩ := e.darts.surjective d
    exact ⟨x, (hs x).mpr hd, rfl⟩⟩
  root := by rw [e.edge, e.root]
  face := fun d _ => e.face d
  edge := fun d _ _ => e.edge d
  holes := by rw [across_darts]; exact hh

/-- Rooted isomorphisms preserve the full stateful history and the policy memory. -/
theorem stateful_run_iso {T U : Triangulation}
    (e : Counting.MapIso T.toRootedMap U.toRootedMap) (n : ℕ) :
    IsIso e.darts (P.run T n).1 (P.run U n).1 ∧ (P.run T n).2 = (P.run U n).2 := by
  induction n with
  | zero =>
    exact ⟨stateIso e e.external_iff (by
      simp [Policy.run, start, RootStep.map_boundary e]), congrArg P.initial e.perimeter⟩
  | succ n ih =>
    obtain ⟨hiso, hm⟩ := ih
    let H := (P.run T n).1
    let J := (P.run U n).1
    let s := (P.run T n).2
    have hh := hiso.holes
    rw [across_darts e] at hh
    have hl := same_perimeters ⟨e.darts, hiso⟩
    cases hp : P.choose s (H.holes.map List.length) with
    | none =>
      have hp' : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = none := hp
      rw [Policy.run, Policy.run]
      simp only [← hm, ← hl, hp']
      exact ⟨hiso, trivial⟩
    | some a =>
      have ha := atPosition_iso hiso a
      rw [across_darts e] at ha
      cases hd : atPosition H a with
      | none =>
        have hnone : atPosition J a = none := by rw [ha, hd]; rfl
        change P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some a at hp
        change atPosition (P.run T n).1 a = none at hd
        change atPosition (P.run U n).1 a = none at hnone
        rw [Policy.run, Policy.run]
        simp only [← hm, ← hl, hp, hd, hnone]
        exact ⟨hiso, trivial⟩
      | some q =>
        obtain ⟨c, d⟩ := q
        have hsome : atPosition J a = some (c.map e.darts, e.darts d) := by
          rw [ha, hd]
          rfl
        have hside (x : T.Dart) : x ∈ H.sides ↔ e.darts x ∈ J.sides :=
          ⟨fun h => hiso.bijOn.mapsTo h, fun h => by
            obtain ⟨y, hy, he⟩ := hiso.bijOn.surjOn h
            exact e.darts.injective he ▸ hy⟩
        have hnew := stateIso e (h := H.peel d) (j := J.peel (e.darts d))
          (fun x => by
            simp only [mem_sides_peel, ← e.faces_leftFace, e.faces.apply_eq_iff_eq, hside x])
          (map_peel_holes e hh d)
        have hEvent : event d (after d c) =
            event (e.darts d) (after (e.darts d) (c.map e.darts)) := by
          obtain ⟨hc, hd'⟩ := atPosition_mem hd
          have he := same_peel_iff_event reachableRegions (P.run_reachable T n)
            (P.run_reachable U n) hiso hc hd'
          rw [across_darts e] at he
          exact he.mp ⟨_, hnew⟩
        change P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some a at hp
        change atPosition (P.run T n).1 a = some (c, d) at hd
        change atPosition (P.run U n).1 a = some (c.map e.darts, e.darts d) at hsome
        rw [Policy.run, Policy.run]
        simp only [← hm, ← hl, hp, hd, hsome, ← hEvent]
        exact ⟨hnew, trivial⟩

/-- Restrict a stateful history to finite monogons. -/
def finiteMonogonHistory (T₀ : Triangulation) (n : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = 1 ∧ P.SameHistory T₀ T n}

theorem measurableSet_finiteMonogonHistory (T₀ : Triangulation) (n : ℕ) :
    MeasurableSet (finiteMonogonHistory P T₀ n) := by
  apply measurable_finite_event 1 {T | P.SameHistory T₀ T n}
  intro T U h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  intro i hi
  exact same_trans (valid_of_reachable (P.run_reachable T₀ i)) (hT i hi)
    ⟨_, (stateful_run_iso P e i).1⟩

/-- The selected index on one stateful history has the marginal Boltzmann filling law. -/
theorem boltzmann_statefulHole_marginal (T₀ : Triangulation) [Finite T₀.Dart]
    (hp : T₀.perimeter = 1) (n : ℕ)
    (hsteps : ∀ j < n, (P.selected (P.run T₀ j).1 (P.run T₀ j).2).isSome)
    (i : Fin (P.run T₀ n).1.holes.length) (B : Set Triangulation) (hB : MeasurableSet B) :
    boltzmann 1 {T ∈ finiteMonogonHistory P T₀ n | ∀ q,
      (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ B, T.IsFilling q U} =
      boltzmann 1 (finiteMonogonHistory P T₀ n) *
        boltzmann (P.run T₀ n).1.holes[i].length B := by
  let S := {T : Triangulation | P.SameHistory T₀ T n}
  let C (j : ℕ) := if j = i.val then B else Set.univ
  have hC (j : ℕ) : MeasurableSet (C j) := by by_cases h : j = i.val <;> simp [C, h, hB]
  have h := P.boltzmann_fillings_on_history T₀ n hsteps C hC
  rw [hp] at h
  have hset : {T ∈ S | ∀ j q, (P.run T n).1.holes[j]? = some q →
        ∃ U ∈ C j, T.IsFilling q U} =
      {T ∈ S | ∀ q, (P.run T n).1.holes[i.val]? = some q →
        ∃ U ∈ B, T.IsFilling q U} := by
    ext T
    apply and_congr_right
    intro _
    refine ⟨fun hAll q hq => by simpa [C] using hAll i.val q hq, fun hOne j q hq => ?_⟩
    by_cases hj : j = i.val
    · subst j
      simpa [C] using hOne q hq
    · obtain ⟨U, hU, _⟩ := exists_filling_unique reachableRegions (P.run_reachable T n)
        (List.mem_iff_getElem?.mpr ⟨j, hq⟩)
      exact ⟨U, by simp [C, hj], hU⟩
  have hprod : (∏ j : Fin (P.run T₀ n).1.holes.length,
      boltzmann (P.run T₀ n).1.holes[j].length (C j)) =
      boltzmann (P.run T₀ n).1.holes[i].length B := by
    rw [Finset.prod_eq_single i]
    · simp [C]
    · intro j _ hj
      have hji : j.val ≠ i.val := fun he => hj (Fin.ext he)
      have hpj : 1 ≤ (P.run T₀ n).1.holes[j].length :=
        List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T₀ n)).nonempty _
          (List.getElem_mem j.isLt))
      let := boltzmannProbability _ hpj
      simp [C, hji]
    · simp
  change boltzmann 1 {T ∈ S | ∀ j q, (P.run T n).1.holes[j]? = some q →
      ∃ U ∈ C j, T.IsFilling q U} = _ at h
  rw [hset, hprod] at h
  have hS : finiteMonogonHistory P T₀ n =ᵐ[boltzmann 1] S := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with T ht
    simp [finiteMonogonHistory, S, ht.1, ht.2]
  have he : {T ∈ finiteMonogonHistory P T₀ n | ∀ q,
      (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ B, T.IsFilling q U}
      =ᵐ[boltzmann 1] {T ∈ S | ∀ q,
        (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ B, T.IsFilling q U} := by
    filter_upwards [hS] with T hT
    exact congrArg (· ∧ _) hT
  rw [measure_congr he, measure_congr hS]
  exact h

/-- The selected contour on a recorded finite history, with a default outside the
history where the index need not exist. -/
noncomputable def historyCycle (n i : ℕ) (T : Triangulation) : List T.Dart :=
  ((P.run T n).1.holes[i]?).getD []

private theorem historyCycle_eq {T₀ T : Triangulation} {n i : ℕ}
    (h : P.SameHistory T₀ T n) (hi : i < (P.run T₀ n).1.holes.length) :
    ∃ c, (P.run T n).1.holes[i]? = some c ∧ c.length = (P.run T₀ n).1.holes[i].length := by
  obtain ⟨f, hf⟩ := h n le_rfl
  refine ⟨(P.run T₀ n).1.holes[i].map (across f), ?_, List.length_map _⟩
  rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

/-- A terminal history which already reveals the threshold supplies one measurable
piece of the final event, with a fresh filling of the selected perimeter. -/
theorem stateful_history_success_piece (T₀ : Triangulation) [Finite T₀.Dart]
    (hp : T₀.perimeter = 1) (n : ℕ)
    (hsteps : ∀ j < n, (P.selected (P.run T₀ j).1 (P.run T₀ j).2).isSome)
    (i : Fin (P.run T₀ n).1.holes.length) (p : ℕ)
    (hi : (P.run T₀ n).1.holes[i].length = p)
    (hv : p ^ 2 ≤ (P.run T₀ n).1.innerVertices) :
    let S := finiteMonogonHistory P T₀ n
    let cycle := historyCycle P n i
    MeasurableSet S ∧ S ⊆ monogonThreshold (p ^ 2) ∧
      (∀ T ∈ S, (cycle T).length = p ∧ Encloses T.toRootedMap (cycle T) ∧
        ∃ U, T.IsFilling (cycle T) U) ∧
      ∀ B : Set Triangulation, MeasurableSet B →
        MeasurableSet {T ∈ S | ∃ U ∈ B, T.IsFilling (cycle T) U} ∧
          boltzmann 1 {T ∈ S | ∃ U ∈ B, T.IsFilling (cycle T) U} =
            boltzmann 1 S * boltzmann p B := by
  intro S cycle
  have hc (T : Triangulation) (hT : T ∈ S) :
      (P.run T n).1.holes[i.val]? = some (cycle T) ∧ (cycle T).length = p := by
    obtain ⟨q, hq, hlen⟩ := historyCycle_eq P hT.2.2 i.isLt
    have he : cycle T = q := by change ((P.run T n).1.holes[i.val]?).getD [] = q; rw [hq]; rfl
    rw [he]
    exact ⟨hq, hlen.trans hi⟩
  have hr (T : Triangulation) := P.run_reachable T n
  have hm := measurableSet_finiteMonogonHistory P T₀ n
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro T hT
    let : Finite T.Dart := hT.1
    have hvol : p ^ 2 ≤ (P.run T n).1.innerVertices :=
      hv.trans_eq (same_innerVertices reachableRegions (hr T₀) (hr T) (hT.2.2 n le_rfl))
    obtain ⟨Q, hQ⟩ := reachableRegions T _ (hr T)
    have hbalance := innerVertices_eq_add_sum hQ (valid_of_reachable (hr T))
    exact ⟨hT.1, hT.2.1, by omega⟩
  · intro T hT
    have hmem := List.mem_iff_getElem?.mpr ⟨i.val, (hc T hT).1⟩
    obtain ⟨Q, hQ⟩ := reachableRegions T _ (hr T)
    obtain ⟨U, hU, _⟩ := exists_filling_unique reachableRegions (hr T) hmem
    exact ⟨(hc T hT).2, hQ.encloses (valid_of_reachable (hr T)).external hmem, U, hU⟩
  · intro B hB
    constructor
    · let F : Set Triangulation := {T | P.SameHistory T₀ T n ∧
          ∃ U ∈ B, T.IsFilling (cycle T) U}
      have hset : {T ∈ S | ∃ U ∈ B, T.IsFilling (cycle T) U} =
          {T : Triangulation | Finite T.Dart ∧ T.perimeter = 1 ∧ T ∈ F} := by
        ext T
        simp [S, finiteMonogonHistory, F, and_assoc]
      rw [hset]
      apply measurable_finite_event 1 F
      intro T U h hT
      obtain ⟨e⟩ := Counting.iso_mapIso h
      have hh : P.SameHistory T₀ U n := fun j hj =>
        same_trans (valid_of_reachable (P.run_reachable T₀ j)) (hT.1 j hj)
          ⟨_, (stateful_run_iso P e j).1⟩
      have hcy : cycle U = (cycle T).map e.darts := by
        have hholes := (stateful_run_iso P e n).1.holes
        rw [across_darts e] at hholes
        change ((P.run U n).1.holes[i.val]?).getD [] =
          (((P.run T n).1.holes[i.val]?).getD []).map e.darts
        rw [hholes, List.getElem?_map]
        cases (P.run T n).1.holes[i.val]? <;> rfl
      obtain ⟨V, hV, hfill⟩ := hT.2
      exact ⟨hh, V, hV, hcy ▸ map_filling e hfill⟩
    · have he : {T ∈ S | ∃ U ∈ B, T.IsFilling (cycle T) U} =
          {T ∈ S | ∀ q, (P.run T n).1.holes[i.val]? = some q →
            ∃ U ∈ B, T.IsFilling q U} := by
        ext T
        apply and_congr_right
        intro hT
        rw [(hc T hT).1]
        exact ⟨fun h q hq => Option.some.inj hq ▸ h, fun h => h _ rfl⟩
      rw [he, ← hi]
      exact boltzmann_statefulHole_marginal P T₀ hp n hsteps i B hB

/-- On one history the daughter and the continuing hole have independent
Boltzmann fillings. All other holes are unrestricted. -/
theorem boltzmann_stateful_two_holes (T₀ : Triangulation) [Finite T₀.Dart] (n : ℕ)
    (hsteps : ∀ j < n, (P.selected (P.run T₀ j).1 (P.run T₀ j).2).isSome)
    (i j : Fin (P.run T₀ n).1.holes.length) (hij : i ≠ j)
    (B C : Set Triangulation) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    let S := {T : Triangulation | P.SameHistory T₀ T n}
    boltzmann T₀.perimeter {T ∈ S |
        (∀ q, (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ B, T.IsFilling q U) ∧
        (∀ q, (P.run T n).1.holes[j.val]? = some q → ∃ U ∈ C, T.IsFilling q U)} =
      boltzmann T₀.perimeter S *
        (boltzmann (P.run T₀ n).1.holes[i].length B *
          boltzmann (P.run T₀ n).1.holes[j].length C) := by
  intro S
  let D (k : ℕ) := if k = i.val then B else if k = j.val then C else Set.univ
  have hD (k : ℕ) : MeasurableSet (D k) := by
    by_cases h : k = i.val
    · simp [D, h, hB]
    · dsimp only [D]
      rw [ite_eq_right h]
      split
      · exact hC
      · exact MeasurableSet.univ
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have he : {T ∈ S | ∀ k q, (P.run T n).1.holes[k]? = some q →
        ∃ U ∈ D k, T.IsFilling q U} =
      {T ∈ S |
        (∀ q, (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ B, T.IsFilling q U) ∧
        (∀ q, (P.run T n).1.holes[j.val]? = some q → ∃ U ∈ C, T.IsFilling q U)} := by
    ext T
    apply and_congr_right
    intro _
    constructor
    · intro h
      exact ⟨fun q hq => by simpa [D] using h i.val q hq,
        fun q hq => by simpa [D, Ne.symm hv] using h j.val q hq⟩
    · intro h k q hq
      by_cases hk : k = i.val
      · subst k
        simpa [D] using h.1 q hq
      · by_cases hk' : k = j.val
        · subst k
          simpa [D, hk] using h.2 q hq
        · obtain ⟨U, hU, _⟩ := exists_filling_unique reachableRegions (P.run_reachable T n)
            (List.mem_iff_getElem?.mpr ⟨k, hq⟩)
          exact ⟨U, by simp [D, hk, hk'], hU⟩
  have h := P.boltzmann_fillings_on_history T₀ n hsteps D hD
  change boltzmann T₀.perimeter {T ∈ S | ∀ k q,
    (P.run T n).1.holes[k]? = some q → ∃ U ∈ D k, T.IsFilling q U} = _ at h
  rw [← he, h]
  congr 1
  let F (k : Fin (P.run T₀ n).1.holes.length) :=
    boltzmann (P.run T₀ n).1.holes[k].length (D k)
  change (∏ k : Fin (P.run T₀ n).1.holes.length, F k) = _
  have hs : ({i, j} : Finset (Fin (P.run T₀ n).1.holes.length)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hprod : (∏ k ∈ ({i, j} : Finset (Fin (P.run T₀ n).1.holes.length)), F k) =
      ∏ k : Fin (P.run T₀ n).1.holes.length, F k := by
    apply Finset.prod_subset hs
    intro k _ hnot
    have hki : k.val ≠ i.val := fun hk => hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext hk)))
    have hkj : k.val ≠ j.val := fun hk => hnot
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hk))))
    have hp : 1 ≤ (P.run T₀ n).1.holes[k].length :=
      List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T₀ n)).nonempty _
        (List.getElem_mem k.isLt))
    let := boltzmannProbability _ hp
    simp [F, D, hki, hkj]
  rw [← hprod, Finset.prod_pair hij]
  simp [F, D, Ne.symm hv]

end Lemma25Node
end PlanarMapsGrowthFragmentations
