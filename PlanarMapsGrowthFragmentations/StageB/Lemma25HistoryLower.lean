/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25HistoryStep

/-!
# Conditional lower bounds on families of peeling histories
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

variable {σ : Type*} (P : Policy σ)

/-- Integral mass comparison after a selected set of oriented successors. -/
theorem history_step_lower {ι : Type*} (I : Finset ι) (a : ι → Event)
    (ha : Set.InjOn a I) (v : ι → ℝ≥0∞)
    (T : Triangulation) [Finite T.Dart] (hp : T.perimeter = 1)
    (n : ℕ) (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    {L R : List (List T.Dart)} {c : List T.Dart} {k : ℕ}
    (hk : k < c.length) (hh : (P.run T n).1.holes = L ++ c :: R)
    (hn : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]))
    (had : ∀ i ∈ I, Admissible c.length (a i))
    {E : Set Triangulation} (hE : MeasurableSet E)
    (hnext : ∀ i ∈ I, ∀ U ∈ finiteMonogonHistory P T n,
      (P.run U (n + 1)).1.holes.map List.length =
        L.map List.length ++ replacementPerimeters c.length (a i) ++ R.map List.length →
      boltzmann 1 (finiteMonogonHistory P U (n + 1)) * v i ≤
        boltzmann 1 (finiteMonogonHistory P U (n + 1) ∩ E)) :
    boltzmann 1 (finiteMonogonHistory P T n) *
        (∑ i ∈ I, ENNReal.ofReal (eventWeight c.length (a i)) * v i) ≤
      boltzmann 1 (finiteMonogonHistory P T n ∩ E) := by
  let S := finiteMonogonHistory P T n
  let q i := L.map List.length ++ replacementPerimeters c.length (a i) ++ R.map List.length
  let Z i := {U ∈ S | (P.run U (n + 1)).1.holes.map List.length = q i}
  have hm i : MeasurableSet (Z i) := by
    let B : Set Triangulation := {U | P.SameHistory T U n ∧
      (P.run U (n + 1)).1.holes.map List.length = q i}
    have he : Z i = {U | Finite U.Dart ∧ U.perimeter = 1 ∧ U ∈ B} := by
      ext U
      simp only [Z, B, S, finiteMonogonHistory, mem_ofPred_eq, and_assoc]
    rw [he]
    apply measurable_finite_event 1 B
    intro U V huv h
    obtain ⟨f⟩ := Counting.iso_mapIso huv
    exact ⟨fun j hj => same_trans (valid_of_reachable (P.run_reachable T j)) (h.1 j hj)
      ⟨_, (stateful_run_iso P f j).1⟩,
      (same_perimeters ⟨_, (stateful_run_iso P f (n + 1)).1⟩).symm.trans h.2⟩
  have hmass (i : ι) (hi : i ∈ I) :
      boltzmann 1 (Z i) = boltzmann 1 S * ENNReal.ofReal (eventWeight c.length (a i)) := by
    have H := boltzmann_stateful_step_mass P T n hsteps hh hk hn (had i hi)
    rw [hp] at H
    have he : S =ᵐ[boltzmann 1] {U | P.SameHistory T U n} := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with U hU
      simp [S, finiteMonogonHistory, hU.1, hU.2]
    have he' : Z i =ᵐ[boltzmann 1] {U | P.SameHistory T U n ∧
        (P.run U (n + 1)).1.holes.map List.length = q i} := by
      filter_upwards [he] with U hU
      exact congrArg (· ∧ _) hU
    rw [measure_congr he', measure_congr he]
    exact H
  have hlocal (i : ι) (hi : i ∈ I) :
      boltzmann 1 S * (ENNReal.ofReal (eventWeight c.length (a i)) * v i) ≤
        boltzmann 1 (Z i ∩ E) := by
    rw [← mul_assoc, ← hmass i hi]
    by_cases h0 : (Z i).Nonempty
    · obtain ⟨U, hU⟩ := h0
      let : Finite U.Dart := hU.1.1
      have hh' : Z i = finiteMonogonHistory P U (n + 1) :=
        monogon_successor_class P hk hh hn hsteps hU.1 hU.2
      rw [hh']
      exact hnext i hi U hU.1 hU.2
    · rw [Set.not_nonempty_iff_eq_empty.mp h0, measure_empty, zero_mul, empty_inter, measure_empty]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hlocal).trans ?_
  rw [← measure_biUnion_finset (μ := boltzmann 1) _ (fun i _ => (hm i).inter hE)]
  · apply measure_mono
    intro U hU
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hi
    exact ⟨hi.1.1, hi.2⟩
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro U hU hU'
    apply hij
    apply ha hi hj
    have hq : replacementPerimeters c.length (a i) = replacementPerimeters c.length (a j) := by
      have he := hU.1.2.symm.trans hU'.1.2
      simpa only [q, List.append_cancel_left_eq, List.append_cancel_right_eq] using he
    cases h₁ : a i <;> cases h₂ : a j <;> simp_all [replacementPerimeters]

/-- A cover by stopping histories combines conditional lower bounds. Intersecting
classes must be equal, so repeated representatives have no effect on the sum. -/
theorem history_cover_lower (ν : ℝ≥0∞) {D E : Set Triangulation}
    (hE : MeasurableSet E)
    (stop : Triangulation → ℕ → Prop)
    (hcover : ∀ T ∈ D, Finite T.Dart → T.perimeter = 1 → ∃ n, stop T n)
    (hiso : ∀ {T U : Triangulation} {n}, T.Iso U → stop T n → stop U n)
    (hclass : ∀ {T U : Triangulation} {n}, U ∈ finiteMonogonHistory P T n →
      stop T n → stop U n)
    (hunique : ∀ {T n m}, stop T n → stop T m → n = m)
    (hlower : ∀ T (n : ℕ), Finite T.Dart → T.perimeter = 1 → stop T n →
      boltzmann 1 (finiteMonogonHistory P T n) * ν ≤
        boltzmann 1 (finiteMonogonHistory P T n ∩ E)) :
    boltzmann 1 D * ν ≤ boltzmann 1 E := by
  let I := {a : ℕ × RootStep.Census 1 // stop a.2.rep a.1}
  let C (a : I) := finiteMonogonHistory P a.val.2.rep a.val.1
  let J := Set.range C
  let : Countable J := (Set.countable_range C).to_subtype
  have hm (j : J) : MeasurableSet j.val := by
    obtain ⟨a, ha⟩ := j.property
    rw [← ha]
    exact measurableSet_finiteMonogonHistory P _ _
  have hd : Pairwise fun i j : J => Disjoint i.val j.val := by
    intro i j hne
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    rw [← ha, ← hb]
    apply Set.disjoint_left.mpr
    intro T hT hT'
    have hEq := hunique (hclass hT a.property) (hclass hT' b.property)
    have h := history_trans P hT.2.2 (history_symm P (show
        P.SameHistory b.val.2.rep T a.val.1 from hEq ▸ hT'.2.2))
    have he := history_same_class P h
    apply hne
    apply Subtype.ext
    rw [← ha, ← hb]
    exact he.trans (by unfold C; rw [hEq])
  have hc : D ≤ᵐ[boltzmann 1] ⋃ j : J, j.val := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with T ht hTD
    obtain ⟨n, hn⟩ := hcover T hTD ht.1 ht.2
    obtain ⟨c, hc⟩ := RootStep.Census.exists_rep T ht.1 ht.2
    let a : I := ⟨(n, c), hiso (Triangulation.isoSetoid.iseqv.symm hc) hn⟩
    let j : J := ⟨C a, Set.mem_range_self a⟩
    obtain ⟨e⟩ := Counting.iso_mapIso hc
    exact Set.mem_iUnion.mpr ⟨j, ht.1, ht.2, fun k _ => ⟨_, (stateful_run_iso P e k).1⟩⟩
  have hcomp (j : J) :
      boltzmann 1 j.val * ν ≤ boltzmann 1 (j.val ∩ E) := by
    obtain ⟨a, ha⟩ := j.property
    rw [← ha]
    exact hlower _ _ a.val.2.spec.1 a.val.2.spec.2.1 a.property
  calc
    _ ≤ boltzmann 1 (⋃ j : J, j.val) * ν := by exact mul_le_mul_left (measure_mono_ae hc) ν
    _ = ∑' j : J, boltzmann 1 j.val * ν := by rw [measure_iUnion hd hm, ← ENNReal.tsum_mul_right]
    _ ≤ ∑' j : J, boltzmann 1 (j.val ∩ E) := ENNReal.tsum_le_tsum hcomp
    _ = boltzmann 1 (⋃ j : J, j.val ∩ E) := by
      rw [measure_iUnion (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
        (fun j => (hm j).inter hE)]
    _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_right)

/-- A pointwise reachability property gives a mass comparison by the first
history witnessing it. -/
theorem history_first_lower (ν : ℝ≥0∞) {D E : Set Triangulation}
    (hE : MeasurableSet E) (good : Triangulation → ℕ → Prop)
    (hcover : ∀ T ∈ D, Finite T.Dart → T.perimeter = 1 → ∃ n, good T n)
    (hgood : ∀ {T U : Triangulation} {n}, Finite T.Dart → Finite U.Dart →
      P.SameHistory T U n → good T n → good U n)
    (hlower : ∀ T n, Finite T.Dart → T.perimeter = 1 → good T n →
      boltzmann 1 (finiteMonogonHistory P T n) * ν ≤
        boltzmann 1 (finiteMonogonHistory P T n ∩ E)) :
    boltzmann 1 D * ν ≤ boltzmann 1 E := by
  let stop T n := Finite T.Dart ∧ good T n ∧ ∀ j < n, ¬ good T j
  have hmatch {T U : Triangulation} {n : ℕ} (hf : Finite U.Dart)
      (hm : P.SameHistory T U n) (h : stop T n) : stop U n := by
    refine ⟨hf, hgood h.1 hf hm h.2.1, fun j hj hj' => h.2.2 j hj ?_⟩
    exact hgood hf h.1 (history_of_le P (history_symm P hm) hj.le) hj'
  apply history_cover_lower P ν hE stop
  · intro T hT hf hp
    have H := hcover T hT hf hp
    exact ⟨Nat.find H, hf, Nat.find_spec H, fun j hj => Nat.find_min H hj⟩
  · intro T U n h hstop
    obtain ⟨f⟩ := Counting.iso_mapIso h
    let : Finite T.Dart := hstop.1
    let : Finite U.Dart := Finite.of_equiv T.Dart f.darts
    exact hmatch inferInstance (fun k _ => ⟨_, (stateful_run_iso P f k).1⟩) hstop
  · exact fun h hh => hmatch h.1 h.2.2 hh
  · intro T n m hn hm
    rcases lt_trichotomy n m with ht | ht | ht
    · exact (hm.2.2 n ht hn.2.1).elim
    · exact ht
    · exact (hn.2.2 m ht hm.2.1).elim
  · exact fun T n hf hp h => hlower T n hf hp h.2.1

end Lemma25Node
end PlanarMapsGrowthFragmentations
