/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25Policy
public import PlanarMapsGrowthFragmentations.StageB.Lemma25LargeHole

/-!
# Entry to the daughter trial from the large-hole stopping line
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling

private theorem freeze_choice_eq {T : Triangulation} (p : ℕ) (H : WithHoles T.toRootedMap)
    (i : ℕ) (hi : (H.holes.map List.length).findIdx? (fun z => decide (z < 32 * p)) = some i) :
    ((largeHolePolicy p).selected H .freeze).map Prod.snd = (freezeAt (32 * p)).next T H := by
  have hh : H.holes.findIdx? (fun c => decide (c.length < 32 * p)) = some i := by
    simpa [List.findIdx?_map, Function.comp_def] using hi
  change (((largeHoleChoice p .freeze (H.holes.map List.length)).bind
    (atPosition H)).map Prod.snd) = _
  unfold largeHoleChoice resolveLargeHoleStage
  rw [hi]
  simp only [Option.map_some, Option.bind_some]
  change ((atPosition H (i, 0)).map Prod.snd) =
    (H.holes.find? (fun c => decide (c.length < 32 * p))).bind List.head?
  rw [List.find?_eq_bind_findIdx?_getElem?, hh]
  unfold atPosition
  simp only [Option.bind_some]
  cases H.holes[i]? <;> simp [List.head?_eq_getElem?]

private theorem find_small_of_next {T : Triangulation} (p : ℕ) (H : WithHoles T.toRootedMap)
    {d : T.Dart} (hd : (freezeAt (32 * p)).next T H = some d) :
    ∃ i, (H.holes.map List.length).findIdx? (fun z => decide (z < 32 * p)) = some i := by
  obtain ⟨c, hc, _, hlen⟩ := freezeAt_next_small hd
  cases h : (H.holes.map List.length).findIdx? (fun z => decide (z < 32 * p)) with
  | none =>
    have hn := List.findIdx?_eq_none_iff.mp h c.length (List.mem_map_of_mem hc)
    rw [decide_eq_true hlen] at hn
    contradiction
  | some i => exact ⟨i, rfl⟩

private theorem run_freeze {T : Triangulation} (p n : ℕ)
    (hsteps : ∀ j < n, (freezeAt (32 * p)).next T ((freezeAt (32 * p)).explore T j) ≠ none) :
    (largeHolePolicy p).run T n = ((freezeAt (32 * p)).explore T n, .freeze) := by
  let A := freezeAt (32 * p)
  let P := largeHolePolicy p
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun j hj => hsteps j (by omega))
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hsteps n (by omega))
    obtain ⟨i, hi⟩ := find_small_of_next p (A.explore T n) hd
    have hchoose : largeHoleChoice p .freeze ((A.explore T n).holes.map List.length) =
        some (i, 0) := by simp [largeHoleChoice, resolveLargeHoleStage, hi]
    have hsel := freeze_choice_eq p (A.explore T n) i hi
    rw [hd] at hsel
    obtain ⟨⟨c, e⟩, hce, heq⟩ := Option.map_eq_some_iff.mp hsel
    change e = d at heq
    subst e
    have ha : atPosition (A.explore T n) (i, 0) = some (c, d) := by
      change ((largeHoleChoice p .freeze ((A.explore T n).holes.map List.length)).bind
        (atPosition (A.explore T n))) = some (c, d) at hce
      simpa only [hchoose, Option.bind_some] using hce
    change P.run T (n + 1) = (A.explore T (n + 1), .freeze)
    rw [Policy.run, he, PeelingAlgorithm.explore]
    change (match largeHoleChoice p .freeze ((A.explore T n).holes.map List.length) with
      | none => (A.explore T n, LargeHoleStage.freeze)
      | some a => match atPosition (A.explore T n) a with
        | none => (A.explore T n, LargeHoleStage.freeze)
        | some (c, d) => ((A.explore T n).peel d, largeHoleUpdate p .freeze
          ((A.explore T n).holes.map List.length) a (event d (after d c)))) = _
    simp [hchoose, ha, show A.next T (A.explore T n) = some d from hd,
      largeHoleUpdate, resolveLargeHoleStage, hi]

/-- The state of the staged exploration at the end of a nonempty freeze phase. -/
def DaughterEntry (p : ℕ) (T : Triangulation) : Prop :=
  ∃ n i : ℕ,
    (∀ j < n, let P := largeHolePolicy p; (P.selected (P.run T j).1 (P.run T j).2).isSome) ∧
    let S := (largeHolePolicy p).run T n
    (S.1.holes.map List.length)[i]? = some (32 * p) ∧
      S.2 = LargeHoleStage.freeze ∧
      (S.1.holes.map List.length).findIdx? (fun z => decide (z = 32 * p)) = some i ∧
      (∀ c ∈ S.1.holes, c.length = 32 * p)

/-- At the end of a nonempty freeze exploration the staged policy enters the
daughter trial at a hole of exactly the large perimeter. -/
theorem policy_enters_daughter {p : ℕ} (hp : 1 ≤ p) {T : Triangulation} [Finite T.Dart]
    (hper : T.perimeter = 1) (hcount : 0 < frozenHoleCount (32 * p) T) :
    DaughterEntry p T := by
  let A := freezeAt (32 * p)
  let P := largeHolePolicy p
  have hpm : T.perimeter ≤ 32 * p := by omega
  obtain ⟨j, hj, _⟩ := exists_freezeAt_stopping_line T hpm
  have hex : ∃ n, A.next T (A.explore T n) = none := ⟨j, hj⟩
  let dec : DecidablePred (fun n => A.next T (A.explore T n) = none) :=
    fun _ => Classical.propDecidable _
  let n := @Nat.find _ dec hex
  have hn : A.next T (A.explore T n) = none := @Nat.find_spec _ dec hex
  have hsteps (k : ℕ) (hk : k < n) :
      A.next T (A.explore T k) ≠ none := @Nat.find_min _ dec hex k hk
  have hf : A.final T = A.explore T n := by
    have ht : A.stopTime T = (n : WithTop ℕ) := by
      unfold PeelingAlgorithm.stopTime firstTime
      rw [dite_eq_left hex]
    rw [PeelingAlgorithm.final, ht]
    rfl
  have he := run_freeze p n hsteps
  let L := (A.explore T n).holes
  have hl (c : List T.Dart) (hc : c ∈ L) : c.length = 32 * p :=
    le_antisymm (freezeAt_holes_le hpm n c hc)
      (freezeAt_stopped_ge (explore_reachable _ _ _) hn c hc)
  have hpos : 0 < L.length := by
    unfold frozenHoleCount at hcount
    change 0 < (A.final T).holes.length at hcount
    rw [hf] at hcount
    exact hcount
  have hfirst : (L.map List.length)[0]? = some (32 * p) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hpos, Option.map_some,
      hl _ (List.getElem_mem hpos)]
  have hfind : (L.map List.length).findIdx? (fun z => decide (z = 32 * p)) = some 0 := by
    apply List.findIdx?_eq_some_iff_getElem.mpr
    have ht := (List.getElem?_eq_some_iff.mp hfirst).choose
    refine ⟨ht, ?_, by omega⟩
    rw [List.getElem?_eq_getElem ht] at hfirst
    simp [Option.some.inj hfirst]
  refine ⟨n, 0, fun k hk => ?_, ?_⟩
  · intro P
    have hk' := run_freeze p k (fun j hj => hsteps j (by omega))
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hsteps k hk)
    obtain ⟨i, hi⟩ := find_small_of_next p (A.explore T k) hd
    have hs := freeze_choice_eq p (A.explore T k) i hi
    rw [hd] at hs
    rw [show P.run T k = (A.explore T k, .freeze) from hk']
    exact Option.isSome_iff_exists.mpr ((Option.map_eq_some_iff.mp hs).imp fun _ h => h.1)
  · intro S
    rw [show S = (A.explore T n, LargeHoleStage.freeze) from he]
    exact ⟨hfirst, rfl, hfind, hl⟩

/-- The staged policy enters the daughter trial with inverse-cube probability. -/
theorem boltzmann_policy_enters_daughter_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 1 ≤ p →
      ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤ boltzmann 1 {T | DaughterEntry p T} := by
  obtain ⟨c, hc, h⟩ := boltzmann_frozenHoleCount_pos_ge
  refine ⟨c / (32 : ℝ) ^ 3, by positivity, fun p hp => ?_⟩
  have he : c / (32 : ℝ) ^ 3 / (p : ℝ) ^ 3 = c / ((32 * p : ℕ) : ℝ) ^ 3 := by
    push_cast
    rw [div_div, mul_pow]
  rw [he]
  refine (h (32 * p) (by omega)).trans (measure_mono_ae ?_)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with T ht hcount
  let : Finite T.Dart := ht.1
  exact policy_enters_daughter hp ht.2 hcount

end Lemma25Node
end PlanarMapsGrowthFragmentations
