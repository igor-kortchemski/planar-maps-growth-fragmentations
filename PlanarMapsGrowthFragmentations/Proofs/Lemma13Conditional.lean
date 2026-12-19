/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Geometry
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13DriftLimit
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteConditional

/-!
# The oriented conditional height increment

The ordered list of perimeters after a peel distinguishes the two split orientations. This
retains information that would be lost by conditioning only on the larger child perimeter.
-/

@[expose] public section

open MeasureTheory
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Proposition3Finite Twigs

/-- Recover the peeling event from the number of holes and the first replacement perimeter. -/
def decodeEvent (l r : ℕ) (ps : List ℕ) : Event :=
  if ps.length = l + r then .close
  else if ps.length = l + 1 + r then .grow
  else .split (ps[l]?.getD 0 - 1)

/-- The decoder reads the ordered replacement, leaving unchanged prefixes and suffixes aside. -/
theorem decode_replacement (l r : List ℕ) (m : ℕ) (e : Event) :
    decodeEvent l.length r.length (l ++ replacementPerimeters m e ++ r) = e := by
  cases e with
  | close => simp [decodeEvent, replacementPerimeters]
  | grow => simp [decodeEvent, replacementPerimeters]; omega
  | split k =>
    simp [decodeEvent, replacementPerimeters, List.append_assoc]
    split
    · omega
    · split
      · omega
      · rfl

/-- The signed mean-height increment associated with an oriented event. Its value for closure
is immaterial when the current perimeter is at least three. -/
noncomputable def eventIncrement (m j : ℕ) : Event → ℝ
  | .close => 0
  | .grow => growIncrement m j
  | .split k => splitIncrement m j k

/-- The ordered event law conditioned on the history, expressed through the unchanged prefix
and suffix of the ordered perimeter list. -/
theorem one_step_event_law (A : PeelingAlgorithm) {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (F : Event → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, F (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length))
        ∂boltzmann T.perimeter) / boltzmann T.perimeter S =
      ∑' E : {E // Admissible c.length E},
        ENNReal.ofReal (eventWeight c.length E.val) * F E.val := by
  have hdec (E : Event) : decodeEvent L.length R.length
      (L.map List.length ++ replacementPerimeters c.length E ++ R.map List.length) = E := by
    simpa only [List.length_map] using
      decode_replacement (L.map List.length) (R.map List.length) c.length E
  simpa only [List.length_map, hdec] using
    one_step_conditional reachableRegions A hh hk hn
      (fun ps => F (decodeEvent (L.map List.length).length (R.map List.length).length ps))

/-- The conditional law of the oriented increment, tested against an arbitrary nonnegative
observable and expressed using the known prefix and suffix lengths in the history. -/
theorem one_step_height_law (A : PeelingAlgorithm) {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (j : ℕ) (F : ℝ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, F (eventIncrement c.length j
        (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length)))
        ∂boltzmann T.perimeter) / boltzmann T.perimeter S =
      ∑' E : {E // Admissible c.length E},
        ENNReal.ofReal (eventWeight c.length E.val) * F (eventIncrement c.length j E.val) :=
  one_step_event_law A hh hk hn (F ∘ eventIncrement c.length j)

/-- At the root-twig peel, the ordered event applied to the old high count gives the actual
change of mean height. -/
theorem decoded_root_height_increment {A : PeelingAlgorithm} {T : Triangulation} (hA : A.IsLayers)
    {i n : ℕ} {d : T.Dart} {L R : List (List T.Dart)}
    (hm : 3 ≤ (A.cycle T [] i).length)
    (hh : (A.explore T n).holes = L ++ A.cycle T [] i :: R)
    (hd : d ∈ A.cycle T [] i) (hn : A.next T (A.explore T n) = some d)
    (hq : ((newCycles d (A.cycle T [] i))[0]?) = some (A.cycle T [] (i + 1))) :
    meanHeight (A.cycle T [] (i + 1)) - meanHeight (A.cycle T [] i) =
      eventIncrement (A.cycle T [] i).length (highCount (A.cycle T [] i))
        (decodeEvent L.length R.length ((A.explore T (n + 1)).holes.map List.length)) := by
  let c := A.cycle T [] i
  let q := A.cycle T [] (i + 1)
  have hc : c ∈ (A.explore T n).holes := by rw [hh]; simp [c]
  have hreach := explore_reachable A T n
  obtain ⟨S, hS⟩ := reachableRegions T _ hreach
  rw [explore_succ_of_some hn, peel_holes_append hS hh hd, List.map_append, List.map_append,
    replacement_perimeters _ hd _ rfl, ← List.length_map (f := List.length) (as := L),
    ← List.length_map (f := List.length) (as := R), decode_replacement]
  change meanHeight q - meanHeight c = eventIncrement c.length (highCount c)
    (event d (after d c))
  cases he : event d (after d c) with
  | close =>
    have hclose : after d c = [T.edge d] := by
      unfold event at he
      split at he
      · assumption
      · split at he <;> cases he
    have hlen := Twigs.length_cons_after hd
    rw [hclose] at hlen
    simp at hlen
    omega
  | grow =>
    obtain ⟨j, r, hp, -, hg⟩ :=
      grow_profile_of_isLayers hA hc hd hn he (mem_newCycles.mp (List.mem_of_getElem? hq))
    simpa only [eventIncrement, (hp.counts (by omega)).2] using hg
  | split k => exact (split_mean_of_isLayers hA hc hd hn he hq).1

private def admissibleEquivLarge (m : ℕ) (hm : 3 ≤ m) :
    {e // Admissible m e} ≃ Unit ⊕ Fin m where
  toFun
    | ⟨.close, h⟩ => False.elim (by change m = 2 at h; omega)
    | ⟨.grow, _⟩ => .inl ()
    | ⟨.split k, h⟩ => .inr ⟨k, h⟩
  invFun
    | .inl _ => ⟨.grow, trivial⟩
    | .inr k => ⟨.split k, k.isLt⟩
  left_inv := by
    rintro ⟨e, he⟩
    cases e
    · change m = 2 at he
      omega
    · rfl
    · rfl
  right_inv := by rintro (⟨⟩ | ⟨_, _⟩) <;> rfl

/-- At perimeter at least three, the oriented law consists of growth and a finite split sum. -/
theorem tsum_events_large {m : ℕ} (hm : 3 ≤ m) (F : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible m e}, F e.val) = F .grow + ∑ k ∈ Finset.range m, F (.split k) := by
  classical
  rw [← (admissibleEquivLarge m hm).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type]
  simp [admissibleEquivLarge]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (.split k)) m]

/-- The ordered law gives the second moment. -/
theorem heightStepMean_square (hZ : PartitionFunction) {m j : ℕ} (hm : 3 ≤ m) :
    (∑' E : {E // Admissible m E},
      ENNReal.ofReal (eventWeight m E.val) * ENNReal.ofReal (eventIncrement m j E.val ^ 2)) =
      ENNReal.ofReal (secondMoment m j) := by
  rw [tsum_events_large hm (fun e => ENNReal.ofReal (eventWeight m e) *
    ENNReal.ofReal (eventIncrement m j e ^ 2))]
  simp only [eventIncrement, eventWeight, secondMoment]
  have hg := K1Weights.bNew_nonneg hZ (show 1 ≤ m by omega)
  have hs (l : ℕ) (hl : l ∈ Finset.range m) :=
    K1Weights.bSplit_nonneg hZ (show 1 ≤ m by omega) (Finset.mem_range.mp hl)
  rw [← ENNReal.ofReal_mul hg]
  have hF (l : ℕ) (hl : l ∈ Finset.range m) :
      ENNReal.ofReal (bSplit m l) * ENNReal.ofReal (splitIncrement m j l ^ 2) =
        ENNReal.ofReal (bSplit m l * splitIncrement m j l ^ 2) :=
    (ENNReal.ofReal_mul (hs l hl)).symm
  have hnon (l : ℕ) (hl : l ∈ Finset.range m) :
      0 ≤ bSplit m l * splitIncrement m j l ^ 2 :=
    mul_nonneg (hs l hl) (sq_nonneg _)
  rw [Finset.sum_congr rfl hF, ← ENNReal.ofReal_sum_of_nonneg hnon,
    ← ENNReal.ofReal_add (mul_nonneg hg (sq_nonneg _)) (Finset.sum_nonneg hnon)]


/-- At perimeter at least three, the square of the height increment conditioned on the history
has mean `secondMoment`. -/
theorem conditional_secondMoment (hZ : PartitionFunction) (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (hm : 3 ≤ c.length) (j : ℕ) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal ((eventIncrement c.length j
        (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length))) ^ 2)
        ∂boltzmann T.perimeter) / boltzmann T.perimeter S =
      ENNReal.ofReal (secondMoment c.length j) := by
  dsimp only
  rw [one_step_height_law A hh hk hn j (fun x => ENNReal.ofReal (x ^ 2))]
  exact heightStepMean_square hZ hm

/-- The ordered law gives the shifted first moment. -/
theorem heightStepMean_shift (hZ : PartitionFunction) {m j : ℕ} (hm : 3 ≤ m) (hj : j ≤ m) :
    (∑' E : {E // Admissible m E},
      ENNReal.ofReal (eventWeight m E.val) * ENNReal.ofReal (1 + eventIncrement m j E.val)) =
      ENNReal.ofReal (1 + drift m j) := by
  rw [tsum_events_large hm (fun e => ENNReal.ofReal (eventWeight m e) *
    ENNReal.ofReal (1 + eventIncrement m j e))]
  simp only [eventIncrement, eventWeight, drift]
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hg := K1Weights.bNew_nonneg hZ (show 1 ≤ m by omega)
  have hgr : 0 ≤ 1 + growIncrement m j := by
    have H := (abs_le.mp (abs_grow_le (show 0 < m by omega) hj)).1
    have h₁ : 1 / (m : ℝ) ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast (show
      1 ≤ m by omega))
    linarith
  have hsl (l : ℕ) (hl : l ∈ Finset.range m) :
      0 ≤ 1 + splitIncrement m j l := by
    have h := Finset.mem_range.mp hl
    have H := (abs_le.mp (abs_splitIncrement_le h hj)).1
    have h₁ : ((min l (m - l - 1) : ℕ) : ℝ) / m ≤ 1 :=
      (div_le_one hm').mpr (by exact_mod_cast (show min l (m - l - 1) ≤ m by omega))
    linarith
  have hs (l : ℕ) (hl : l ∈ Finset.range m) :=
    K1Weights.bSplit_nonneg hZ (show 1 ≤ m by omega) (Finset.mem_range.mp hl)
  have hF (l : ℕ) (hl : l ∈ Finset.range m) :
      ENNReal.ofReal (bSplit m l) * ENNReal.ofReal (1 + splitIncrement m j l) =
        ENNReal.ofReal (bSplit m l * (1 + splitIncrement m j l)) :=
    (ENNReal.ofReal_mul (hs l hl)).symm
  have hnon (l : ℕ) (hl : l ∈ Finset.range m) :
      0 ≤ bSplit m l * (1 + splitIncrement m j l) :=
    mul_nonneg (hs l hl) (hsl l hl)
  rw [← ENNReal.ofReal_mul hg, Finset.sum_congr rfl hF, ← ENNReal.ofReal_sum_of_nonneg hnon,
    ← ENNReal.ofReal_add (mul_nonneg hg hgr) (Finset.sum_nonneg hnon)]
  congr 1
  have hprob := K1Weights.peeling_probabilities hZ (show 1 ≤ m by omega)
  simp only [ite_eq_right (by omega : m ≠ 2), add_zero] at hprob
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  linarith


/-- A nonnegative shift of the signed increment gives the conditional first moment without
needing to totalize the signed conditional integral on null histories. -/
theorem conditional_shifted_drift (hZ : PartitionFunction) (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (hm : 3 ≤ c.length) {j : ℕ} (hj : j ≤ c.length) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (1 + eventIncrement c.length j
        (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length)))
        ∂boltzmann T.perimeter) / boltzmann T.perimeter S =
      ENNReal.ofReal (1 + drift c.length j) := by
  dsimp only
  rw [one_step_height_law A hh hk hn j (fun x => ENNReal.ofReal (1 + x))]
  exact heightStepMean_shift hZ hm hj

/-- Conditioned on the history, the split retaining the arc of perimeter `m-1` after the
peeled dart has the probability of its specified orientation. -/
theorem conditional_omit_one_low (A : PeelingAlgorithm) {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (hm : 4 ≤ c.length) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, if decodeEvent L.length R.length
        ((A.explore U (n + 1)).holes.map List.length) = .split (c.length - 2)
        then 1 else 0 ∂boltzmann T.perimeter) / boltzmann T.perimeter S =
      ENNReal.ofReal (bSplit c.length (c.length - 2)) := by
  dsimp only
  rw [one_step_event_law A hh hk hn (fun e => if e = .split (c.length - 2) then 1 else 0),
    tsum_events_large (show 3 ≤ c.length by omega) (fun e =>
      ENNReal.ofReal (eventWeight c.length e) *
        (if e = .split (c.length - 2) then 1 else 0))]
  simp only [reduceCtorEq, ite_false, mul_zero, zero_add, Event.split.injEq, eventWeight]
  rw [Finset.sum_eq_single_of_mem (c.length - 2) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [ite_eq_right hj, mul_zero]

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
