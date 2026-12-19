/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFJump

/-!
# The ideal active interval on the infinite line

The interval stores only active vertices. A false label denotes a low vertex.
An edge has offset `j` if its left endpoint is the entry at index `j`.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- The two orientations of a downward jump are distinct, including at size zero. -/
inductive OrientedJump
  | grow
  | left (k : ℕ)
  | right (k : ℕ)
  deriving DecidableEq

/-- The update up to the singleton fallback and layer completion. -/
def idealRaw (l : List Bool) (j : ℕ) : OrientedJump → List Bool
  | .grow => l.take (j + 1) ++ true :: l.drop (j + 1)
  | .left k => l.take (j + 1 - k) ++ l.drop (j + 1)
  | .right k => l.take (j + 1) ++ l.drop (j + 1 + k)

/-- When the active interval disappears, the third vertex of the peeled face starts
a new singleton interval. -/
def idealRetain (l : List Bool) : List Bool := if l = [] then [true] else l

/-- The new layer starts once every retained vertex is high. -/
def idealFinish (l : List Bool) : List Bool :=
  if false ∈ l then l else l.map (fun _ => false)

/-- The active labels after one idealized peel. -/
def idealStep (l : List Bool) (j : ℕ) (e : OrientedJump) : List Bool :=
  idealFinish (idealRetain (idealRaw l j e))

/-- The active interval can always continue in the infinite-boundary model. -/
theorem idealStep_nonempty (l : List Bool) (j : ℕ) (e : OrientedJump) :
    idealStep l j e ≠ [] := by
  intro h
  have hh := congrArg List.length h
  unfold idealStep idealFinish at hh
  split at hh <;> simp only [List.length_map, List.length_nil] at hh
  all_goals
    unfold idealRetain at hh
    split at hh
    · simp at hh
    · exact ‹idealRaw l j e ≠ []› (List.length_eq_zero_iff.mp hh)

private theorem idealStep_length_eq (l : List Bool) (j : ℕ) (e : OrientedJump) :
    (idealStep l j e).length = max 1 (idealRaw l j e).length := by
  unfold idealStep idealFinish
  split
  all_goals
    simp only [List.length_map, idealRetain]
    split <;> rename_i hh
    · simp [hh]
    · have hp : 0 < (idealRaw l j e).length := List.length_pos_iff.mpr hh
      exact (max_eq_right hp).symm

/-- Creation increments the active length by one. -/
theorem idealStep_grow_length (l : List Bool) (j : ℕ) :
    (idealStep l j .grow).length = l.length + 1 := by
  rw [idealStep_length_eq]
  simp only [idealRaw, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- A negative jump removes at most its size. On a central step, its far side survives. -/
theorem idealStep_split_bounds {l : List Bool} {j : ℕ} (hj : j < l.length) (k : ℕ) :
    l.length - k ≤ (idealStep l j (.left k)).length ∧
      l.length - (j + 1) ≤ (idealStep l j (.left k)).length ∧
      (idealStep l j (.left k)).length ≤ l.length ∧
    l.length - k ≤ (idealStep l j (.right k)).length ∧
      j + 1 ≤ (idealStep l j (.right k)).length ∧
      (idealStep l j (.right k)).length ≤ l.length := by
  simp only [idealStep_length_eq, idealRaw, List.length_append, List.length_take, List.length_drop]
  omega

/-- A peel cannot overshoot the target length when it starts strictly below it. -/
theorem idealStep_no_overshoot {l : List Bool} {j B : ℕ} (hj : j < l.length)
    (hB : l.length < B) (e : OrientedJump) :
    (idealStep l j e).length ≤ B := by
  cases e with
  | grow => rw [idealStep_grow_length]; omega
  | left k => exact (idealStep_split_bounds hj k).2.2.1.trans hB.le
  | right k => exact (idealStep_split_bounds hj k).2.2.2.2.2.trans hB.le

/-- The layer is complete exactly when the pre-relabeling interval has no low vertex. -/
def idealLayerComplete (l : List Bool) (j : ℕ) (e : OrientedJump) : Prop :=
  false ∉ idealRetain (idealRaw l j e)

/-- Each step within the same layer has at most as many low labels as previously. -/
theorem idealStep_count_low {l : List Bool} {j : ℕ} {e : OrientedJump}
    (h : ¬ idealLayerComplete l j e) :
    (idealStep l j e).count false ≤ l.count false := by
  have hmem : false ∈ idealRetain (idealRaw l j e) := by simpa [idealLayerComplete] using h
  have hr : idealRaw l j e ≠ [] := by
    intro he
    simp [idealRetain, he] at hmem
  rw [idealStep, idealFinish, ite_eq_left hmem, idealRetain, ite_eq_right hr]
  cases e with
  | grow =>
    simp only [idealRaw, List.count_append, List.count_cons_of_ne
      (show true ≠ false from Bool.noConfusion)]
    rw [← List.count_append, List.take_append_drop]
  | left k =>
    have hh := List.take_sublist_take_left (l := l) (show j + 1 - k ≤ j + 1 by omega)
    have hsub := hh.append (List.Sublist.refl (l.drop (j + 1)))
    exact hsub.count_le false |>.trans_eq (by rw [List.take_append_drop])
  | right k =>
    have hh := List.drop_sublist_drop_left l (show j + 1 ≤ j + 1 + k by omega)
    have hsub := (List.Sublist.refl (l.take (j + 1))).append hh
    exact hsub.count_le false |>.trans_eq (by rw [List.take_append_drop])

open scoped BigOperators

/-- Real expectation of the active-length potential after one independent oriented jump. -/
noncomputable def idealPotentialMean (l : List Bool) (j : ℕ) : ℝ :=
  (1 / Real.sqrt 3) * walkPotential (idealStep l j .grow).length +
    ∑' k : ℕ, orientedJumpWeight k *
      (walkPotential (idealStep l j (.left k)).length +
        walkPotential (idealStep l j (.right k)).length)

/-- On every selected edge, one orientation of an overshoot retains at least half the
active interval. Its contribution is additional to the killed-walk potential. -/
theorem idealPotentialMean_ge {l : List Bool} {j : ℕ} (hj : j < l.length) :
    walkPotential l.length + tailMass l.length *
        walkPotential (max (j + 1) (l.length - (j + 1))) ≤ idealPotentialMean l j := by
  let a := l.length
  let m := max (j + 1) (a - (j + 1))
  let p (k : ℕ) := orientedJumpWeight k *
    (walkPotential (idealStep l j (.left k)).length +
      walkPotential (idealStep l j (.right k)).length)
  have ha : 1 ≤ a := by omega
  have hn (k : ℕ) : 0 ≤ walkPotential k := by
    rw [← walkPotential_zero]
    exact walkPotential_monotone (Nat.zero_le k)
  have hsum : Summable p := by
    apply (orientedJumpWeight_summable.mul_left (walkPotential a + walkPotential a)).of_nonneg_of_le
    · intro k
      exact mul_nonneg (orientedJumpWeight_pos k).le (add_nonneg (hn _) (hn _))
    intro k
    rw [mul_comm _ (orientedJumpWeight k)]
    have hk := idealStep_split_bounds hj k
    exact mul_le_mul_of_nonneg_left
      (add_le_add (walkPotential_monotone hk.2.2.1) (walkPotential_monotone hk.2.2.2.2.2))
      (orientedJumpWeight_pos k).le
  have hsmall : walkPotential a ≤ (1 / Real.sqrt 3) * walkPotential (a + 1) +
      ∑ k ∈ Finset.range a, p k := by
    simpa only [Finset.Ico_self, Finset.sum_empty, add_zero, p] using
      (walkPotential_drift_truncated ha (le_rfl : a ≤ a)
        (fun k => (idealStep l j (.left k)).length)
        (fun k => (idealStep l j (.right k)).length)
        (fun k _ => (idealStep_split_bounds hj k).1)
        (fun k _ => (idealStep_split_bounds hj k).2.2.2.1))
  have hlarge : tailMass a * walkPotential m ≤ ∑' k, p (k + a) := by
    rw [← (orientedJumpWeight_tail ha).tsum_eq, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((orientedJumpWeight_tail ha).summable.mul_right _) ((summable_nat_add_iff a).mpr hsum)
    apply mul_le_mul_of_nonneg_left _ (orientedJumpWeight_pos _).le
    have hk := idealStep_split_bounds hj (k + a)
    dsimp [m]
    rcases le_total (j + 1) (a - (j + 1)) with hh | hh
    · rw [max_eq_right hh]
      exact (walkPotential_monotone hk.2.1).trans (le_add_of_nonneg_right (hn _))
    · rw [max_eq_left hh]
      exact (walkPotential_monotone hk.2.2.2.2.1).trans (le_add_of_nonneg_left (hn _))
  change walkPotential a + tailMass a * walkPotential m ≤
    (1 / Real.sqrt 3) * walkPotential (idealStep l j .grow).length + ∑' k, p k
  rw [idealStep_grow_length, ← hsum.sum_add_tsum_nat_add a, ← add_assoc]
  exact add_le_add hsmall hlarge

/-- The nonpositive jump size, with creation assigned loss zero. -/
def OrientedJump.loss : OrientedJump → ℕ
  | .grow => 0
  | .left k | .right k => k

/-- The fraction of active vertices carrying a high label. -/
noncomputable def idealHighFraction (l : List Bool) : ℝ := (l.count true : ℝ) / l.length

private theorem idealRetain_high_count (l : List Bool) (j : ℕ) (e : OrientedJump) :
    (idealRetain (idealRaw l j e)).count true ≤ l.count true + 1 := by
  unfold idealRetain
  split
  · simp
  · cases e with
    | grow =>
      simp only [idealRaw, List.count_append, List.count_cons_self]
      rw [← Nat.add_assoc, ← List.count_append, List.take_append_drop]
    | left k =>
      have hh := List.take_sublist_take_left (l := l) (show j + 1 - k ≤ j + 1 by omega)
      have hs := hh.append (List.Sublist.refl (l.drop (j + 1)))
      exact (hs.count_le true).trans (by rw [List.take_append_drop]; omega)
    | right k =>
      have hh := List.drop_sublist_drop_left l (show j + 1 ≤ j + 1 + k by omega)
      have hs := (List.Sublist.refl (l.take (j + 1))).append hh
      exact (hs.count_le true).trans (by rw [List.take_append_drop]; omega)

private theorem idealFinish_length (l : List Bool) : (idealFinish l).length = l.length := by
  unfold idealFinish
  split <;> simp only [List.length_map]

private theorem idealFinish_fraction (l : List Bool) (hn : l ≠ []) :
    (if false ∈ l then (0 : ℝ) else 1) + idealHighFraction (idealFinish l) =
      idealHighFraction l := by
  unfold idealFinish
  split
  · simp
  · rename_i h
    have hc : l.count true = l.length := List.count_eq_length.mpr (by
      intro b hb
      cases b
      · exact False.elim (h hb)
      · rfl)
    have hlen : (l.length : ℝ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff.mpr hn).ne'
    simp [hc, idealHighFraction, List.map_const', List.count_replicate, hlen]

/-- The number of completed layers plus the fraction of high labels can gain at most
`(1 + loss) / activeLength` in one peel. The reset at completion consumes one whole
unit of high-label fraction. -/
theorem idealLayer_progress {l : List Bool} {j : ℕ} (hj : j < l.length)
    (e : OrientedJump) :
    (if idealLayerComplete l j e then (1 : ℝ) else 0) +
        idealHighFraction (idealStep l j e) ≤
      idealHighFraction l + (1 + (e.loss : ℝ)) / l.length := by
  classical
  let r := idealRetain (idealRaw l j e)
  have he : (idealFinish r).length = r.length := idealFinish_length r
  have hn : r ≠ [] := by
    intro hr
    exact idealStep_nonempty l j e
      (List.length_eq_zero_iff.mp (by simpa [r, idealStep, hr] using he))
  have hr0 : (0 : ℝ) < r.length := by exact_mod_cast List.length_pos_iff.mpr hn
  have hl0 : (0 : ℝ) < l.length := by exact_mod_cast j.zero_le.trans_lt hj
  have hcount : (r.count true : ℝ) ≤ (l.count true : ℝ) + 1 := by
    exact_mod_cast idealRetain_high_count l j e
  have hlen : (l.length : ℝ) - (e.loss : ℝ) ≤ r.length := by
    have hh : l.length ≤ r.length + e.loss := by
      have hh' : (idealStep l j e).length = r.length := he
      cases e with
      | grow =>
        rw [idealStep_grow_length] at hh'
        simp [OrientedJump.loss, ← hh']
      | left k =>
        have hb := (idealStep_split_bounds hj k).1
        rw [hh'] at hb
        change l.length ≤ r.length + k
        omega
      | right k =>
        have hb := (idealStep_split_bounds hj k).2.2.2.1
        rw [hh'] at hb
        change l.length ≤ r.length + k
        omega
    have hh' : (l.length : ℝ) ≤ (r.length : ℝ) + (e.loss : ℝ) := by exact_mod_cast hh
    linarith
  have hg : idealHighFraction r ≤ 1 :=
    (div_le_one hr0).mpr (by exact_mod_cast (List.count_le_length (a := true) (l := r)))
  have hadd :
      idealHighFraction r * (l.length : ℝ) =
        (r.count true : ℝ) +
          idealHighFraction r * ((l.length : ℝ) - r.length) := by
    unfold idealHighFraction
    field_simp
    ring
  have hcomp : (if idealLayerComplete l j e then (1 : ℝ) else 0) +
      idealHighFraction (idealStep l j e) = idealHighFraction r := by
    have hh : idealLayerComplete l j e ↔ false ∉ r := Iff.rfl
    by_cases hm : false ∈ r
    · have hnot : ¬ idealLayerComplete l j e := fun hc => hh.mp hc hm
      simpa only [hnot, ite_false, hm, ite_true, idealStep] using idealFinish_fraction r hn
    · have hyes := hh.mpr hm
      simpa only [hyes, ite_true, hm, ite_false, idealStep] using idealFinish_fraction r hn
  rw [hcomp]
  change idealHighFraction r ≤ (l.count true : ℝ) / l.length + (1 + (e.loss : ℝ)) / l.length
  rw [← add_div, le_div_iff₀ hl0, hadd]
  have hh : idealHighFraction r * ((l.length : ℝ) - r.length) ≤ (e.loss : ℝ) := by
    calc
      _ ≤ idealHighFraction r * (e.loss : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by unfold idealHighFraction; positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)
  linarith


/-- The extra contribution from overshoots gives a uniform inverse-length drift at
every selected edge. -/
theorem idealPotentialMean_drift :
    ∃ c : ℝ, 0 < c ∧ ∀ (l : List Bool) (j : ℕ), j < l.length →
      walkPotential l.length + c / (l.length : ℝ) ≤ idealPotentialMean l j := by
  obtain ⟨c, C, D, hc, hC, hD, htail⟩ := orientedJumpWeight_tail_bounds
  obtain ⟨b, B, hb, hB, hpot⟩ := walkPotential_sqrt_bounds
  refine ⟨c * b / 8, by positivity, fun l j hj => ?_⟩
  let a := l.length
  let m := max (j + 1) (a - (j + 1))
  have ha : 1 ≤ a := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm : 1 ≤ m := le_trans (Nat.succ_le_succ (Nat.zero_le j)) (le_max_left _ _)
  have hma : (a : ℝ) ≤ 2 * m := by
    exact_mod_cast (show a ≤ 2 * m by
      have hl := le_max_left (j + 1) (a - (j + 1))
      have hr := le_max_right (j + 1) (a - (j + 1))
      omega)
  have ht := (htail a ha).1
  rw [(orientedJumpWeight_tail ha).tsum_eq] at ht
  have hcut : ((a + 1 : ℕ) : ℝ) ≤ 2 * a := by
    exact_mod_cast (show a + 1 ≤ 2 * a by omega)
  have he : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show -(2 : ℝ) ≤ -(3 / 2 : ℝ) by norm_num)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_ofNat] at hh
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num at hh ⊢
    exact hh
  have ht' : c * (1 / 4 * (a : ℝ) ^ (-(3 / 2) : ℝ)) ≤ tailMass a := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (↑(a + 1 : ℕ) : ℝ))
      hcut (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha'.le] at hh
    exact (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg ha'.le _)).trans hh
  have hroot : Real.sqrt (a : ℝ) / 2 ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow, Real.sq_sqrt ha'.le]
    linarith
  have hp : b * (Real.sqrt (a : ℝ) / 2) ≤ walkPotential m :=
    (mul_le_mul_of_nonneg_left hroot hb.le).trans (hpot m hm).1
  have hr : (a : ℝ) ^ (-(3 / 2) : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha', show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num,
      Real.rpow_neg_one]
  have hfinal : c * b / 8 / (a : ℝ) ≤ tailMass a * walkPotential m := by
    calc
      _ = (c * (1 / 4 * (a : ℝ) ^ (-(3 / 2) : ℝ))) *
          (b * (Real.sqrt (a : ℝ) / 2)) := by
        rw [show (c * b / 8 / (a : ℝ)) = c * b / 8 *
            ((a : ℝ) ^ (-(3 / 2) : ℝ) * Real.sqrt (a : ℝ)) by rw [hr, div_eq_mul_inv]]
        ring
      _ ≤ _ := by
        apply mul_le_mul ht' hp (by positivity)
        unfold tailMass
        exact mul_nonneg (by positivity) (orientedJumpWeight_pos a).le
  exact (add_le_add_right hfinal _).trans (idealPotentialMean_ge hj)


end LemmaF
end PlanarMapsGrowthFragmentations
