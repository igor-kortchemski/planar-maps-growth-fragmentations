/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSuperHistory
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Drift of the tagged replacement weights
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs
namespace Super

open PeelingD2 Proposition3Finite

/-- The weight of a tagged perimeter. -/
noncomputable def taggedWeight (b : ℝ) (z : ℕ × Bool) : ℝ :=
  if z.2 then uWeight z.1 else b * volumeWeight z.1

theorem taggedWeight_nonneg {b : ℝ} (hb : 0 ≤ b) (z : ℕ × Bool) :
    0 ≤ taggedWeight b z := by
  have hg : 0 ≤ volumeWeight z.1 := by
    by_cases h : 1 ≤ z.1
    · exact (K1Weights.volumeWeight_pos h).le
    · have hz : z.1 = 0 := by omega
      norm_num [hz, volumeWeight]
  unfold taggedWeight
  split
  · exact mul_nonneg (Nat.cast_nonneg _) hg
  · exact mul_nonneg hb hg

/-- Total weight of a list of tagged perimeters. -/
noncomputable def total (b : ℝ) (P : List (ℕ × Bool)) : ℝ := (P.map (taggedWeight b)).sum

theorem total_nonneg {b : ℝ} (hb : 0 ≤ b) (P : List (ℕ × Bool)) : 0 ≤ total b P := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
  exact taggedWeight_nonneg hb z

theorem total_append (b : ℝ) (P Q : List (ℕ × Bool)) :
    total b (P ++ Q) = total b P + total b Q := by
  simp [total]

private theorem replacement_le {b : ℝ} (bad : Bool) {m : ℕ}
    (e : {e // Admissible m e}) :
    total b (replacement b bad (replacementPerimeters m e.val)) ≤
      ((replacementPerimeters m e.val).map (fun q => taggedWeight b (q, bad))).sum := by
  obtain ⟨e, he⟩ := e
  cases e with
  | close => simp [total, replacement, replacementPerimeters]
  | grow => simp [total, replacement, replacementPerimeters]
  | split k =>
    have hk : k < m := he
    cases bad with
    | true => simp [total, replacement, replacementPerimeters]
    | false =>
      simp only [total, replacementPerimeters, replacement, Bool.false_or]
      split
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        apply add_le_add_right
        by_cases h : (↑(m - k) : ℝ) ≤ b
        · simpa [taggedWeight, h] using uWeight_le_of_le (by omega : 1 ≤ m - k)
            (ε := b) (p := 1) (by simpa using h)
        · simp [taggedWeight, h]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        apply add_le_add_left
        by_cases h : (k : ℝ) + 1 ≤ b
        · simpa [taggedWeight, h] using uWeight_le_of_le (by omega : 1 ≤ k + 1)
            (ε := b) (p := 1) (by simpa using h)
        · simp [taggedWeight, h]

private def eventEquiv (m : ℕ) :
    {e // Admissible m e} ≃ ({_u : Unit // m = 2} ⊕ (Unit ⊕ Fin m)) where
  toFun
    | ⟨.close, h⟩ => .inl ⟨(), h⟩
    | ⟨.grow, _⟩ => .inr (.inl ())
    | ⟨.split k, h⟩ => .inr (.inr ⟨k, h⟩)
  invFun
    | .inl u => ⟨.close, u.property⟩
    | .inr (.inl _) => ⟨.grow, trivial⟩
    | .inr (.inr k) => ⟨.split k, k.isLt⟩
  left_inv := by rintro ⟨e, he⟩; cases e <;> rfl
  right_inv := by
    rintro (⟨⟨⟩, _⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (m : ℕ) (F : Event → ℝ≥0∞) (hclose : F .close = 0) :
    (∑' e : {e // Admissible m e}, F e.val) =
      F .grow + ∑ k ∈ Finset.range m, F (.split k) := by
  classical
  rw [← (eventEquiv m).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [eventEquiv, hclose]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (.split k)) m]


private theorem mean_le {b : ℝ} (hb : 0 ≤ b) (bad : Bool) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * taggedWeight b (m + 1, bad) +
      ∑ k ∈ Finset.range m, bSplit m k *
        (taggedWeight b (k + 1, bad) + taggedWeight b (m - k, bad)) ≤
      taggedWeight b (m, bad) := by
  cases bad with
  | true => simpa [taggedWeight] using (uWeight_mean partitionFunction hm).le
  | false =>
    have h := mul_le_mul_of_nonneg_left (volumeWeight_supermean partitionFunction hm) hb
    simp only [taggedWeight, Bool.false_eq_true, ite_false]
    rw [mul_add, Finset.mul_sum] at h
    convert h using 1
    rw [Finset.sum_congr rfl (fun k _ => show
      bSplit m k * (b * volumeWeight (k + 1) + b * volumeWeight (m - k)) =
        b * (bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k))) by ring)]
    ring

/-- The conditional expected replacement weight is at most the selected hole's weight. -/
theorem replacement_mean_le {b : ℝ} (hb : 0 ≤ b) (bad : Bool) {m : ℕ} (hm : 1 ≤ m) :
    (∑' e : {e // Admissible m e}, ENNReal.ofReal (eventWeight m e.val) *
      ENNReal.ofReal (total b (replacement b bad (replacementPerimeters m e.val)))) ≤
      ENNReal.ofReal (taggedWeight b (m, bad)) := by
  calc
    _ ≤ ∑' e : {e // Admissible m e}, ENNReal.ofReal (eventWeight m e.val) *
        ENNReal.ofReal (((replacementPerimeters m e.val).map
          (fun q => taggedWeight b (q, bad))).sum) :=
      by
        apply ENNReal.tsum_le_tsum
        intro e
        gcongr
        exact replacement_le bad e
    _ ≤ _ := by
      rw [tsum_events m (fun e => ENNReal.ofReal (eventWeight m e) *
        ENNReal.ofReal (((replacementPerimeters m e).map
          (fun q => taggedWeight b (q, bad))).sum)) (by simp [replacementPerimeters])]
      simp only [eventWeight, replacementPerimeters, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      have hnew : 0 ≤ bNew m := eventWeight_nonneg hm (E := .grow) trivial
      have hs (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ bSplit m k :=
        eventWeight_nonneg hm (E := .split k) (Finset.mem_range.mp hk)
      have ht (k : ℕ) (hk : k ∈ Finset.range m) :
          0 ≤ bSplit m k * (taggedWeight b (k + 1, bad) + taggedWeight b (m - k, bad)) :=
        mul_nonneg (hs k hk) (add_nonneg (taggedWeight_nonneg hb _) (taggedWeight_nonneg hb _))
      rw [← ENNReal.ofReal_mul hnew, Finset.sum_congr rfl (fun k hk =>
        (ENNReal.ofReal_mul (hs k hk)).symm), ← ENNReal.ofReal_sum_of_nonneg ht,
        ← ENNReal.ofReal_add (mul_nonneg hnew (taggedWeight_nonneg hb _)) (Finset.sum_nonneg ht)]
      exact ENNReal.ofReal_le_ofReal (mean_le hb bad hm)

end Super
end BadTwigs
end PlanarMapsGrowthFragmentations
