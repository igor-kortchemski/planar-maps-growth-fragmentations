/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTailPeeling

/-!
# Discrete paths beyond a height window
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Lemma22Proof

/-- All layer sizes vanish beyond the largest vertex height of a finite map. -/
theorem sizeAtHeight_eq_zero {A : PeelingAlgorithm} {T : Triangulation} [Finite T.Dart]
    {r : ℕ} (hr : (⨆ x, T.height x) < r) (u : Ulam) : A.sizeAtHeight T u r = 0 := by
  let : Finite T.toRootedMap.Vertex := inferInstanceAs (Finite (Quotient _))
  have hh (x : T.toRootedMap.Vertex) : T.height x < r :=
    (Finite.le_ciSup_of_le x le_rfl).trans_lt hr
  have hf (d : T.Dart) : RootedMap.leftFace d ∈ T.ballFaces r :=
    Or.inr ⟨d, rfl, hh (RootedMap.origin d)⟩
  have hd (d : T.Dart) : d ∉ T.ballDarts r := by
    rintro ⟨_, hn | ⟨he, _⟩⟩
    · exact hn (hf d)
    · exact (hh (RootedMap.origin d)).ne he
  unfold PeelingAlgorithm.sizeAtHeight PeelingAlgorithm.firstLength
  apply dite_eq_right
  rintro ⟨k, d, hm, _⟩
  exact hd d hm

/-- On the event of bounded normalized vertex height the paths vanish after `H + 1`. -/
theorem rescaled_size_eq_zero {A : PeelingAlgorithm} {T : Triangulation} [Finite T.Dart]
    {p : ℕ} (hp : 1 ≤ p) {H : ℝ} (hH : ((⨆ x, T.height x : ℕ) : ℝ) < H * √(p : ℝ))
    {t : ℝ≥0} (ht : H + 1 < t) (u : Ulam) :
    A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ = 0 := by
  have hs : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  apply sizeAtHeight_eq_zero
  apply (Nat.le_floor_iff (by positivity)).2
  rw [Nat.cast_succ]
  calc
    _ ≤ H * √(p : ℝ) + √(p : ℝ) := by linarith
    _ ≤ √(p : ℝ) * t := by
      rw [← add_one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg _)

/-- The normalized largest height has a uniform fifth-power probability bound. -/
theorem normalized_height_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 1 ≤ p → ∀ H : ℝ, 0 < H →
      boltzmann p {T | H * √(p : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
        ENNReal.ofReal (C / H ^ 5) := by
  obtain ⟨C, hC, h⟩ := HeightTail.T2b.boltzmann_height_tail
  refine ⟨C, hC, fun p hp H hH => ?_⟩
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have he : C * (p : ℝ) ^ 2 * √(p : ℝ) / (H * √(p : ℝ)) ^ 5 = C / H ^ 5 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg p)]
    have hr : √((√(p : ℝ)) ^ 2) = √(p : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hr]
    field_simp
  simpa only [he] using h p hp (H * √(p : ℝ)) (mul_pos hH hs)

end PlanarMapsGrowthFragmentations.Lemma22Proof
