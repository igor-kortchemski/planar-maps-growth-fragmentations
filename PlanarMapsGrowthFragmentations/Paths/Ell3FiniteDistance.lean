/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Finite

/-!
# The cubic contraction estimate on finite tuples
-/

@[expose] public section

open Filter Set Topology Function
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

/-- A finite tuple, viewed as a sequence and padded by zero. -/
noncomputable def extendFin {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ :=
  Function.extend (fun i : Fin n => (i : ℕ)) x 0

private theorem extendFin_injective {n : ℕ} :
    Function.Injective (fun i : Fin n => (i : ℕ)) := Fin.val_injective

private theorem summable_fin_cube {n : ℕ} (x : Fin n → ℝ) : Summable fun i => x i ^ 3 := by
  exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)

/-- The cube of distance between rankings of finite tuples is bounded by the original cost. -/
theorem dist_ranked_extendFin_cube_le {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    dist (ranked (extendFin x)) (ranked (extendFin y)) ^ 3 ≤ ∑ i, |x i - y i| ^ 3 := by
  unfold extendFin
  rw [ranked_extend _ extendFin_injective x hx (summable_fin_cube x),
    ranked_extend _ extendFin_injective y hy (summable_fin_cube y), dist_cube]
  have hterm (k : ℕ) : |ranked x k - ranked y k| ^ 3 =
      if hk : k < n then
        |x (Tuple.sort x (Fin.rev ⟨k, hk⟩)) - y (Tuple.sort y (Fin.rev ⟨k, hk⟩))| ^ 3
      else 0 := by
    rw [ranked_fin_apply x hx (summable_fin_cube x), ranked_fin_apply y hy (summable_fin_cube y)]
    split_ifs with hk
    · rfl
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
    have hkn : ¬k < n := by simpa using hk
    rw [dite_eq_right hkn])]
  calc
    (∑ k ∈ Finset.range n, if hk : k < n then
        |x (Tuple.sort x (Fin.rev ⟨k, hk⟩)) - y (Tuple.sort y (Fin.rev ⟨k, hk⟩))| ^ 3 else 0) =
        ∑ k : Fin n, |x (Tuple.sort x k.rev) - y (Tuple.sort y k.rev)| ^ 3 := by
      symm
      exact Finset.sum_fin_eq_sum_range _
    _ ≤ ∑ k, |x k - y k| ^ 3 := cube_sum_tupleSort x y

/-- Ranking is a cubic contraction on every finite index type. -/
theorem dist_ranked_cube_le_fintype {J : Type*} [Fintype J] (x y : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    dist (ranked x) (ranked y) ^ 3 ≤ ∑ j, |x j - y j| ^ 3 := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have he : Function.Injective (fun i : Fin (Fintype.card J) => (i : ℕ)) := Fin.val_injective
  have hsum (z : Fin (Fintype.card J) → ℝ) : Summable fun i => z i ^ 3 := by
    exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  have hxr : ranked (extendFin (x ∘ e)) = ranked x := by
    unfold extendFin
    rw [ranked_extend _ he (x ∘ e) (fun i => hx (e i)) (hsum _), ranked_comp_equiv e x hx]
    exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  have hyr : ranked (extendFin (y ∘ e)) = ranked y := by
    unfold extendFin
    rw [ranked_extend _ he (y ∘ e) (fun i => hy (e i)) (hsum _), ranked_comp_equiv e y hy]
    exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  rw [← hxr, ← hyr]
  calc
    dist (ranked (extendFin (x ∘ e))) (ranked (extendFin (y ∘ e))) ^ 3 ≤
        ∑ i, |x (e i) - y (e i)| ^ 3 :=
      dist_ranked_extendFin_cube_le (x ∘ e) (y ∘ e) (fun i => hx (e i)) (fun i => hy (e i))
    _ = ∑ j, |x j - y j| ^ 3 := Equiv.sum_comp e (fun j => |x j - y j| ^ 3)

end NodeB2

end PlanarMapsGrowthFragmentations
