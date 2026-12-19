/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Completion
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Bounded

/-!
# Weighted census of annular completion records

A completion record specifies one marked annular hole and rooted disk
fillings at all other positions. The sum of the record weights is the
completion envelope in H3.
-/

@[expose] public section

open scoped ENNReal BigOperators Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

abbrev DiskClasses (k : ℕ) := Σ n : ℕ, triangulations n k
abbrev AnnularClasses (k p : ℕ) := Σ n : ℕ, census n k p

noncomputable def vertexWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalWeight ^ n)

private theorem annularClass_mass {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (∑' a : AnnularClasses k p, vertexWeight a.1) = ENNReal.ofReal (partition k p) := by
  rw [partition, ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold criticalWeight; positivity)
    (partition_summable hk hp)]
  rw [ENNReal.tsum_sigma' (fun a : AnnularClasses k p => vertexWeight a.1)]
  apply tsum_congr
  intro n
  simp only [tsum_fintype]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    vertexWeight, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  rfl

private theorem diskClass_mass {k : ℕ} (hk : 1 ≤ k) :
    (∑' a : DiskClasses k, vertexWeight a.1) = ENNReal.ofReal (Z k) := by
  rw [Z, ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold criticalWeight; positivity)]
  · rw [ENNReal.tsum_sigma' (fun a : DiskClasses k => vertexWeight a.1)]
    apply tsum_congr
    intro n
    simp only [tsum_fintype]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      vertexWeight, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
    rfl
  · exact partitionFunction.1 k hk

universe u v

private theorem finite_product_mass {ι : Type u} [Fintype ι] {X : ι → Type v}
    (w : ∀ i, X i → ℝ≥0∞) :
    (∑' f : ∀ i, X i, ∏ i, w i (f i)) = ∏ i, ∑' x : X i, w i x := by
  let P (ι : Type u) [Fintype ι] := ∀ (X : ι → Type v) (w : ∀ i, X i → ℝ≥0∞),
    (∑' f : ∀ i, X i, ∏ i, w i (f i)) = ∏ i, ∑' x : X i, w i x
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ ι X w
  · intro α β _ e ih X w
    let : Fintype α := Fintype.ofEquiv β e.symm
    have H := ih (fun i => X (e i)) (fun i => w (e i))
    let g : (∀ i, X (e i)) ≃ (∀ i, X i) := Equiv.piCongrLeft X e
    rw [← g.tsum_eq]
    convert H using 1
    · apply tsum_congr
      intro f
      exact (e.prod_comp fun i => w i (g f i)).symm.trans (by
        apply Finset.prod_congr rfl
        intro i _
        exact congrArg (w (e i)) (Equiv.piCongrLeft'_symm_apply_apply X e.symm f i))
    · exact (e.prod_comp fun i => ∑' x : X i, w i x).symm
  · intro X w
    simp
  · intro α _ ih X w
    rw [← (Equiv.piOptionEquivProd (β := X)).symm.tsum_eq,
      ENNReal.tsum_prod', Fintype.prod_option]
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk,
      ENNReal.tsum_mul_left]
    rw [ih, ← ENNReal.tsum_mul_right]


/-- A marked annular filling position and the census classes of all fillings. -/
abbrev CompletionRecord {ι : Type*} (p : ℕ) (ℓ : ι → ℕ) :=
  Σ i : ι, AnnularClasses (ℓ i) p × (∀ j : {j // j ≠ i}, DiskClasses (ℓ j))

/-- The vertex weight of a completion record. -/
noncomputable def completionRecordWeight {ι : Type*} [Fintype ι] (p : ℕ)
    (ℓ : ι → ℕ) (a : CompletionRecord p ℓ) : ℝ≥0∞ := by
  classical
  exact vertexWeight a.2.1.1 * ∏ j : {j // j ≠ a.1}, vertexWeight (a.2.2 j).1

/-- Summing all records gives the annular completion partition function. -/
theorem completionRecord_mass {ι : Type*} [Fintype ι] (p : ℕ) (hp : 1 ≤ p)
    (ℓ : ι → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (∑' a : CompletionRecord p ℓ, completionRecordWeight p ℓ a) =
      ENNReal.ofReal (completionWeight p ℓ) := by
  classical
  rw [ENNReal.tsum_sigma' (completionRecordWeight p ℓ), tsum_fintype, completionWeight,
    ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [completionRecordWeight, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
    have hh := finite_product_mass (fun (j : {j // j ≠ i}) (x : DiskClasses (ℓ j)) =>
      vertexWeight x.1)
    have hprod :
        (∑' f : ∀ j : {j // j ≠ i}, DiskClasses (ℓ j), ∏ j, vertexWeight (f j).1) =
          ∏ j : {j // j ≠ i}, ∑' x : DiskClasses (ℓ j), vertexWeight x.1 := hh
    simp_rw [hprod]
    rw [ENNReal.tsum_mul_right, annularClass_mass (hℓ i) hp]
    simp_rw [diskClass_mass (hℓ _)]
    rw [← (Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (by simp)
      (fun j => ENNReal.ofReal (Z (ℓ j)))),
      ← ENNReal.ofReal_prod_of_nonneg, ← ENNReal.ofReal_mul]
    · exact tsum_nonneg fun _ => by unfold criticalWeight; positivity
    · exact fun j _ => (K1Weights.Z_pos partitionFunction (hℓ j)).le
  · intro i _
    exact mul_nonneg (tsum_nonneg fun _ => by unfold criticalWeight; positivity)
      (Finset.prod_nonneg fun j _ => (K1Weights.Z_pos partitionFunction (hℓ j)).le)

/-- An injective completion coding bounds the total weight of the maps in
one history by its annular completion envelope. -/
theorem sum_le_completionWeight_of_injective {ι α : Type*} [Fintype ι] (p : ℕ) (hp : 1 ≤ p)
    (ℓ : ι → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) (u : ℝ≥0∞)
    (f : α → CompletionRecord p ℓ) (hf : Function.Injective f) (w : α → ℝ≥0∞)
    (hw : ∀ a, w a ≤ u * completionRecordWeight p ℓ (f a)) :
    (∑' a, w a) ≤ u * ENNReal.ofReal (completionWeight p ℓ) := by
  calc
    _ ≤ ∑' a, u * completionRecordWeight p ℓ (f a) := ENNReal.tsum_le_tsum hw
    _ ≤ u * ∑' b, completionRecordWeight p ℓ b := by
      rw [ENNReal.tsum_mul_left]
      exact mul_right_mono (ENNReal.tsum_comp_le_tsum_of_injective hf (completionRecordWeight p ℓ))
    _ = _ := by rw [completionRecord_mass p hp ℓ hℓ]

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
