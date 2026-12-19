/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Process.Basic
public import PlanarMapsGrowthFragmentations.Limit.JumpsBasic

/-!
# Independence of the future and the past of the driving process

The proof follows the finite-coordinate decomposition of the Lévy path law in the
self-similar Markov chain library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

private noncomputable def levyInitialSum {n : ℕ} (a : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if i.succ ≤ a then x i else 0

private noncomputable def levyIntervalSum {n : ℕ} (a b : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if a ≤ i.castSucc ∧ i.succ ≤ b then x i else 0

private lemma levyInitialSum_apply {n : ℕ} (a : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    levyInitialSum a (fun i => f i.succ - f i.castSucc) = f a - f 0 := by
  classical
  induction a using Fin.cases with
  | zero => simp [levyInitialSum]
  | succ a =>
      have hsum : levyInitialSum a.succ (fun i => f i.succ - f i.castSucc) =
          ∑ i ≤ a, (f i.succ - f i.castSucc) := by
        simp [levyInitialSum, Fin.succ_le_succ_iff, Finset.sum_ite,
          Finset.filter_ge_eq_Iic]
      rw [hsum, Fin.sum_Iic_sub]

private lemma levyIntervalSum_eq {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b)
    (x : Fin n → ℝ) :
    levyIntervalSum a b x = levyInitialSum b x - levyInitialSum a x := by
  classical
  simp only [levyIntervalSum, levyInitialSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Fin.succ_le_or_le_castSucc a i with hia | hai
  · have hib : i.succ ≤ b := hia.trans hab
    have hna : ¬a ≤ i.castSucc :=
      not_le_of_gt (lt_of_lt_of_le Fin.castSucc_lt_succ hia)
    simp [hia, hib, hna]
  · have hna : ¬i.succ ≤ a := by
      intro hia
      exact (not_lt_of_ge hia) (lt_of_le_of_lt hai Fin.castSucc_lt_succ)
    by_cases hib : i.succ ≤ b
    · simp [hai, hib, hna]
    · simp [hai, hib, hna]

private theorem indepFun_finset_eval_shift
    (hξ : IsXi ξ μ) (T : ℝ≥0)
    (I : Finset (Set.Iic T)) (J : Finset ℝ≥0) :
    IndepFun (fun (ω : Ω) (i : I) => ξ ω (i : ℝ≥0))
      (fun (ω : Ω) (j : J) => ξ ω (T + j.1) - ξ ω T) μ := by
  classical
  let U : Finset ℝ≥0 := ({0, T} ∪ I.image (fun i : Set.Iic T => (i : ℝ≥0))) ∪
    J.image (fun j => T + j)
  have h0U : 0 ∈ U := by simp [U]
  have hTU : T ∈ U := by simp [U]
  have hIU (i : Set.Iic T) (hi : i ∈ I) : i.1 ∈ U := by
    simp only [U]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hJU (j : ℝ≥0) (hj : j ∈ J) : T + j ∈ U := by
    simp only [U]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hUcard : 0 < U.card := Finset.card_pos.mpr ⟨0, h0U⟩
  let n := U.card - 1
  have hcard : U.card = n + 1 := by
    dsimp [n]
    omega
  let t : Fin (n + 1) → ℝ≥0 := fun i => U.orderEmbOfFin hcard i
  have ht : StrictMono t := by
    intro i j hij
    exact (U.orderEmbOfFin hcard).strictMono hij
  let index (x : ℝ≥0) (hx : x ∈ U) : Fin (n + 1) :=
    (U.orderIsoOfFin hcard).symm ⟨x, hx⟩
  let a : I → Fin (n + 1) := fun i => index (i : ℝ≥0) (hIU i.1 i.2)
  let b : J → Fin (n + 1) := fun j => index (T + j.1) (hJU j.1 j.2)
  let aT : Fin (n + 1) := index T hTU
  have ht_index (x : ℝ≥0) (hx : x ∈ U) : t (index x hx) = x := by
    change ((U.orderIsoOfFin hcard) ((U.orderIsoOfFin hcard).symm ⟨x, hx⟩) : U).1 = x
    rw [OrderIso.apply_symm_apply]
  have ht_a (i : I) : t (a i) = (i : ℝ≥0) := ht_index _ _
  have ht_b (j : J) : t (b j) = T + j.1 := ht_index _ _
  have ht_aT : t aT = T := ht_index _ _
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have hle : t 0 ≤ t (index 0 h0U) := ht.monotone (Fin.zero_le _)
      rw [ht_index] at hle
      exact hle
    · exact bot_le
  let A : Set (Fin n) := {i | i.succ ≤ aT}
  let B : Set (Fin n) := {i | aT ≤ i.castSucc}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro i hiA hiB
    exact (not_lt_of_ge hiA) (lt_of_le_of_lt hiB Fin.castSucc_lt_succ)
  let inc : Ω → Fin n → ℝ := fun ω i => ξ ω (t i.succ) - ξ ω (t i.castSucc)
  have hinc (i : Fin n) : Measurable (fun ω => inc ω i) :=
    (hξ.measurable _).sub (hξ.measurable _)
  have hind : iIndepFun (fun i ω => inc ω i) μ := hξ.indep n t ht.monotone
  have hbase : IndepFun (fun ω (i : A) => inc ω i) (fun ω (i : B) => inc ω i) μ :=
    hind.indepFun_set A B hAB hinc
  let pa : (A → ℝ) → (I → ℝ) := fun x i =>
    levyInitialSum (a i) (fun k => if hk : k ∈ A then x ⟨k, hk⟩ else 0)
  let fu : (B → ℝ) → (J → ℝ) := fun x j =>
    levyIntervalSum aT (b j) (fun k => if hk : k ∈ B then x ⟨k, hk⟩ else 0)
  have hpa : Measurable pa := by
    apply Measurable.of_eval
    intro i
    simp only [pa, levyInitialSum]
    fun_prop
  have hfu : Measurable fu := by
    apply Measurable.of_eval
    intro j
    simp only [fu, levyIntervalSum]
    fun_prop
  have hpast : (fun ω => pa (fun i : A => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (i : I) => ξ ω (i : ℝ≥0)) := by
    filter_upwards [hξ.zero] with ω hzero
    funext i
    have hai : a i ≤ aT := by
      apply ht.le_iff_le.mp
      rw [ht_a, ht_aT]
      exact i.1.2
    have hsum : levyInitialSum (a i)
        (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) =
        levyInitialSum (a i) (inc ω) := by
      unfold levyInitialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hka : k.succ ≤ a i
      · have hkA : k ∈ A := hka.trans hai
        simp [hkA, hka]
      · simp [hka]
    change levyInitialSum (a i)
      (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum]
    change levyInitialSum (a i) (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) = _
    rw [levyInitialSum_apply (a i) (fun q => ξ ω (t q)), ht0, ht_a, hzero, sub_zero]
  have hfuture : (fun ω => fu (fun i : B => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (j : J) => ξ ω (T + j.1) - ξ ω T) := by
    filter_upwards [] with ω
    funext j
    have hab : aT ≤ b j := by
      apply ht.le_iff_le.mp
      rw [ht_aT, ht_b]
      exact le_self_add
    have hsum : levyIntervalSum aT (b j)
        (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) =
        levyIntervalSum aT (b j) (inc ω) := by
      unfold levyIntervalSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkb : aT ≤ k.castSucc ∧ k.succ ≤ b j
      · have hkB : k ∈ B := hkb.1
        simp [hkB, hkb]
      · simp [hkb]
    change levyIntervalSum aT (b j)
      (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum, levyIntervalSum_eq _ _ hab]
    change levyInitialSum (b j) (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) -
      levyInitialSum aT (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) = _
    rw [levyInitialSum_apply (b j) (fun q => ξ ω (t q)),
      levyInitialSum_apply aT (fun q => ξ ω (t q)), ht_b, ht_aT]
    rw [ht0]
    ring
  exact (hbase.comp hpa hfu).congr hpast hfuture

/-- The centered future is independent of all coordinates up to the deterministic split time. -/
theorem indepFun_process_shift
    (hξ : IsXi ξ μ) (T : ℝ≥0) :
    IndepFun (fun (ω : Ω) (s : Set.Iic T) => ξ ω s)
      (fun (ω : Ω) (u : ℝ≥0) => ξ ω (T + u) - ξ ω T) μ := by
  let := isProbabilityMeasure hξ
  apply IndepFun.process_indepFun_process
    (X := fun (s : Set.Iic T) (ω : Ω) => ξ ω s)
    (Y := fun (u : ℝ≥0) (ω : Ω) => ξ ω (T + u) - ξ ω T)
    (fun s => hξ.measurable (s : ℝ≥0))
    (fun u => (hξ.measurable (T + u)).sub (hξ.measurable T))
  intro I J
  exact indepFun_finset_eval_shift hξ T I J

end PlanarMapsGrowthFragmentations.Xi
