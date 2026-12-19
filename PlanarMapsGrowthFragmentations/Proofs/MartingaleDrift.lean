/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals

/-!
# One-step drift of volume and perimeter observables
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 WithHoles Proposition3Finite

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

/-- Observable combining the known inner volume and additive weights of the holes. -/
noncomputable def observable (a : ℝ) (w : ℕ → ℝ) (A : PeelingAlgorithm) (n : ℕ)
    (T : Triangulation) : ℝ :=
  a * (A.explore T n).innerVertices +
    ((A.explore T n).holes.map fun c => w c.length).sum

private theorem sum_nonneg_of_lengths {w : ℕ → ℝ} {T : RootedMap} {H : WithHoles T}
    (hH : Valid H) (hw : ∀ m, 1 ≤ m → 0 < w m) {l : List (List T.Dart)}
    (hl : ∀ c ∈ l, c ∈ H.holes) : 0 ≤ (l.map fun c => w c.length).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact (hw _ (List.length_pos_iff.mpr (hH.nonempty c (hl c hc)))).le

/-- Each such observable is nonnegative when its coefficients are nonnegative. -/
theorem observable_nonneg {a : ℝ} (ha : 0 ≤ a) {w : ℕ → ℝ}
    (hw : ∀ m, 1 ≤ m → 0 < w m) (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    0 ≤ observable a w A n T :=
  add_nonneg (mul_nonneg ha (Nat.cast_nonneg _))
    (sum_nonneg_of_lengths (valid_of_reachable (explore_reachable A T n)) hw fun _ h => h)

/-- The initial observable is the weight of the original perimeter. -/
theorem observable_zero (a : ℝ) (w : ℕ → ℝ) (A : PeelingAlgorithm) (T : Triangulation) :
    observable a w A 0 T = w T.perimeter := by
  simp only [observable, PeelingAlgorithm.explore, innerVertices_start, Nat.cast_zero, mul_zero,
    zero_add]
  simp [start, length_boundary]

private theorem observable_eq_of_same (a : ℝ) (w : ℕ → ℝ) (A : PeelingAlgorithm)
    {T U : Triangulation} {n : ℕ} (h : (A.explore T n).Same (A.explore U n)) :
    observable a w A n T = observable a w A n U := by
  unfold observable
  rw [same_innerVertices reachableRegions (explore_reachable A T n) (explore_reachable A U n) h]
  congr 1
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map w).sum) (same_perimeters h)

private theorem innerVertices_succ_of_lengths (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {d : T.Dart} (hd : A.next T (A.explore T n) = some d) :
    (A.explore T (n + 1)).innerVertices = (A.explore T n).innerVertices +
      if (A.explore T (n + 1)).holes.length = (A.explore T n).holes.length then 1 else 0 := by
  have hh := explore_reachable A T n
  obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
  obtain ⟨R, hR⟩ := reachableRegions T _ hh
  obtain ⟨L, Q, hL⟩ := List.append_of_mem hc
  have hlen := congrArg List.length
    (replacement_perimeters T.toRootedMap hdc _ rfl)
  simp only [List.length_map] at hlen
  rw [explore_succ_of_next A T n hd, innerVertices_peel hh hc hdc,
    peel_holes_append hR hL hdc, hL, List.length_append, List.length_append, hlen]
  cases event d (after d c) <;> simp [replacementPerimeters] <;> omega

private theorem local_drift {a : ℝ} (ha : 0 ≤ a) {w : ℕ → ℝ}
    (hw : ∀ m, 1 ≤ m → 0 < w m)
    (hrec : ∀ m, 1 ≤ m → bNew m * (a + w (m + 1)) +
      ∑ k ∈ Finset.range m, bSplit m k * (w (k + 1) + w (m - k)) = w m)
    (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (observable a w A n U) ∂boltzmann T.perimeter) =
      ∫⁻ U in S, ENNReal.ofReal (observable a w A (n + 1) U) ∂boltzmann T.perimeter := by
  classical
  let S := {U | (A.explore T n).Same (A.explore U n)}
  have hm := nullMeasurableSet_history T.perimeter A T n
  have he : (fun U => ENNReal.ofReal (observable a w A n U)) =ᵐ[(boltzmann T.perimeter).restrict S]
      fun _ => ENNReal.ofReal (observable a w A n T) :=
    (ae_restrict_iff'₀ hm).mpr
      (Filter.Eventually.of_forall fun U hU => congrArg ENNReal.ofReal
        (observable_eq_of_same a w A hU).symm)
  change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]
  cases hn : A.next T (A.explore T n) with
  | none =>
    have hnext : (fun U => ENNReal.ofReal (observable a w A (n + 1) U)) =ᵐ[
        (boltzmann T.perimeter).restrict S] fun _ => ENNReal.ofReal (observable a w A n T) := by
      apply (ae_restrict_iff'₀ hm).mpr
      refine Filter.Eventually.of_forall fun U hU => ?_
      obtain ⟨f, hf⟩ := hU
      have hnone : A.next U (A.explore U n) = none := by
        rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
        rfl
      have hval := observable_eq_of_same a w A ⟨f, hf⟩
      change ENNReal.ofReal (observable a w A (n + 1) U) =
        ENNReal.ofReal (observable a w A n T)
      unfold observable at hval ⊢
      rw [explore_succ_of_stop A U n hnone, hval]
    rw [lintegral_congr_ae hnext, lintegral_const, Measure.restrict_apply_univ]
  | some d =>
    have hT := explore_reachable A T n
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    let m := c.length
    have hmpos : 1 ≤ m := Nat.zero_lt_of_lt hk
    let l := L.map List.length
    let r := R.map List.length
    let j := l.length + 1 + r.length
    let K := a * (A.explore T n).innerVertices + (l.map w).sum + (r.map w).sum
    have hK : 0 ≤ K := by
      have hleft := sum_nonneg_of_lengths (valid_of_reachable hT) hw
        (l := L) (fun b hb => hh ▸ List.mem_append_left _ hb)
      have hright := sum_nonneg_of_lengths (valid_of_reachable hT) hw
        (l := R) (fun b hb => hh ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      exact add_nonneg (add_nonneg (mul_nonneg ha (Nat.cast_nonneg _))
        (by simpa only [l, List.map_map, Function.comp_def] using hleft))
        (by simpa only [r, List.map_map, Function.comp_def] using hright)
    let G (q : List ℕ) := ENNReal.ofReal
      (a * ((A.explore T n).innerVertices + (if q.length = j then 1 else 0) : ℕ) + (q.map w).sum)
    have hG : (fun U => ENNReal.ofReal (observable a w A (n + 1) U)) =ᵐ[
        (boltzmann T.perimeter).restrict S]
        fun U => G ((A.explore U (n + 1)).holes.map List.length) := by
      apply (ae_restrict_iff'₀ hm).mpr
      refine Filter.Eventually.of_forall fun U hU => ?_
      obtain ⟨f, hf⟩ := hU
      have hnext : A.next U (A.explore U n) = some (across f c[k]) := by
        rw [A.next_eq T U _ _ _ hT (explore_reachable A U n) hf, hn]
        rfl
      have hi := same_innerVertices reachableRegions hT (explore_reachable A U n) ⟨f, hf⟩
      have hj : (A.explore U n).holes.length = j := by
        rw [hf.holes, List.length_map, hh]
        simp [j, l, r]
        omega
      simp only [observable, G, List.length_map, List.map_map, Function.comp_def,
        innerVertices_succ_of_lengths A hnext, ← hi, hj]
    rw [lintegral_congr_ae hG, one_step_lintegral reachableRegions A hh hk hn G]
    have htotal :
        (∑' e : {e // Admissible m e}, ENNReal.ofReal (eventWeight m e.val)) = 1 := by
      have h := one_step_conditional reachableRegions A hh hk hn (fun _ => 1)
      dsimp only at h
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
        ENNReal.div_self (boltzmann_history_pos reachableRegions A T n).ne'
          (by
            let := boltzmannProbability _ T.perimeter_pos
            exact measure_ne_top _ _)] at h
      simpa only [mul_one] using h.symm
    let cost (e : Event) : ℝ :=
      (if e = .grow then a else 0) + ((replacementPerimeters m e).map w).sum
    have hcost (e : {e // Admissible m e}) : 0 ≤ cost e.val := by
      obtain ⟨e, he⟩ := e
      cases e with
      | close => simp [cost, replacementPerimeters]
      | grow => simpa [cost, replacementPerimeters] using add_nonneg ha (hw (m + 1) (by omega)).le
      | split k =>
        have hk' : k < m := he
        simpa [cost, replacementPerimeters] using
          add_nonneg (hw (k + 1) (by omega)).le (hw (m - k) (by omega)).le
    have hg (e : {e // Admissible m e}) :
        G (l ++ replacementPerimeters m e.val ++ r) =
          ENNReal.ofReal K + ENNReal.ofReal (cost e.val) := by
      rw [← ENNReal.ofReal_add hK (hcost e)]
      obtain ⟨e, _⟩ := e
      cases e <;>
        simp only [G, K, cost, j, replacementPerimeters, List.length_append, List.length_cons,
          List.length_nil, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one,
          reduceCtorEq, ite_false, ite_true] <;>
        congr 1 <;> (try split_ifs) <;> first
          | omega
          | (norm_num; ring)
    have hlocal :
        (∑' e : {e // Admissible m e},
          ENNReal.ofReal (eventWeight m e.val) * ENNReal.ofReal (cost e.val)) =
          ENNReal.ofReal (w m) := by
      rw [tsum_events m (fun e => ENNReal.ofReal (eventWeight m e) * ENNReal.ofReal (cost e))
        (by simp [cost, replacementPerimeters])]
      simp only [eventWeight, cost, replacementPerimeters, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, zero_add, reduceCtorEq, ite_false, ite_true]
      have hnew : 0 ≤ bNew m := eventWeight_nonneg hmpos (E := .grow) trivial
      rw [← ENNReal.ofReal_mul hnew]
      have hsplit (k : ℕ) (hk' : k ∈ Finset.range m) :
          ENNReal.ofReal (bSplit m k) * ENNReal.ofReal (w (k + 1) + w (m - k)) =
            ENNReal.ofReal (bSplit m k * (w (k + 1) + w (m - k))) :=
        (ENNReal.ofReal_mul (eventWeight_nonneg hmpos (E := .split k)
          (Finset.mem_range.mp hk'))).symm
      have hterms (k : ℕ) (hk' : k ∈ Finset.range m) :
          0 ≤ bSplit m k * (w (k + 1) + w (m - k)) := by
        have hk'' := Finset.mem_range.mp hk'
        exact mul_nonneg (eventWeight_nonneg hmpos (E := .split k) hk'')
          (add_nonneg (hw _ (by omega)).le (hw _ (by omega)).le)
      have hgrow : 0 ≤ bNew m * (a + w (m + 1)) :=
        mul_nonneg hnew (add_nonneg ha (hw _ (by omega)).le)
      rw [Finset.sum_congr rfl hsplit, ← ENNReal.ofReal_sum_of_nonneg hterms,
        ← ENNReal.ofReal_add hgrow (Finset.sum_nonneg hterms), hrec m hmpos]
    have hsum : (∑' e : {e // Admissible m e},
        ENNReal.ofReal (eventWeight m e.val) * G (l ++ replacementPerimeters m e.val ++ r)) =
        ENNReal.ofReal (observable a w A n T) := by
      simp only [hg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, htotal, one_mul, hlocal]
      rw [← ENNReal.ofReal_add hK (hw m hmpos).le]
      simp only [observable, hh, K, l, r, m, List.map_append, List.map_cons, List.map_map,
        Function.comp_def, List.sum_append, List.sum_cons]
      ring_nf
    change _ = boltzmann T.perimeter S * (∑' e : {e // Admissible m e},
      ENNReal.ofReal (eventWeight m e.val) * G (l ++ replacementPerimeters m e.val ++ r))
    rw [hsum, mul_comm]

/-- The peeling observable is a martingale if the selected hole's weight satisfies its
one-step balance equation. -/
theorem observable_martingale
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    {a : ℝ} (ha : 0 ≤ a) {w : ℕ → ℝ} (hw : ∀ m, 1 ≤ m → 0 < w m)
    (hrec : ∀ m, 1 ≤ m → bNew m * (a + w (m + 1)) +
      ∑ k ∈ Finset.range m, bSplit m k * (w (k + 1) + w (m - k)) = w m)
    (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) :
    Martingale (observable a w A) A.filtration (boltzmann p) := by
  let := boltzmannProbability p hp
  have hs : StronglyAdapted A.filtration (observable a w A) :=
    fun n => stronglyMeasurable_history hmeas A n (fun _ _ => observable_eq_of_same a w A)
  apply martingale_of_history A p hp _ hs (observable_nonneg ha hw A)
  · apply (integrable_const (w p)).congr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
    exact (observable_zero a w A T ▸ congrArg w hT.2).symm
  · intro n T _ hT
    simpa only [hT] using local_drift ha hw hrec A n T

end MartingaleNode
end PlanarMapsGrowthFragmentations
