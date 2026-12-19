/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightAfterStop
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2History
public import PlanarMapsGrowthFragmentations.StageB.LemmaGSpinePeeling

/-!
# The cost of reaching a large perimeter on the UIPT spine
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Finite MartingaleNode Lemma25Node StageB.LemmaG

theorem costPairs_length (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.costPairs T n).length = (A.explore T n).holes.length := by
  simpa only [List.length_map] using congrArg List.length (costPairs_map_fst A T n)

/-- Pairing the ordered holes with their peeled layer costs. -/
noncomputable def holeCostPair (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) : ℕ × ℝ :=
  (A.costPairs T n)[j.val]'(by rw [costPairs_length]; exact j.isLt)

theorem holeCostPair_fst (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) :
    (holeCostPair A T n j).1 = (A.explore T n).holes[j].length := by
  have h := congrArg (fun l : List ℕ => l[j.val]?) (costPairs_map_fst A T n)
  have hj : j.val < (A.costPairs T n).length := by rw [costPairs_length]; exact j.isLt
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem j.isLt,
    Option.map_some, Option.some.injEq, holeCostPair, Fin.getElem_fin] using h

/-- At time `n`, the marked infinite hole has cost at least `r`. Finite history representatives
give a countable union of marked cylinders for this event. -/
def highMarkedCost (A : PeelingAlgorithm) (p n : ℕ) (r : ℝ) : Set Triangulation :=
  ⋃ x : FiniteHistory A n p,
    let T := (Quotient.out x).val
    ⋃ (j : Fin (A.explore T n).holes.length) (_ : r ≤ (holeCostPair A T n j).2),
      markedFillingEvent A T n j (fun _ => univ)

private theorem costTotal_sum (A : PeelingAlgorithm) (rate : ℝ) (V : ℕ → ℝ)
    (n : ℕ) (T : Triangulation)
    (hV : ∀ q : ℕ, 1 ≤ q → 1 ≤ V q) :
    costTotal A rate V n T =
      ∑ j : Fin (A.explore T n).holes.length,
        ENNReal.ofReal (costWeight rate V (holeCostPair A T n j)) := by
  unfold costTotal
  let L := A.costPairs T n
  let hL := costPairs_length A T n
  have h (j : Fin L.length) :
      0 ≤ costWeight rate V L[j] := by
    have hpos := costPairs_pos (A := A) (T := T) (n := n) (List.getElem_mem j.isLt)
    exact mul_nonneg (cycleWeight_pos hpos.1).le
      (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hV _ hpos.1)))
  change ENNReal.ofReal (L.map (costWeight rate V)).sum = _
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  have hh := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun j : Fin L.length => costWeight rate V L[j]) (fun j _ => h j)
  refine hh.trans ?_
  let e := finCongr hL
  exact e.sum_comp (fun j => ENNReal.ofReal (costWeight rate V (holeCostPair A T n j)))

/-- The UIPT marked cost, at a deterministic time while peeling only below the perimeter
cutoff, has the exponential bound coming from the spine supersolution. -/
theorem high_marked_cost_le :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : PeelingAlgorithm) (m : ℕ), 1 ≤ m →
      (∀ T j, ∀ d ∈ (A.next T (A.explore T j)).toList, ∀ c ∈ (A.explore T j).holes,
        d ∈ c → c.length < m) →
      ∀ (p n : ℕ), 1 ≤ p → ∀ r : ℝ,
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        U p (highMarkedCost A p n r) ≤ ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  obtain ⟨a, ha, h⟩ := spine_exponential_supersolution
  refine ⟨a, ha, fun A m hm hpeel p n hp r U hU => ?_⟩
  obtain ⟨V, hV, hs⟩ := h m hm
  let rate := a / √(m : ℝ)
  have hr₀ : 0 ≤ rate := by dsimp [rate]; positivity
  let d := ENNReal.ofReal (cycleWeight p) * ENNReal.ofReal (Real.exp (rate * r))
  have hd : d ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (cycleWeight_pos hp)).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hdt : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let I := FiniteHistory A n p
  let F (x : I) := (Quotient.out x).val
  let S (x : I) := ⋃ (j : Fin (A.explore (F x) n).holes.length)
    (_ : r ≤ (holeCostPair A (F x) n j).2), markedFillingEvent A (F x) n j (fun _ => univ)
  have hlocal (x : I) : d * U p (S x) ≤
      boltzmann p (historyClass x) * costTotal A rate V n (F x) := by
    have hTp : (F x).perimeter = p := (Quotient.out x).property.2
    let J := Fin (A.explore (F x) n).holes.length
    let G (j : J) := markedFillingEvent A (F x) n j (fun _ => univ)
    let w (j : J) := holeCostPair A (F x) n j
    have hsingle (j : J) (hj : r ≤ (w j).2) :
        d * U p (G j) ≤
          boltzmann p (historyClass x) * ENNReal.ofReal (costWeight rate V (w j)) := by
      have hh := marked_filling_density A (F x) n j U hU _ (fun _ => MeasurableSet.univ)
      have hpos (i : J) : 1 ≤ (A.explore (F x) n).holes[i].length :=
        List.length_pos_iff.mpr ((valid_of_reachable
          (explore_reachable A (F x) n)).nonempty _ (List.getElem_mem i.isLt))
      have he (i : J) : (if i = j then U (A.explore (F x) n).holes[i].length univ
          else boltzmann (A.explore (F x) n).holes[i].length univ) = 1 := by
        have := (hU _ (hpos i)).1
        have := boltzmannProbability _ (hpos i)
        split <;> exact measure_univ
      dsimp only at hh
      simp only [he, Finset.prod_const_one, mul_one, hTp] at hh
      change U p (G j) = boltzmann p (historyClass x) *
        ENNReal.ofReal (cycleWeight (A.explore (F x) n).holes[j].length / cycleWeight p) at hh
      rw [hh, mul_left_comm d, ← holeCostPair_fst A (F x) n j]
      apply mul_le_mul_right
      dsimp only [d, w]
      have hw : 0 ≤ cycleWeight (holeCostPair A (F x) n j).1 := by
        rw [holeCostPair_fst]
        exact (cycleWeight_pos (hpos j)).le
      rw [mul_right_comm, ← ENNReal.ofReal_mul (cycleWeight_pos hp).le,
        mul_div_cancel₀ _ (cycleWeight_pos hp).ne', ← ENNReal.ofReal_mul hw]
      apply ENNReal.ofReal_le_ofReal
      unfold costWeight
      apply mul_le_mul_of_nonneg_left _ hw
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hr₀)).trans ?_
      apply le_mul_of_one_le_right (Real.exp_pos _).le
      rw [holeCostPair_fst]
      exact (hV _ (hpos j)).1
    rw [costTotal_sum A rate V n (F x) (fun q hq => (hV q hq).1), Finset.mul_sum]
    refine (mul_le_mul_right (measure_iUnion_le _) d).trans ?_
    rw [tsum_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : r ≤ (w j).2
    · have hJ : r ≤ (holeCostPair A (F x) n j).2 := hj
      simpa only [iUnion_eq_if, ite_eq_left hJ] using hsingle j hj
    · simp [hj, w]
  have hsum : d * U p (highMarkedCost A p n r) ≤
      ∫⁻ T, costTotal A rate V n T ∂boltzmann p := by
    refine (mul_le_mul_right (measure_iUnion_le S) d).trans ?_
    rw [← ENNReal.tsum_mul_left, lintegral_histories reachableRegions A n p _
      (fun T T' h => by rw [costTotal, costTotal, costPairs_eq_of_same reachableRegions h])]
    apply ENNReal.tsum_le_tsum
    intro x
    have he := (proposition3_finite reachableRegions A (F x) n).1
    have hTp : (F x).perimeter = p := (Quotient.out x).property.2
    change boltzmann (F x).perimeter (historyClass x) = _ at he
    rw [hTp] at he
    rw [← he]
    simpa only [mul_comm] using hlocal x
  have hbound := costTotal_integral_le A (fun q hq => (hV q hq).1) hs hpeel p hp n
  have hmul := hsum.trans (hbound.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hV p hp).2 (cycleWeight_pos hp).le)))
  apply (ENNReal.mul_le_mul_iff_right hd hdt).mp
  refine hmul.trans ?_
  dsimp only [d]
  have hnon := mul_nonneg (cycleWeight_pos hp).le (Real.exp_pos (rate * r)).le
  rw [← ENNReal.ofReal_mul (cycleWeight_pos hp).le, ← ENNReal.ofReal_mul hnon]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (rate * r) * Real.exp (-(a / √(m : ℝ)) * r) = 1 := by
    rw [← Real.exp_add, show rate * r + -(a / √(m : ℝ)) * r = 0 by dsimp [rate]; ring,
      Real.exp_zero]
  have heq : cycleWeight p * Real.exp (rate * r) * (2 * Real.exp (-(a / √(m : ℝ)) * r)) =
      cycleWeight p * 2 := by
    calc
      _ = cycleWeight p * 2 * (Real.exp (rate * r) * Real.exp (-(a / √(m : ℝ)) * r)) := by ring
      _ = _ := by rw [he, mul_one]
  exact heq.ge

/-- The probability that a stopped exploration below the perimeter cutoff has reached
the cost barrier in every surviving hole. -/
theorem stopped_all_costs_le :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : PeelingAlgorithm) (m : ℕ), 1 ≤ m →
      (∀ T j, ∀ d ∈ (A.next T (A.explore T j)).toList, ∀ c ∈ (A.explore T j).holes,
        d ∈ c → c.length < m) →
      ∀ (p : ℕ), 1 ≤ p → ∀ r : ℝ,
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        U p {T | ∃ n, A.next T (A.explore T n) = none ∧
          ∀ x ∈ A.costPairs T n, r ≤ x.2} ≤
            ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  obtain ⟨a, ha, h⟩ := high_marked_cost_le
  refine ⟨a, ha, fun A m hm hpeel p hp r U hU => ?_⟩
  let D (N : ℕ) := {T : Triangulation | ∃ n ≤ N, A.next T (A.explore T n) = none ∧
    ∀ x ∈ A.costPairs T n, r ≤ x.2}
  have he : {T : Triangulation | ∃ n, A.next T (A.explore T n) = none ∧
      ∀ x ∈ A.costPairs T n, r ≤ x.2} = ⋃ N, D N := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  have hmono : Monotone D := by
    intro N M hNM T
    exact fun ⟨n, hn, hstop⟩ => ⟨n, hn.trans hNM, hstop⟩
  rw [he, hmono.measure_iUnion]
  apply iSup_le
  intro N
  refine (measure_mono_ae (show D N ≤ᵐ[U p] highMarkedCost A p N r from ?_)).trans
    (h A m hm hpeel p N hp r U hU)
  filter_upwards [ae_exists_marked_history A N p hp U hU] with T hT
  rintro ⟨n, hn, hstop, hcost⟩
  obtain ⟨x, i, hx⟩ := hT
  have hstable (k : ℕ) : A.explore T (n + k) = A.explore T n ∧
      A.costPairs T (n + k) = A.costPairs T n := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hn' : A.next T (A.explore T (n + k)) = none := by rw [ih.1, hstop]
      exact ⟨(explore_succ_of_stop A T (n + k) hn').trans ih.1,
        (costPairs_succ_of_none hn').trans ih.2⟩
  have heq : A.costPairs (Quotient.out x).val N = A.costPairs T n := by
    refine (costPairs_eq_of_same reachableRegions hx.1).trans ?_
    have hN := (hstable (N - n)).2
    rwa [Nat.add_sub_of_le hn] at hN
  have hi : r ≤ (holeCostPair A (Quotient.out x).val N i).2 := by
    apply hcost
    rw [← heq]
    exact List.getElem_mem (by rw [costPairs_length]; exact i.isLt)
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx⟩⟩⟩

private noncomputable def capBelow (A : PeelingAlgorithm) (m : ℕ) : PeelingAlgorithm := by
  classical
  refine ⟨fun T H => if ∀ c ∈ H.holes, c.length < m then A.next T H else none, ?_, ?_⟩
  · intro T H d hd
    split at hd
    · exact A.mem_hole T H d hd
    · contradiction
  · intro T V H J f hH hJ hf
    have hlen := same_perimeters (show H.Same J from ⟨f, hf⟩)
    have he : (∀ c ∈ H.holes, c.length < m) ↔ (∀ c ∈ J.holes, c.length < m) := by
      simpa only [List.forall_mem_map] using
        (show (∀ p ∈ H.holes.map List.length, p < m) ↔
          (∀ p ∈ J.holes.map List.length, p < m) by rw [hlen])
    by_cases h : ∀ c ∈ H.holes, c.length < m
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
      exact A.next_eq T V H J f hH hJ hf
    · rw [ite_eq_right h, ite_eq_right (he.not.mp h)]
      rfl

/-- A layer exploration has exposed a hole of perimeter at least `m` while its
frontiers lie within distance `r` of the original boundary. -/
def largeNearBoundary (A : PeelingAlgorithm) (r m : ℕ) : Set Triangulation :=
  {T | ∃ n, (∃ c ∈ (A.explore T n).holes, m ≤ c.length) ∧
    ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, T.height (T.origin d) ≤ r}

/-- The search reaches a large hole before stopping at the layer. The earlier states
have no large hole and have not yet finished the layer. A tie is a large-hole stop. -/
def firstLargeNearBoundary (A : PeelingAlgorithm) (r m : ℕ) : Set Triangulation :=
  {T | ∃ n, (∃ c ∈ (A.explore T n).holes, m ≤ c.length) ∧
    (∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, T.height (T.origin d) ≤ r) ∧
    ∀ j < n, (∀ c ∈ (A.explore T j).holes, c.length < m) ∧
      ¬ (∀ c ∈ (A.explore T j).holes, ∀ d ∈ c, r ≤ T.height (T.origin d))}

/-- If the initial perimeter is below the cutoff, a hole reaching it at the very
first large-hole stop has perimeter exactly equal to the cutoff. -/
theorem first_large_perimeter_eq (A : PeelingAlgorithm) {T : Triangulation} {n m : ℕ}
    (hstart : T.perimeter < m)
    (hpre : ∀ j < n, ∀ c ∈ (A.explore T j).holes, c.length < m)
    {c : List T.Dart} (hc : c ∈ (A.explore T n).holes) (hm : m ≤ c.length) :
    c.length = m := by
  cases n with
  | zero =>
    have he : c = T.boundary := by simpa [PeelingAlgorithm.explore, WithHoles.start] using hc
    rw [he, length_boundary] at hm
    exact (hstart.not_ge hm).elim
  | succ n =>
    cases hd : A.next T (A.explore T n) with
    | none =>
      rw [explore_succ_of_stop A T n hd] at hc
      exact ((hpre n (Nat.lt_succ_self n) c hc).not_ge hm).elim
    | some d =>
      obtain ⟨parent, hparent, hdm⟩ := A.mem_hole T _ d hd
      obtain ⟨L, R, hholes⟩ := List.append_of_mem hparent
      obtain ⟨_, hR⟩ := reachableRegions T _ (explore_reachable A T n)
      have hs := hpre n (Nat.lt_succ_self n)
      rw [explore_succ_of_next A T n hd, peel_holes_append hR hholes hdm] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact ((hs c (hholes ▸ List.mem_append_left _ hc)).not_ge hm).elim
        · have hchild := List.mem_map_of_mem (f := List.length) hc
          rw [replacement_perimeters _ hdm _ rfl] at hchild
          have hp := hs parent hparent
          have had := event_admissible hdm
          cases he : event d (WithHoles.after d parent) with
          | close => simp [he, replacementPerimeters] at hchild
          | grow =>
            simp only [he, replacementPerimeters, List.mem_singleton] at hchild
            omega
          | split k =>
            have hk : k < parent.length := by simpa [he, Admissible] using had
            simp only [he, replacementPerimeters, List.mem_cons, List.not_mem_nil,
              or_false] at hchild
            rcases hchild with hh | hh <;> omega
      · exact ((hs c (hholes ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc))).not_ge hm).elim

/-- The probability of finding no such large hole has an exponential bound at scale
`√m` for the UIPT of every positive perimeter. -/
theorem first_large_near_boundary_compl_le :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : PeelingAlgorithm), A.IsLayers →
      ∀ (m : ℕ), 1 ≤ m → ∀ (r p : ℕ), 1 ≤ p →
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        U p (firstLargeNearBoundary A r m)ᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  classical
  obtain ⟨a, ha, h⟩ := stopped_all_costs_le
  refine ⟨a, ha, fun A hA m hm r p hp U hU => ?_⟩
  let B := capBelow (Corollary27Proof.stopAtLayer A r) m
  have hcap : ∀ T j, ∀ d ∈ (B.next T (B.explore T j)).toList,
      ∀ c ∈ (B.explore T j).holes, d ∈ c → c.length < m := by
    intro T j d hd
    change d ∈ (if ∀ c ∈ (B.explore T j).holes, c.length < m then
      (Corollary27Proof.stopAtLayer A r).next T (B.explore T j) else none).toList at hd
    split at hd
    · rename_i h
      exact fun c hc _ => h c hc
    · simp at hd
  refine (measure_mono ?_).trans (h B m hm hcap p hp r U hU)
  intro T hbad
  let Q (n : ℕ) := (∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)) ∨
    ∃ c ∈ (A.explore T n).holes, m ≤ c.length
  obtain ⟨n, hn⟩ := exists_holes_above reachableRegions hA T r
  have hex : ∃ n, Q n := ⟨n, Or.inl hn⟩
  let N := Nat.find hex
  have hN : Q N := Nat.find_spec hex
  have hpre (j : ℕ) (hj : j < N) : ¬ Q j := Nat.find_min hex hj
  have hlev (j : ℕ) {c : List T.Dart} (hc : c ∈ (A.explore T j).holes)
      {d : T.Dart} (hd : d ∈ c) :
      originLevel (A.explore T j) d = T.height (T.origin d) :=
    (layersState_explore reachableRegions hA T j).originLevel_eq
      ((valid_of_reachable (explore_reachable A T j)).right_side _ hc _ hd)
  have heq (j : ℕ) (hj : j ≤ N) :
      B.explore T j = A.explore T j ∧ B.costHoles T j = A.costHoles T j := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hstat, hcost⟩ := ih (Nat.le_of_succ_le hj)
      have hnext : B.next T (B.explore T j) = A.next T (A.explore T j) := by
        have hsmall : ∀ c ∈ (A.explore T j).holes, c.length < m :=
          fun c hc => lt_of_not_ge (fun he => hpre j hj (Or.inr ⟨c, hc, he⟩))
        have hlow :
            ¬ ∀ c ∈ (A.explore T j).holes, ∀ d ∈ c, r ≤ originLevel (A.explore T j) d :=
          fun he => hpre j hj (Or.inl fun c hc d hd => hlev j hc hd ▸ he c hc d hd)
        rw [hstat]
        simp only [B, capBelow, ite_eq_left hsmall, Corollary27Proof.stopAtLayer,
          ite_eq_right hlow]
      exact ⟨by rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore, hnext, hstat],
        by rw [PeelingAlgorithm.costHoles, PeelingAlgorithm.costHoles, hnext, hcost]⟩
  have hb : ∀ c ∈ (A.explore T N).holes, ∀ d ∈ c, T.height (T.origin d) ≤ r :=
    (belowLevel_explore reachableRegions hA (T := T) (r := r)
      (fun j hj h => hpre j hj (Or.inl h))).holes
  have hsmall : ∀ c ∈ (A.explore T N).holes, c.length < m :=
    fun c hc => lt_of_not_ge (fun he => hbad ⟨N, ⟨c, hc, he⟩, hb,
      fun j hj => ⟨fun q hq => lt_of_not_ge (fun h => hpre j hj (Or.inr ⟨q, hq, h⟩)),
        fun h => hpre j hj (Or.inl h)⟩⟩)
  have habove : ∀ c ∈ (A.explore T N).holes, ∀ d ∈ c, r ≤ T.height (T.origin d) :=
    hN.resolve_right (fun ⟨c, hc, he⟩ => (hsmall c hc).not_ge he)
  obtain ⟨hstat, hcost⟩ := heq N le_rfl
  refine ⟨N, ?_, ?_⟩
  · rw [hstat]
    have hi : ∀ c ∈ (A.explore T N).holes, ∀ d ∈ c, r ≤ originLevel (A.explore T N) d :=
      fun c hc d hd => (hlev N hc hd).symm ▸ habove c hc d hd
    simp only [B, capBelow, ite_eq_left hsmall, Corollary27Proof.stopAtLayer, ite_eq_left hi]
  · intro x hx
    change x ∈ (B.costHoles T N).map _ at hx
    rw [hcost] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact le_cost_of_above reachableRegions hA hz
      (habove _ (mem_holes_of_mem_costHoles hz))

/-- With a radius proportional to the square root of the perimeter cutoff, the first
large-hole search succeeds with probability at least one half. -/
theorem first_large_near_boundary_positive :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : PeelingAlgorithm), A.IsLayers →
      ∀ (m p : ℕ), 1 ≤ m → 1 ≤ p →
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        ENNReal.ofReal (1 / 2) ≤ U p (firstLargeNearBoundary A ⌈K * √(m : ℝ)⌉₊ m) := by
  obtain ⟨a, ha, h⟩ := first_large_near_boundary_compl_le
  let K := 4 / a
  refine ⟨K, by dsimp [K]; positivity, fun A hA m p hm hp U hU => ?_⟩
  let r : ℕ := ⌈K * √(m : ℝ)⌉₊
  let E := firstLargeNearBoundary A r m
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hroot := Real.sqrt_pos.mpr hm₀
  have hrate : 0 ≤ a / √(m : ℝ) := by positivity
  have hr : 4 ≤ (a / √(m : ℝ)) * r := by
    calc
      _ = (a / √(m : ℝ)) * (K * √(m : ℝ)) := by dsimp [K]; field_simp [ha.ne', hroot.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hrate
  have hbad : U p Eᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (h A hA m hm r p hp U hU).trans ?_
    have he : Real.exp (-(a / √(m : ℝ)) * r) ≤ 1 / 4 := by
      calc
        _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 4])
    have hh := ENNReal.ofReal_le_ofReal (show 2 * Real.exp (-(a / √(m : ℝ)) * r) ≤
      (1 / 2 : ℝ) by linarith)
    exact hh
  have := (hU p hp).1
  have hsum : (1 : ℝ≥0∞) ≤ U p E + ENNReal.ofReal (1 / 2) := by
    simpa only [union_compl_self, measure_univ] using
      (measure_union_le (μ := U p) E Eᶜ).trans (add_le_add_right hbad _)
  have hh : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
      U p E + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]
    exact hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hh

/-- The search bound also holds when one only asks for a large hole near the boundary. -/
theorem large_near_boundary_compl_le :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : PeelingAlgorithm), A.IsLayers →
      ∀ (m : ℕ), 1 ≤ m → ∀ (r p : ℕ), 1 ≤ p →
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        U p (largeNearBoundary A r m)ᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  obtain ⟨a, ha, h⟩ := first_large_near_boundary_compl_le
  refine ⟨a, ha, fun A hA m hm r p hp U hU => ?_⟩
  apply (measure_mono ?_).trans (h A hA m hm r p hp U hU)
  intro T hT hfirst
  obtain ⟨n, hl, hh, _⟩ := hfirst
  exact hT ⟨n, hl, hh⟩

/-- The probability of finding a large hole near the boundary is at least one half. -/
theorem large_near_boundary_positive :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : PeelingAlgorithm), A.IsLayers →
      ∀ (m p : ℕ), 1 ≤ m → 1 ≤ p →
      ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
        ENNReal.ofReal (1 / 2) ≤ U p (largeNearBoundary A ⌈K * √(m : ℝ)⌉₊ m) := by
  obtain ⟨K, hK, h⟩ := first_large_near_boundary_positive
  refine ⟨K, hK, fun A hA m p hm hp U hU => (h A hA m p hm hp U hU).trans (measure_mono ?_)⟩
  rintro T ⟨n, hl, hh, _⟩
  exact ⟨n, hl, hh⟩

end LemmaH2
end PlanarMapsGrowthFragmentations
