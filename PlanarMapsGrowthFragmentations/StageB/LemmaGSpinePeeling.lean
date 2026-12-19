/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGSpine
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# The spine cost inequality on finite peeling histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open Lemma25Node PeelingAlgorithm PeelingD2 Proposition3Finite MartingaleNode WithHoles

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
  right_inv := by rintro (⟨⟨⟩, _⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (m : ℕ) (F : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible m e}, F e.val) =
      F .grow + (∑ k ∈ Finset.range m, F (.split k)) + (if m = 2 then F .close else 0) := by
  classical
  rw [← (eventEquiv m).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [eventEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_unique,
    Fin.sum_univ_eq_sum_range (fun k => F (.split k)) m]
  rw [add_comm]
  congr 1
  split_ifs with h
  · let : Unique {_u : Unit // m = 2} := ⟨⟨(), h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.sum_unique _
  · let : IsEmpty {_u : Unit // m = 2} := ⟨fun u => h u.property⟩
    exact Finset.sum_of_isEmpty _

private theorem tsum_eventWeights (z : ℕ) (hz : 1 ≤ z) :
    (∑' e : {e // Admissible z e}, ENNReal.ofReal (eventWeight z e.val)) = 1 := by
  rw [tsum_events z (fun e => ENNReal.ofReal (eventWeight z e))]
  simp only [eventWeight]
  have hg : 0 ≤ bNew z := eventWeight_nonneg (E := .grow) hz trivial
  have hs (k : ℕ) (hk : k ∈ Finset.range z) : 0 ≤ bSplit z k :=
    eventWeight_nonneg (E := .split k) hz (Finset.mem_range.mp hk)
  have hc : 0 ≤ if z = 2 then bClose else 0 := by
    split_ifs with h
    · exact eventWeight_nonneg (E := .close) hz h
    · exact le_rfl
  have hi : (if z = 2 then ENNReal.ofReal bClose else 0) =
      ENNReal.ofReal (if z = 2 then bClose else 0) := by split_ifs <;> simp
  rw [← ENNReal.ofReal_sum_of_nonneg hs, ← ENNReal.ofReal_add hg (Finset.sum_nonneg hs), hi,
    ← ENNReal.ofReal_add (add_nonneg hg (Finset.sum_nonneg hs)) hc,
    K1Weights.peeling_probabilities partitionFunction hz, ENNReal.ofReal_one]

private theorem tsum_childWeights (z : ℕ) (hz : 1 ≤ z) (u : ℕ → ℝ)
    (hu : ∀ j, 1 ≤ j → 0 ≤ u j) :
    (∑' e : {e // Admissible z e}, ENNReal.ofReal (eventWeight z e.val) *
      ENNReal.ofReal (((replacementPerimeters z e.val).map
        (fun j => cycleWeight j * u j)).sum)) =
      ENNReal.ofReal (cycleWeight z * spineStep u z) := by
  rw [tsum_events z (fun e => ENNReal.ofReal (eventWeight z e) *
    ENNReal.ofReal (((replacementPerimeters z e).map (fun j => cycleWeight j * u j)).sum))]
  simp only [replacementPerimeters, eventWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ENNReal.ofReal_zero, mul_zero, ite_self]
  have hn (j : ℕ) (hj : 1 ≤ j) := mul_nonneg (cycleWeight_pos hj).le (hu j hj)
  have hg : 0 ≤ bNew z := eventWeight_nonneg (E := .grow) hz trivial
  have hs (k : ℕ) (hk : k ∈ Finset.range z) : 0 ≤ bSplit z k :=
    eventWeight_nonneg (E := .split k) hz (Finset.mem_range.mp hk)
  rw [← ENNReal.ofReal_mul hg]
  have hsplit (k : ℕ) (hk : k ∈ Finset.range z) :
      ENNReal.ofReal (bSplit z k) * ENNReal.ofReal (cycleWeight (k + 1) * u (k + 1) +
          cycleWeight (z - k) * u (z - k)) =
        ENNReal.ofReal (bSplit z k * (cycleWeight (k + 1) * u (k + 1) +
          cycleWeight (z - k) * u (z - k))) :=
    (ENNReal.ofReal_mul (hs k hk)).symm
  have hsn (k : ℕ) (hk : k ∈ Finset.range z) : 0 ≤ bSplit z k *
      (cycleWeight (k + 1) * u (k + 1) + cycleWeight (z - k) * u (z - k)) := by
    have hk' := Finset.mem_range.mp hk
    exact mul_nonneg (hs k hk) (add_nonneg (hn _ (by omega)) (hn _ (by omega)))
  rw [Finset.sum_congr rfl hsplit, ← ENNReal.ofReal_sum_of_nonneg hsn,
    ← ENNReal.ofReal_add (mul_nonneg hg (hn _ (by omega))) (Finset.sum_nonneg hsn),
    spineStep_eq_marked hz]
  congr 1
  field_simp [(cycleWeight_pos hz).ne']

/-- The exponentially weighted sum over holes with a mark distributed by the cycle weight. -/
noncomputable def costWeight (rate : ℝ) (V : ℕ → ℝ) (x : ℕ × ℝ) : ℝ :=
  cycleWeight x.1 * (Real.exp (rate * x.2) * V x.1)

/-- The sum of the marked costs for a deterministic finite history. -/
noncomputable def costTotal (A : PeelingAlgorithm) (rate : ℝ) (V : ℕ → ℝ)
    (n : ℕ) (T : Triangulation) : ℝ≥0∞ :=
  ENNReal.ofReal (((A.costPairs T n).map (costWeight rate V)).sum)

private theorem weight_nonneg (rate : ℝ) {V : ℕ → ℝ}
    (hV : ∀ z, 1 ≤ z → 1 ≤ V z) {x : ℕ × ℝ} (hx : 1 ≤ x.1) :
    0 ≤ costWeight rate V x := by
  have h := zero_le_one.trans (hV _ hx)
  have hf := (cycleWeight_pos hx).le
  unfold costWeight
  positivity

private theorem replacement_eq_childLengths (z : ℕ) (e : Event) :
    replacementPerimeters z e = childLengths z e := by cases e <;> rfl

private theorem middle_append (L M R : List ℕ) :
    ((L ++ M ++ R).drop L.length).take ((L ++ M ++ R).length - L.length - R.length) = M := by
  have h : (L ++ M ++ R).length - L.length - R.length = M.length := by
    simp only [List.length_append]
    omega
  rw [h, List.append_assoc]
  simp

private theorem replacement_pos {q : ℕ} {E : Event} (hE : Admissible q E) :
    ∀ r ∈ replacementPerimeters q E, 0 < r := by
  cases E with
  | close => simp [replacementPerimeters]
  | grow => simp [replacementPerimeters]
  | split j =>
    have hj : j < q := hE
    simp [replacementPerimeters, Nat.sub_pos_of_lt hj]

private theorem sum_child_cost (z : ℕ) (y rate : ℝ) (V : ℕ → ℝ) (l : List ℕ) :
    (l.map (fun j => costWeight rate V (j, y + stepCost z j))).sum =
      Real.exp (rate * y) * (l.map (fun j => cycleWeight j *
        (Real.exp (rate * stepCost z j) * V j))).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [show costWeight rate V (j, y + stepCost z j) =
      Real.exp (rate * y) * (cycleWeight j * (Real.exp (rate * stepCost z j) * V j)) by
        simp only [costWeight, mul_add, Real.exp_add]; ring]
    ring

/-- At a history whose selected hole lies below the cutoff, the expected next weighted cost
on that history is bounded by the current weighted cost. -/
theorem costTotal_local {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {m : ℕ} {rate : ℝ} {V : ℕ → ℝ} (hV : ∀ z, 1 ≤ z → 1 ≤ V z)
    (hstep : ∀ z : ℕ, 1 ≤ z → z < m →
      spineStep (fun j => Real.exp (rate * stepCost z j) * V j) z ≤ V z)
    (hm : ∀ d ∈ (A.next T (A.explore T n)).toList, ∀ c ∈ (A.explore T n).holes,
      d ∈ c → c.length < m) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    ∫⁻ U in S, costTotal A rate V (n + 1) U ∂boltzmann T.perimeter ≤
      ∫⁻ U in S, costTotal A rate V n U ∂boltzmann T.perimeter := by
  classical
  intro S
  have hS := measurableSet_history A T n
  have hcurrent : (fun U => costTotal A rate V n U) =ᵐ[(boltzmann T.perimeter).restrict S]
      (fun _ => costTotal A rate V n T) := by
    apply (ae_restrict_iff' hS).mpr
    exact Filter.Eventually.of_forall fun U hU => by
      change costTotal A rate V n U = costTotal A rate V n T
      unfold costTotal
      rw [← costPairs_eq_of_same reachableRegions hU]
  rw [lintegral_congr_ae hcurrent, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  cases hd : A.next T (A.explore T n) with
  | none =>
    have he : (fun U => costTotal A rate V (n + 1) U) =ᵐ[(boltzmann T.perimeter).restrict S]
        (fun _ => costTotal A rate V n T) := by
      apply (ae_restrict_iff' hS).mpr
      refine Filter.Eventually.of_forall fun U hU => ?_
      obtain ⟨f, hf⟩ := hU
      have hd' : A.next U (A.explore U n) = none := by
        simpa [hd] using A.next_eq T U _ _ _ (explore_reachable A T n)
          (explore_reachable A U n) hf
      change costTotal A rate V (n + 1) U = costTotal A rate V n T
      unfold costTotal
      rw [costPairs_succ_of_none hd', ← costPairs_eq_of_same reachableRegions ⟨f, hf⟩]
    rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  | some d =>
    obtain ⟨P, Q, c, y, hcost, hdc, _, hi, _⟩ := exists_costHoles_step reachableRegions hd
    let L := P.map Prod.fst
    let R := Q.map Prod.fst
    let P' := P.map fun x => (x.1.length, x.2)
    let Q' := Q.map fun x => (x.1.length, x.2)
    let z := c.length
    have hh : (A.explore T n).holes = L ++ c :: R := by
      rw [← costHoles_map_fst, hcost, List.map_append, List.map_cons]
    have hpairs : A.costPairs T n = P' ++ (z, y) :: Q' := by
      unfold costPairs
      rw [hcost, List.map_append, List.map_cons]
    have hc : c ∈ (A.explore T n).holes := by rw [hh]; simp
    have hz : 1 ≤ z := List.length_pos_of_mem hdc
    have hzm : z < m := hm d (by simp [hd]) c hc hdc
    obtain ⟨k, hk, rfl⟩ : ∃ k, ∃ hk : k < c.length, c[k] = d := List.getElem_of_mem hdc
    let r := (P'.map (costWeight rate V)).sum + (Q'.map (costWeight rate V)).sum
    let Φ (l : List ℕ) := (l.map (fun j => costWeight rate V (j, y + stepCost z j))).sum
    let G (l : List ℕ) := ENNReal.ofReal (r + Φ
      ((l.drop L.length).take (l.length - L.length - R.length)))
    have hGmiddle (M : List ℕ) : G (L.map List.length ++ M ++ R.map List.length) =
        ENNReal.ofReal (r + Φ M) := by
      unfold G
      simpa only [List.length_map] using congrArg (fun l => ENNReal.ofReal (r + Φ l))
        (middle_append (L.map List.length) M (R.map List.length))
    have hG : (fun U => costTotal A rate V (n + 1) U) =ᵐ[(boltzmann T.perimeter).restrict S]
        fun U => G ((A.explore U (n + 1)).holes.map List.length) := by
      apply (ae_restrict_iff' hS).mpr
      refine Filter.Eventually.of_forall fun U hU => ?_
      obtain ⟨f, hf⟩ := hU
      let a := across f
      let c' := c.map a
      let L' := L.map (List.map a)
      let R' := R.map (List.map a)
      have hh' : (A.explore U n).holes = L' ++ c' :: R' := by
        rw [hf.holes, hh, List.map_append, List.map_cons]
      have hd' : A.next U (A.explore U n) = some (a c[k]) := by
        simpa [hd] using A.next_eq T U _ _ _ (explore_reachable A T n)
          (explore_reachable A U n) hf
      have hm' : a c[k] ∈ c' := List.mem_map_of_mem hdc
      obtain ⟨regions, hr⟩ := reachableRegions U _ (explore_reachable A U n)
      let E := event (a c[k]) (after (a c[k]) c')
      have hlen : c'.length = z := List.length_map ..
      have hidx : peeledIndex (A.explore U n) (a c[k]) = P'.length := by
        rw [peeledIndex_eq hr hh' hm']
        simp [L', L, P']
      have hev : peeledEvent (A.explore U n) (a c[k]) = E :=
        peeledEvent_eq hr (by rw [hh']; simp) hm'
      have hl : L'.map List.length = L.map List.length := by simp [L', List.map_map]
      have hright : R'.map List.length = R.map List.length := by simp [R', List.map_map]
      have hholes : (A.explore U (n + 1)).holes.map List.length =
          L.map List.length ++ childLengths z E ++ R.map List.length := by
        rw [explore_succ_of_next A U n hd', peel_holes_append hr hh' hm', List.map_append,
          List.map_append, peelHole_lengths hm', hlen, hl, hright]
      change costTotal A rate V (n + 1) U = G ((A.explore U (n + 1)).holes.map List.length)
      rw [hholes, hGmiddle, costTotal, costs_succ reachableRegions hd', hidx, hev,
        ← costPairs_eq_of_same reachableRegions ⟨f, hf⟩, hpairs, stepPairs_append]
      congr 1
      dsimp only [r, Φ]
      simp only [List.map_append, List.sum_append, childPairs, List.map_map, Function.comp_def]
      ring
    rw [lintegral_congr_ae hG, one_step_lintegral reachableRegions A hh hk hd]
    gcongr
    simp_rw [hGmiddle]
    have hr : 0 ≤ r := by
      apply add_nonneg <;> apply List.sum_nonneg <;> intro w hw <;>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      · exact weight_nonneg rate hV (costPairs_pos (A := A) (T := T) (n := n) (by
          rw [hpairs]; exact List.mem_append_left _ hx)).1
      · exact weight_nonneg rate hV (costPairs_pos (A := A) (T := T) (n := n) (by
          rw [hpairs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))).1
    have hΦ (e : {e // Admissible z e}) : 0 ≤ Φ (replacementPerimeters z e.val) := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact weight_nonneg rate hV (replacement_pos e.property _ hj)
    let u j := Real.exp (rate * stepCost z j) * V j
    have hu (j : ℕ) (hj : 1 ≤ j) : 0 ≤ u j :=
      mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hV j hj))
    have hb (j : {e // Admissible z e}) : ENNReal.ofReal (r + Φ (replacementPerimeters z j.val)) =
        ENNReal.ofReal r + ENNReal.ofReal (Real.exp (rate * y)) *
          ENNReal.ofReal (((replacementPerimeters z j.val).map
            (fun v => cycleWeight v * u v)).sum) := by
      rw [ENNReal.ofReal_add hr (hΦ j)]
      dsimp only [Φ]
      rw [sum_child_cost, ENNReal.ofReal_mul (Real.exp_pos _).le]
    change (∑' j : {e // Admissible z e}, ENNReal.ofReal (eventWeight z j.val) *
      ENNReal.ofReal (r + Φ (replacementPerimeters z j.val))) ≤ _
    let W (j : {e // Admissible z e}) := ENNReal.ofReal (eventWeight z j.val)
    let J (j : {e // Admissible z e}) := ENNReal.ofReal
      (((replacementPerimeters z j.val).map (fun v => cycleWeight v * u v)).sum)
    have he (j : {e // Admissible z e}) :
        W j * ENNReal.ofReal (r + Φ (replacementPerimeters z j.val)) =
          W j * ENNReal.ofReal r + (W j * J j) * ENNReal.ofReal (Real.exp (rate * y)) := by
      rw [hb, mul_add]
      change _ + W j * (ENNReal.ofReal (Real.exp (rate * y)) * J j) = _
      ac_rfl
    change (∑' j, W j * ENNReal.ofReal (r + Φ (replacementPerimeters z j.val))) ≤ _
    rw [show (∑' j, W j * ENNReal.ofReal (r + Φ (replacementPerimeters z j.val))) =
      (∑' j : {e // Admissible z e}, (W j * ENNReal.ofReal r +
        (W j * J j) * ENNReal.ofReal (Real.exp (rate * y)))) from
      tsum_congr he]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right (f := W),
      ENNReal.tsum_mul_right (f := fun j => W j * J j)]
    change (∑' j : {e // Admissible z e}, ENNReal.ofReal (eventWeight z j.val)) * _ +
      (∑' j : {e // Admissible z e}, ENNReal.ofReal (eventWeight z j.val) *
        ENNReal.ofReal (((replacementPerimeters z j.val).map (fun v => cycleWeight v * u v)).sum)) *
        _ ≤ _
    rw [tsum_eventWeights z hz, one_mul, tsum_childWeights z hz u hu, mul_comm
      (ENNReal.ofReal (cycleWeight z * spineStep u z))]
    rw [costTotal, hpairs]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hsum : (P'.map (costWeight rate V)).sum + (costWeight rate V (z, y) +
        (Q'.map (costWeight rate V)).sum) = r + costWeight rate V (z, y) := by dsimp [r]; ring
    rw [hsum, ENNReal.ofReal_add hr (weight_nonneg rate hV hz)]
    gcongr
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (rate * y)), costWeight]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp (rate * y) * cycleWeight z * spineStep u z := by ring
      _ ≤ Real.exp (rate * y) * cycleWeight z * V z :=
        mul_le_mul_of_nonneg_left (hstep z hz hzm) (by have := cycleWeight_pos hz; positivity)
      _ = _ := by ring

/-- The expected weighted cost is bounded at all finite times for an exploration which only
peels holes below the cutoff. -/
theorem costTotal_integral_le (A : PeelingAlgorithm) {m : ℕ} {rate : ℝ} {V : ℕ → ℝ}
    (hV : ∀ z, 1 ≤ z → 1 ≤ V z)
    (hstep : ∀ z : ℕ, 1 ≤ z → z < m →
      spineStep (fun j => Real.exp (rate * stepCost z j) * V j) z ≤ V z)
    (hm : ∀ T j, ∀ d ∈ (A.next T (A.explore T j)).toList, ∀ c ∈ (A.explore T j).holes,
      d ∈ c → c.length < m) (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ T, costTotal A rate V n T ∂boltzmann p ≤ ENNReal.ofReal (cycleWeight p * V p) := by
  induction n with
  | zero =>
    let := boltzmannProbability p hp
    have he : costTotal A rate V 0 =ᵐ[boltzmann p] fun _ => ENNReal.ofReal (cycleWeight p * V p) :=
      (BoltzmannProbability.ae_finite_perimeter p).mono fun T hT => by
        simp [costTotal, costPairs_zero, costWeight, hT.2]
    rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    refine le_trans ?_ ih
    let D := FiniteHistory A n p
    have hcover : (univ : Set Triangulation) =ᵐ[boltzmann p] ⋃ x : D, historyClass x :=
      (ae_mem_historyClasses A n p).mono fun _ ht => propext (iff_of_true trivial ht)
    have hmeas (x : D) : NullMeasurableSet (historyClass x) (boltzmann p) :=
      nullMeasurableSet_history p A (Quotient.out x).val n
    have hdis : Pairwise (fun x y : D => AEDisjoint (boltzmann p)
        (historyClass x) (historyClass y)) :=
      fun _ _ hxy => (historyClass_pairwiseDisjoint A n p hxy).aedisjoint
    rw [← Measure.restrict_univ (μ := boltzmann p), Measure.restrict_congr_set hcover,
      lintegral_iUnion₀ hmeas hdis, lintegral_iUnion₀ hmeas hdis]
    apply ENNReal.tsum_le_tsum
    intro x
    have h := costTotal_local (A := A) (T := (Quotient.out x).val) hV hstep
      (hm (Quotient.out x).val n)
    simpa only [historyClass, (Quotient.out x).property.2] using h

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
