/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25SecondMoment
public import PlanarMapsGrowthFragmentations.StageB.Lemma25FirstMoment
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals

/-!
# The ordered-pair observable of the stopped peeling

The change in the ordered-pair weight comes from pairs created at the selected hole.
Its interaction with the other holes is preserved by the cycle-weight equation.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles Proposition3Finite

private noncomputable def totalWeight (l : List ℕ) : ℝ := (l.map cycleWeight).sum

private noncomputable def pairPotential (U : ℕ → ℝ) (l : List ℕ) : ℝ :=
  totalWeight l ^ 2 + (l.map fun z => U z - cycleWeight z ^ 2).sum

private theorem pairPotential_cons (U : ℕ → ℝ) (z : ℕ) (l : List ℕ) :
    pairPotential U (z :: l) =
      pairPotential U l + 2 * totalWeight l * cycleWeight z + U z := by
  simp only [pairPotential, totalWeight, List.map_cons, List.sum_cons]
  ring

private theorem totalWeight_nonneg (l : List ℕ) (hl : ∀ z ∈ l, 1 ≤ z) :
    0 ≤ totalWeight l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  exact (MartingaleNode.cycleWeight_pos (hl z hz)).le

private theorem pairPotential_nonneg (U : ℕ → ℝ) (hu : ∀ z, 1 ≤ z → 0 ≤ U z)
    (l : List ℕ) (hl : ∀ z ∈ l, 1 ≤ z) : 0 ≤ pairPotential U l := by
  induction l with
  | nil => simp [pairPotential, totalWeight]
  | cons z l ih =>
    rw [pairPotential_cons]
    have hz := hl z List.mem_cons_self
    have hlt : ∀ q ∈ l, 1 ≤ q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 := ih hlt
    have h2 := totalWeight_nonneg l hlt
    have h3 := hu z hz
    have h4 := (MartingaleNode.cycleWeight_pos hz).le
    positivity

private theorem pairPotential_middle (U : ℕ → ℝ) (l c r : List ℕ) :
    pairPotential U (l ++ c ++ r) =
      pairPotential U (l ++ r) + 2 * totalWeight (l ++ r) * totalWeight c + pairPotential U c := by
  simp only [pairPotential, totalWeight, List.map_append, List.sum_append]
  ring

private def eventEquiv (z : ℕ) :
    {e // Admissible z e} ≃ ({_u : Unit // z = 2} ⊕ (Unit ⊕ Fin z)) where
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
    rintro (⟨⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (z : ℕ) (G : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible z e}, G e.val) =
      (if z = 2 then G .close else 0) + (G .grow + ∑ k ∈ Finset.range z, G (.split k)) := by
  classical
  rw [← (eventEquiv z).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsum : (∑ _ : {_u : Unit // z = 2}, G .close) = if z = 2 then G .close else 0 := by
    by_cases hz : z = 2 <;> simp [hz]
  simp only [eventEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_unique, hsum]
  rw [Fin.sum_univ_eq_sum_range (fun k => G (.split k)) z]

private theorem pairPotential_mean (U : ℕ → ℝ) {z : ℕ} (hz : 1 ≤ z)
    (hU : bNew z * U (z + 1) +
        ∑ k ∈ Finset.range z, bSplit z k *
          (U (k + 1) + U (z - k) + 2 * cycleWeight (k + 1) * cycleWeight (z - k)) = U z)
    (l r : List ℕ) :
    let G := fun e => pairPotential U (l ++ replacementPerimeters z e ++ r)
    (if z = 2 then bClose * G .close else 0) +
      (bNew z * G .grow + ∑ k ∈ Finset.range z, bSplit z k * G (.split k)) =
        pairPotential U (l ++ z :: r) := by
  let K := pairPotential U (l ++ r)
  let a := 2 * totalWeight (l ++ r)
  have he (c : List ℕ) :
      pairPotential U (l ++ c ++ r) = K + a * totalWeight c + pairPotential U c :=
    pairPotential_middle U l c r
  have hclose : (if z = 2 then bClose * K else 0) =
      (if z = 2 then bClose else 0) * K := by split <;> simp
  have hrec := K1Weights.cycleWeight_mean partitionFunction hz
  have hn := K1Weights.peeling_probabilities partitionFunction hz
  dsimp only
  rw [show l ++ z :: r = l ++ [z] ++ r by simp [List.append_assoc]]
  simp only [replacementPerimeters, he, pairPotential_cons, totalWeight, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, mul_zero, add_zero,
    show pairPotential U [] = 0 by simp [pairPotential, totalWeight], zero_add]
  simp only [zero_mul, zero_add]
  rw [hclose]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hK := congrArg (· * K) hn
  have ha := congrArg (a * ·) hrec
  simp only [add_mul, one_mul, Finset.sum_mul] at hK
  simp only [mul_add, Finset.mul_sum] at ha
  simp only [mul_add, Finset.sum_add_distrib] at hU
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, mul_assoc, mul_comm,
    mul_left_comm, add_assoc] at hK ha hU ⊢
  linear_combination hK + ha + hU

private theorem pairPotential_ofReal_mean (U : ℕ → ℝ)
    (hu : ∀ q, 1 ≤ q → 0 ≤ U q) {z : ℕ} (hz : 1 ≤ z)
    (hU : bNew z * U (z + 1) +
        ∑ k ∈ Finset.range z, bSplit z k *
          (U (k + 1) + U (z - k) + 2 * cycleWeight (k + 1) * cycleWeight (z - k)) = U z)
    (l r : List ℕ) (hl : ∀ q ∈ l, 1 ≤ q) (hr : ∀ q ∈ r, 1 ≤ q) :
    (∑' e : {e // Admissible z e}, ENNReal.ofReal (eventWeight z e.val) *
      ENNReal.ofReal (pairPotential U (l ++ replacementPerimeters z e.val ++ r))) =
      ENNReal.ofReal (pairPotential U (l ++ z :: r)) := by
  let G (e : Event) := pairPotential U (l ++ replacementPerimeters z e ++ r)
  have hG (e : Event) (he : Admissible z e) : 0 ≤ G e := by
    apply pairPotential_nonneg U hu
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact hl q h
    · cases e with
      | close => simp [replacementPerimeters] at h
      | grow => simpa [replacementPerimeters] using
          (show q = z + 1 → 1 ≤ q from fun heq => heq ▸ Nat.succ_pos z) (by
            simpa [replacementPerimeters] using h)
      | split k =>
        have hk : k < z := he
        simp [replacementPerimeters] at h
        rcases h with rfl | rfl <;> omega
    · exact hr q h
  have hc : (if z = 2 then ENNReal.ofReal bClose * ENNReal.ofReal (G .close) else 0) =
      ENNReal.ofReal (if z = 2 then bClose * G .close else 0) := by
    split <;> simp [ENNReal.ofReal_mul (K1Weights.bClose_pos partitionFunction).le]
  have hs : (∑ k ∈ Finset.range z, ENNReal.ofReal (bSplit z k) *
        ENNReal.ofReal (G (.split k))) =
      ENNReal.ofReal (∑ k ∈ Finset.range z, bSplit z k * G (.split k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk =>
      mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hz (Finset.mem_range.mp hk))
        (hG (.split k) (Finset.mem_range.mp hk))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.ofReal_mul (K1Weights.bSplit_nonneg partitionFunction hz
      (Finset.mem_range.mp hk))]
  have hg := K1Weights.bNew_nonneg partitionFunction hz
  change (∑' e : {e // Admissible z e}, ENNReal.ofReal (eventWeight z e.val) *
    ENNReal.ofReal (G e.val)) = _
  rw [tsum_events z (fun e => ENNReal.ofReal (eventWeight z e) * ENNReal.ofReal (G e))]
  change (if z = 2 then ENNReal.ofReal bClose * ENNReal.ofReal (G .close) else 0) +
    (ENNReal.ofReal (bNew z) * ENNReal.ofReal (G .grow) +
      ∑ k ∈ Finset.range z, ENNReal.ofReal (bSplit z k) * ENNReal.ofReal (G (.split k))) = _
  rw [hc, hs, ← ENNReal.ofReal_mul hg,
    ← ENNReal.ofReal_add (mul_nonneg hg (hG .grow trivial)) (Finset.sum_nonneg fun k hk =>
      mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hz (Finset.mem_range.mp hk))
        (hG (.split k) (Finset.mem_range.mp hk)))]
  rw [← ENNReal.ofReal_add (by
    split
    · exact mul_nonneg (K1Weights.bClose_pos partitionFunction).le (hG .close (by assumption))
    · exact le_rfl) (add_nonneg (mul_nonneg hg (hG .grow trivial)) (Finset.sum_nonneg fun k hk =>
      mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hz (Finset.mem_range.mp hk))
        (hG (.split k) (Finset.mem_range.mp hk))))]
  exact congrArg ENNReal.ofReal (pairPotential_mean U hz hU l r)

private noncomputable def pairObservable (m : ℕ) (U : ℕ → ℝ) (n : ℕ) (T : Triangulation) :
    ℝ≥0∞ :=
  ENNReal.ofReal (pairPotential U (((freezeAt m).explore T n).holes.map List.length))

private theorem pairObservable_same {m : ℕ} (U : ℕ → ℝ) {n : ℕ} {T V : Triangulation}
    (h : ((freezeAt m).explore T n).Same ((freezeAt m).explore V n)) :
    pairObservable m U n T = pairObservable m U n V := by
  unfold pairObservable
  rw [same_perimeters h]

private theorem pairObservable_local (m : ℕ) (U : ℕ → ℝ)
    (hu : ∀ z, 1 ≤ z → 0 ≤ U z)
    (hU : ∀ z : ℕ, 1 ≤ z → z ≤ m →
      bNew z * U (z + 1) + ∑ k ∈ Finset.range z, bSplit z k *
        (U (k + 1) + U (z - k) + 2 * cycleWeight (k + 1) * cycleWeight (z - k)) = U z)
    (n : ℕ) (T : Triangulation) :
    let A := freezeAt m
    let S := {V | (A.explore T n).Same (A.explore V n)}
    (∫⁻ V in S, pairObservable m U n V ∂boltzmann T.perimeter) =
      ∫⁻ V in S, pairObservable m U (n + 1) V ∂boltzmann T.perimeter := by
  let A := freezeAt m
  let S := {V | (A.explore T n).Same (A.explore V n)}
  have hS := nullMeasurableSet_history T.perimeter A T n
  have he : pairObservable m U n =ᵐ[(boltzmann T.perimeter).restrict S]
      fun _ => pairObservable m U n T :=
    (ae_restrict_iff'₀ hS).mpr (Eventually.of_forall fun _ h => (pairObservable_same U h).symm)
  change (∫⁻ V in S, _ ∂_) = _
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]
  cases hn : A.next T (A.explore T n) with
  | none =>
    have he' : pairObservable m U (n + 1) =ᵐ[(boltzmann T.perimeter).restrict S]
        fun _ => pairObservable m U n T := by
      apply (ae_restrict_iff'₀ hS).mpr
      apply Eventually.of_forall
      intro V hV
      obtain ⟨f, hf⟩ := hV
      have hnone : A.next V (A.explore V n) = none := by
        rw [A.next_eq T V _ _ _ (explore_reachable A T n) (explore_reachable A V n) hf, hn]
        rfl
      unfold pairObservable
      rw [explore_succ_of_stop A V n hnone, ← same_perimeters ⟨f, hf⟩]
    rw [lintegral_congr_ae he', lintegral_const, Measure.restrict_apply_univ]
  | some d =>
    have hh := explore_reachable A T n
    obtain ⟨c, hc, hd, hsmall⟩ := freezeAt_next_small hn
    obtain ⟨l, r, hLR⟩ := List.append_of_mem hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    let G (l : List ℕ) := ENNReal.ofReal (pairPotential U l)
    have hlen : 1 ≤ c.length := by omega
    have hpos (b : List T.Dart) (hb : b ∈ (A.explore T n).holes) : 1 ≤ b.length :=
      List.length_pos_iff.mpr ((valid_of_reachable hh).nonempty b hb)
    have hleft (q : ℕ) (hq : q ∈ l.map List.length) : 1 ≤ q := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact hpos b (hLR ▸ List.mem_append_left _ hb)
    have hright (q : ℕ) (hq : q ∈ r.map List.length) : 1 ≤ q := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact hpos b (hLR ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    change _ = ∫⁻ V in S, G ((A.explore V (n + 1)).holes.map List.length) ∂boltzmann T.perimeter
    rw [one_step_lintegral reachableRegions A hLR hk hn G]
    have hrow := pairPotential_ofReal_mean U hu hlen (hU c.length hlen hsmall.le)
      (l.map List.length) (r.map List.length) hleft hright
    rw [show (∑' E : {E // Admissible c.length E}, ENNReal.ofReal (eventWeight c.length E.val) *
        G (l.map List.length ++ replacementPerimeters c.length E.val ++ r.map List.length)) =
        ENNReal.ofReal (pairPotential U (l.map List.length ++ c.length :: r.map List.length))
      from hrow]
    unfold pairObservable
    rw [hLR, List.map_append, List.map_cons, mul_comm]

private theorem final_perimeters {m : ℕ} (T : Triangulation) [Finite T.Dart]
    (hp : T.perimeter ≤ m) :
    ∃ n, (∀ k ≥ n, (freezeAt m).explore T k = (freezeAt m).final T) ∧
      (((freezeAt m).final T).holes.map List.length) = List.replicate (frozenHoleCount m T) m := by
  let A := freezeAt m
  obtain ⟨j, hj, _⟩ := exists_freezeAt_stopping_line T hp
  have hex : ∃ n, A.next T (A.explore T n) = none := ⟨j, hj⟩
  let dec : DecidablePred (fun n => A.next T (A.explore T n) = none) :=
    fun _ => Classical.propDecidable _
  let n := @Nat.find _ dec hex
  have hn : A.next T (A.explore T n) = none := @Nat.find_spec _ dec hex
  have hfinal : A.final T = A.explore T n := by
    have ht : A.stopTime T = (n : WithTop ℕ) := by
      unfold PeelingAlgorithm.stopTime firstTime
      rw [dite_eq_left hex]
    rw [PeelingAlgorithm.final, ht]
    rfl
  refine ⟨n, fun k hk => (MartingaleNode.explore_eq_of_next_none A hn hk).trans hfinal.symm, ?_⟩
  change (A.final T).holes.map List.length = List.replicate (A.final T).holes.length m
  rw [hfinal, ← List.map_const]
  exact List.map_congr_left (fun c hc => le_antisymm (freezeAt_holes_le hp n c hc)
    (freezeAt_stopped_ge (explore_reachable _ _ _) hn c hc))

/-- The expected ordered-pair count at the stopping line, weighted by the square of the
target cycle weight, is at most a constant times `m³` times the initial cycle weight. -/
theorem lintegral_frozenHolePairs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ p m : ℕ, 1 ≤ p → p ≤ m →
      (∫⁻ T, ENNReal.ofReal (cycleWeight m ^ 2 *
        ((frozenHoleCount m T : ℝ) ^ 2 - frozenHoleCount m T)) ∂boltzmann p) ≤
          ENNReal.ofReal (C * (m : ℝ) ^ 3 * cycleWeight p) := by
  obtain ⟨C, hC, hpot⟩ := exists_offspringPair_potential
  refine ⟨C, hC, fun p m hp hpm => ?_⟩
  obtain ⟨U, hU, hrec⟩ := hpot m
  let A := freezeAt m
  let μ := boltzmann p
  let := boltzmannProbability p hp
  have hu (z : ℕ) (hz : 1 ≤ z) := (hU z hz).1
  have hconst (n : ℕ) : ∫⁻ T, pairObservable m U n T ∂μ = ENNReal.ofReal (U p) := by
    induction n with
    | zero =>
      have h : pairObservable m U 0 =ᵐ[μ] fun _ => ENNReal.ofReal (U p) := by
        filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ⟨_, hT⟩
        simp [pairObservable, PeelingAlgorithm.explore, start, length_boundary, hT,
          totalWeight, pairPotential]
      rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]
    | succ n ih =>
      have hstep := MartingaleNode.setLIntegral_eq_of_history A n p
        (pairObservable m U n) (pairObservable m U (n + 1)) (fun T _ hT => by
          have h := pairObservable_local m U hu hrec n T
          simpa only [hT] using h) (S := Set.univ) MeasurableSet.univ
      simp only [Measure.restrict_univ] at hstep
      exact hstep.symm.trans ih
  have hmeas (n : ℕ) : AEMeasurable (pairObservable m U n) μ :=
    ((MartingaleNode.stronglyMeasurable_history MartingaleNode.measurableSet_history A n
      (fun _ _ h => pairObservable_same U h)).mono (A.filtration.le n)).measurable.aemeasurable
  let Y (T : Triangulation) := ENNReal.ofReal (cycleWeight m ^ 2 *
    ((frozenHoleCount m T : ℝ) ^ 2 - frozenHoleCount m T))
  have hle : Y ≤ᵐ[μ] fun T => liminf (fun n => pairObservable m U n T) atTop := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ⟨hfin, hpT⟩
    let : Finite T.Dart := hfin
    obtain ⟨n, hn, hL⟩ := final_perimeters T (hpT.symm ▸ hpm)
    have hlim : (fun k => pairObservable m U k T) =ᶠ[atTop]
        fun _ => ENNReal.ofReal (pairPotential U (List.replicate (frozenHoleCount m T) m)) := by
      filter_upwards [eventually_ge_atTop n] with k hk
      unfold pairObservable
      rw [hn k hk, hL]
    rw [liminf_congr hlim, liminf_const]
    apply ENNReal.ofReal_le_ofReal
    have hterm : pairPotential U (List.replicate (frozenHoleCount m T) m) =
        cycleWeight m ^ 2 * ((frozenHoleCount m T : ℝ) ^ 2 - frozenHoleCount m T) +
          (frozenHoleCount m T : ℝ) * U m := by
      simp only [pairPotential, totalWeight, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      ring
    rw [hterm]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hu m (hp.trans hpm)))
  calc
    _ ≤ ∫⁻ T, liminf (fun n => pairObservable m U n T) atTop ∂μ :=
      lintegral_mono_ae hle
    _ ≤ liminf (fun n => ∫⁻ T, pairObservable m U n T ∂μ) atTop := lintegral_liminf_le' hmeas
    _ = ENNReal.ofReal (U p) := by simp only [hconst, liminf_const]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hU p hp).2

end Lemma25Node
end PlanarMapsGrowthFragmentations
