/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapMass
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# The mass of a completed replay
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open WithHoles PeelingD2 Proposition3Finite Twigs LocallyLargestChainNode MartingaleNode

private theorem PeelTree.weight_ne_top (s : PeelTree) : s.weight ≠ ⊤ := by
  induction s <;> simp [PeelTree.weight, ENNReal.mul_eq_top, *]

private theorem forestWeight_ne_top (P : List PeelTree) :
    (P.map PeelTree.weight).prod ≠ ⊤ := by
  induction P with
  | nil => simp
  | cons s P ih => simp [ENNReal.mul_eq_top, s.weight_ne_top, ih]

private noncomputable def pendingWeight (P : Option (List PeelTree)) : ℝ≥0∞ :=
  (P.map fun Q => (Q.map PeelTree.weight).prod).getD 0

private theorem pendingWeight_append (s : PeelTree) (B C : List PeelTree) (qs : List ℕ) :
    pendingWeight ((s.replacement qs).map (fun Q => B ++ Q ++ C)) =
      ((B.map PeelTree.weight).prod * (C.map PeelTree.weight).prod) *
        s.replacementWeight qs := by
  cases h : s.replacement qs <;>
    simp [pendingWeight, PeelTree.replacementWeight, h, List.prod_append, mul_comm, mul_assoc]

private theorem pendingWeight_step (A : PeelingAlgorithm) {T : Triangulation} (n : ℕ)
    {s : PeelTree} (hs : s.Positive) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, pendingWeight (replay A U s (n + 1)) ∂boltzmann T.perimeter) =
      ∫⁻ U in S, pendingWeight (replay A U s n) ∂boltzmann T.perimeter := by
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  have hm := nullMeasurableSet_history T.perimeter A T n
  have within {F G : Triangulation → ℝ≥0∞} (he : ∀ U ∈ S, F U = G U) :
      F =ᵐ[(boltzmann T.perimeter).restrict S] G :=
    (ae_restrict_iff'₀ hm).mpr (Filter.Eventually.of_forall he)
  have he : (fun U => pendingWeight (replay A U s n)) =ᵐ[(boltzmann T.perimeter).restrict S]
      fun _ => pendingWeight (replay A T s n) :=
    within fun _ ⟨_, hi⟩ => by rw [replay_iso A s hi]
  change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
  rw [lintegral_congr_ae he]
  cases hP : replay A T s n with
  | none =>
    apply lintegral_congr_ae
    apply within
    rintro U ⟨f, hf⟩
    simp [replay, ← replay_iso A s hf, hP]
  | some P =>
    obtain ⟨hsize, hpos⟩ := replay_pending_spec A T hs n hP
    cases hn : A.next T (A.explore T n) with
    | none =>
      apply lintegral_congr_ae
      apply within
      rintro U ⟨f, hf⟩
      have hn' := A.next_eq T U _ _ _ (explore_reachable A T n)
        (explore_reachable A U n) hf
      simp [replay, ← replay_iso A s hf, hP, peelObservation, hn', hn]
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      rw [hh] at hsize
      obtain ⟨B, t, C, rfl, hB, htc, hC⟩ := pending_split hsize
      have hlen : B.length = L.length := by simpa using congrArg List.length hB
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      let F := (B.map PeelTree.weight).prod * (C.map PeelTree.weight).prod
      let G (U : Triangulation) := t.replacementWeight
        (replacementBlock L.length R.length ((A.explore U (n + 1)).holes.map List.length))
      have hG : (fun U => pendingWeight (replay A U s (n + 1))) =ᵐ[
          (boltzmann T.perimeter).restrict S] fun U => F * G U := by
        apply within
        rintro U ⟨f, hf⟩
        have hh' : (A.explore U n).holes =
            L.map (List.map (across f)) ++ c.map (across f) :: R.map (List.map (across f)) := by
          rw [hf.holes, hh, List.map_append, List.map_cons]
        have hn' := A.next_eq T U _ _ _ (explore_reachable A T n)
          (explore_reachable A U n) hf
        rw [hn, Option.map_some] at hn'
        have ho := peelObservation_eq hh' (List.mem_map_of_mem (List.getElem_mem hk)) hn'
        rw [List.length_map, List.length_map] at ho
        simp only [replay, ← replay_iso A s hf, hP, Option.bind_some, ho, ← hlen,
          replacePending_append, pendingWeight_append, F, G]
      have hF : F ≠ ⊤ := ENNReal.mul_ne_top (forestWeight_ne_top B) (forestWeight_ne_top C)
      rw [lintegral_congr_ae hG, lintegral_const_mul' F G hF]
      change F * (∫⁻ U in S, G U ∂boltzmann T.perimeter) = _
      rw [PeelTree.replacement_lintegral A hh hk hn t htc
        (PeelTree.positiveChildren_of_positive (hpos t (by simp))),
        lintegral_const, Measure.restrict_apply_univ]
      simp only [pendingWeight, Option.map_some, Option.getD_some, List.map_append,
        List.map_cons, List.prod_append, List.prod_cons, F]
      ac_rfl

private theorem pending_peels_bound {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) {s : PeelTree} (hs : s.Positive) (n : ℕ) {P : List PeelTree}
    (h : replay A T s n = some P) : (P.map PeelTree.peels).sum ≤ s.peels - n := by
  induction n generalizing P with
  | zero =>
    unfold replay at h
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · contradiction
  | succ n ih =>
    cases hP : replay A T s n with
    | none => simp [replay, hP] at h
    | some Q =>
      have hbound := ih hP
      obtain ⟨hsize, hpos⟩ := replay_pending_spec A T hs n hP
      cases hn : A.next T (A.explore T n) with
      | none =>
        have he : Q = P := by simpa [replay, hP, peelObservation, hn] using h
        subst P
        rw [IsLayers.holes_of_next_none hA hn, List.map_nil, List.map_eq_nil_iff] at hsize
        simp [hsize]
      | some d =>
        obtain ⟨L, c, R, hh, hd, hh'⟩ := peelData hn
        rw [hh] at hsize
        obtain ⟨B, t, C, rfl, hB, -, -⟩ := pending_split hsize
        have hlen : B.length = L.length := by simpa using congrArg List.length hB
        have ho := peelObservation_eq hh hd hn
        rw [hh', List.map_append, List.map_append] at ho
        have hb := replacementBlock_append (L.map List.length)
          ((peelHole d (after d c)).map List.length) (R.map List.length)
        simp only [List.length_map] at hb
        rw [hb] at ho
        simp only [replay, hP, Option.bind_some, ho, ← hlen, replacePending_append] at h
        obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp h
        have hp := (replacement_spec (hpos t (by simp)) hD).2.2
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hbound ⊢
        omega

/-- After as many peels as the prescribed tree has vertices, a successful replay has no
pending subtrees. -/
theorem replay_complete_of_success {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) {s : PeelTree} (hs : s.Positive) {P : List PeelTree}
    (h : replay A T s s.peels = some P) : P = [] := by
  have hb := pending_peels_bound hA T hs s.peels h
  cases P with
  | nil => rfl
  | cons t P =>
    have hp := t.peels_pos
    simp only [List.map_cons, List.sum_cons, Nat.sub_self] at hb
    omega

/-- Under the Boltzmann measure, the probability of completing a prescribed positive peel
tree is the product of its marked transition weights. -/
theorem replay_complete_probability (A : PeelingAlgorithm) (hA : A.IsLayers) {s : PeelTree}
    (hs : s.Positive) (p : ℕ) (hp : 1 ≤ p) (hsp : s.size = p) :
    boltzmann p {T | replay A T s s.peels = some []} = s.weight := by
  let := boltzmannProbability p hp
  let F (n : ℕ) (T : Triangulation) := pendingWeight (replay A T s n)
  have hstep (n : ℕ) : (∫⁻ T, F (n + 1) T ∂boltzmann p) = ∫⁻ T, F n T ∂boltzmann p := by
    simpa only [Measure.restrict_univ] using
      setLIntegral_eq_of_history A n p (F (n + 1)) (F n)
        (fun T _ hp' => by
          have h := pendingWeight_step A (T := T) n hs
          simpa only [hp'] using h)
        (S := Set.univ) MeasurableSet.univ
  have hbase : F 0 =ᵐ[boltzmann p] fun _ => s.weight := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    simp [F, replay, hsp, ht.2, pendingWeight]
  have hconst (n : ℕ) : (∫⁻ T, F n T ∂boltzmann p) = s.weight := by
    induction n with
    | zero => rw [lintegral_congr_ae hbase, lintegral_const, measure_univ, mul_one]
    | succ n ih => rw [hstep, ih]
  let S : Set Triangulation := {T | replay A T s s.peels = some []}
  have hF : Measurable (F s.peels) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.mono _ (A.filtration.le s.peels)
    apply stronglyMeasurable_history measurableSet_history A s.peels
    rintro T U ⟨f, hf⟩
    exact congrArg pendingWeight (replay_iso A s hf)
  have he (T : Triangulation) : F s.peels T = S.indicator 1 T := by
    cases ht : replay A T s s.peels with
    | none => simp [F, pendingWeight, S, ht]
    | some P =>
      obtain rfl := replay_complete_of_success hA T hs ht
      simp [F, pendingWeight, S, ht]
  have hS : MeasurableSet S := by
    convert measurableSet_eq_fun hF (measurable_const (a := (1 : ℝ≥0∞))) using 1
    ext T
    by_cases h : T ∈ S <;> simp [he T, h]
  rw [← lintegral_indicator_one hS]
  exact (lintegral_congr (fun T => (he T).symm)).trans (hconst s.peels)


end Lemma17Node
end PlanarMapsGrowthFragmentations
