/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFCycleConfig
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingCylinders

/-!
# Comparing prefix-free ideal and finite-cycle cylinders
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- At fixed horizon, the mass of a prescribed ideal prefix is its product mass. -/
theorem idealTraceLaw_prefix_mass (u : List OrientedJump) {n : ℕ} (h : u.length ≤ n) :
    (idealTraceLaw n).toMeasure {t | u <+: t} = idealTraceLaw u.length u := by
  induction u generalizing n with
  | nil =>
    have he : {t : List OrientedJump | [] <+: t} = univ := by ext t; simp
    rw [he, measure_univ]
    simp [idealTraceLaw]
  | cons e u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hn : u.length ≤ n := by simpa using h
      rw [idealTraceLaw_succ, List.length_cons, idealTraceLaw_cons_apply, tsum_eq_single e]
      · have he : List.cons e ⁻¹' {t | e :: u <+: t} = {t | u <+: t} := by
          ext t
          change e :: u <+: e :: t ↔ u <+: t
          constructor
          · rintro ⟨suffix, hs⟩
            exact ⟨suffix, List.cons.inj hs |>.2⟩
          · rintro ⟨suffix, hs⟩
            exact ⟨suffix, congrArg (List.cons e) hs⟩
        rw [he, ih hn]
      · intro f hf
        have hnone : List.cons f ⁻¹' {t | e :: u <+: t} = ∅ := by
          ext t
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false]
          exact iff_false_intro fun ⟨suffix, hs⟩ => hf (List.cons.inj hs).1.symm
        rw [hnone, measure_empty, mul_zero]

/-- On strict continuing-cycle paths the ordered event list reflects prefix
inclusion, even when the words end at different times. -/
theorem cycleEvents_prefix_reflect {p : ℕ} {u v : List OrientedJump}
    (hu : FiniteCycleTrace p u) (hv : FiniteCycleTrace p v)
    (h : cycleEvents p u <+: cycleEvents p v) : u <+: v := by
  induction u generalizing p v with
  | nil => exact List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil =>
      obtain ⟨suffix, hs⟩ := h
      simp [cycleEvents] at hs
    | cons b v =>
      obtain ⟨suffix, hs⟩ := h
      obtain ⟨_, ha, hu'⟩ := hu
      obtain ⟨_, hb, hv'⟩ := hv
      have hh := List.cons.inj hs
      have he := finiteCycle_event_inj ha hb hh.1
      subst b
      obtain ⟨w, hw⟩ := ih hu' hv' ⟨suffix, hh.2⟩
      exact ⟨w, congrArg (List.cons a) hw⟩

/-- The stateful event set corresponding to a union of continuing-cycle
cylinders above a reference history. -/
def cycleCylinderUnion {σ : Type*} (P : Policy σ) (T : Triangulation) (n p : ℕ)
    (words : Set (List OrientedJump)) : Set Triangulation :=
  {U | P.SameHistory T U n ∧ ∃ t ∈ words, P.observes U n (cycleEvents p t)}

/-- Any finite union or countable union of prefix-free executable strict traces
has at least the ideal prefix-union mass times a uniform endpoint factor. -/
theorem boltzmann_cycleCylinderUnion_lower {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {σ : Type*} (P : Policy σ) (T : Triangulation) [Finite T.Dart] {n p N : ℕ}
      (W : Set (List OrientedJump)),
      1 ≤ p →
      (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
      boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0 →
      (∀ t ∈ W, t.length ≤ N ∧ FiniteCycleTrace p t ∧
        1 ≤ endCyclePerimeter p t ∧ (endCyclePerimeter p t : ℝ) ≤ A * p ∧
        P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
          (cycleEvents p t) (finiteCycleTraceWeight p t)) →
      (∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v) →
      boltzmann T.perimeter {U | P.SameHistory T U n} * ENNReal.ofReal c *
        (idealTraceLaw N).toMeasure {trace | ∃ t ∈ W, t <+: trace} ≤
          boltzmann T.perimeter (cycleCylinderUnion P T n p W) := by
  obtain ⟨c, hc, hfactor⟩ := perimeterWeight_ratio_lower hA
  refine ⟨c, hc, fun {σ} P T _ {n p N} W hp hsteps hS hW hfree => ?_⟩
  let S := {U | P.SameHistory T U n}
  let C (t : W) := {U ∈ S | P.observes U n (cycleEvents p t.1)}
  let I (t : W) := {u | t.1 <+: u}
  have heq : cycleCylinderUnion P T n p W = ⋃ t : W, C t := by
    ext U
    simp only [cycleCylinderUnion, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hs, t, ht, ho⟩ => ⟨⟨t, ht⟩, hs, ho⟩,
      fun ⟨t, hs, ho⟩ => ⟨hs, t.1, t.2, ho⟩⟩
  have heqI : {trace | ∃ t ∈ W, t <+: trace} = ⋃ t : W, I t := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩, fun ⟨t, h⟩ => ⟨t.1, t.2, h⟩⟩
  have hdis : Pairwise (fun a b : W => Disjoint (C a) (C b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro U ha hb
    rcases P.observes_prefix_comparable ha.2 hb.2 with he | he
    · exact hab (Subtype.ext (hfree _ a.2 _ b.2 (cycleEvents_prefix_reflect
        (hW _ a.2).2.1 (hW _ b.2).2.1 he)))
    · exact hab (Subtype.ext (hfree _ b.2 _ a.2 (cycleEvents_prefix_reflect
        (hW _ b.2).2.1 (hW _ a.2).2.1 he)).symm)
  rw [heq, measure_iUnion₀ (fun _ _ h => (hdis h).aedisjoint)
    (fun t => P.nullMeasurableSet_observes hsteps (cycleEvents p t.1)), heqI]
  have hle : boltzmann T.perimeter S * ENNReal.ofReal c *
      (idealTraceLaw N).toMeasure (⋃ t : W, I t) ≤
      boltzmann T.perimeter S * ENNReal.ofReal c *
        ∑' t : W, (idealTraceLaw N).toMeasure (I t) := by
    gcongr
    exact measure_iUnion_le I
  refine hle.trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  obtain ⟨ht, hv, hq, hr, hplan⟩ := hW _ t.2
  rw [show (idealTraceLaw N).toMeasure (I t) = idealTraceLaw t.1.length t.1
        from idealTraceLaw_prefix_mass t.1 ht,
    show boltzmann T.perimeter (C t) =
      boltzmann T.perimeter S * finiteCycleTraceWeight p t.1
        from boltzmann_cycle_plan P T hsteps hS hplan,
    finiteCycleTraceWeight_eq hv, mul_assoc]
  have hratio := ENNReal.ofReal_le_ofReal (hfactor hp hq hr)
  calc
    _ ≤ boltzmann T.perimeter S *
        (ENNReal.ofReal (perimeterWeight (endCyclePerimeter p t.1) / perimeterWeight p) *
          idealTraceLaw t.1.length t.1) := by gcongr
    _ = _ := by rw [mul_comm (ENNReal.ofReal _)]

end LemmaF
end PlanarMapsGrowthFragmentations
