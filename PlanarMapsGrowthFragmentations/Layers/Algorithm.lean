/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Intrinsic

/-!
# A peeling by layers

`layersAlgorithm hR b` chooses the edge to peel with the intrinsic heights, so that its choice
depends on the state only. It is a peeling by layers frozen below level `b`
(`layersAlgorithm_isLayers`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U : RootedMap} {h : WithHoles T} {j : WithHoles U} {b : ℝ}

/-- The darts of the holes of perimeter at least `b`. -/
noncomputable def activeDarts (b : ℝ) (h : WithHoles T) : List T.Dart :=
  (h.holes.filter fun c => b ≤ c.length).flatten

theorem mem_activeDarts {d : T.Dart} :
    d ∈ activeDarts b h ↔ ∃ c ∈ h.holes, b ≤ c.length ∧ d ∈ c := by
  simp [activeDarts, List.mem_flatten, List.mem_filter, and_assoc]

/-- The possible darts, by order of preference: those which start at a lowest vertex and go up, then
those which start at a lowest vertex and stay at the same level, then all. -/
noncomputable def layersCandidates (b : ℝ) (h : WithHoles T) : List T.Dart :=
  ((activeDarts b h).filter fun d => (∀ e ∈ activeDarts b h, originLevel h d ≤ originLevel h e) ∧
      targetLevel h d = originLevel h d + 1) ++
    ((activeDarts b h).filter fun d => (∀ e ∈ activeDarts b h, originLevel h d ≤ originLevel h e) ∧
      targetLevel h d = originLevel h d) ++ activeDarts b h

theorem mem_activeDarts_of_candidate {d : T.Dart} (hd : d ∈ layersCandidates b h) :
    d ∈ activeDarts b h := by
  simp only [layersCandidates, List.mem_append, List.mem_filter] at hd
  tauto

/-- The candidates of isomorphic states correspond to each other. -/
theorem layersCandidates_map (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h) (hj : Valid j) {R R'}
    (hr : IsRegions h R) (hr' : IsRegions j R') :
    layersCandidates b j = (layersCandidates b h).map (across f) := by
  have hL : activeDarts b j = (activeDarts b h).map (across f) := by
    simp [activeDarts, hf.holes, List.filter_map, List.map_flatten, Function.comp_def]
  have hlev {d : T.Dart} (hd : d ∈ activeDarts b h) :
      originLevel j (across f d) = originLevel h d ∧
        targetLevel j (across f d) = targetLevel h d := by
    obtain ⟨c, hc, -, hd⟩ := mem_activeDarts.mp hd
    exact levels_across hp hp' hf hv hj hr hr' (hv.right_side c hc d hd)
  have hmin (d : T.Dart) :
      (∀ e ∈ activeDarts b j, originLevel h d ≤ originLevel j e) ↔
        ∀ e ∈ activeDarts b h, originLevel h d ≤ originLevel h e := by
    rw [hL, List.forall_mem_map]
    refine forall₂_congr fun e he => ?_
    rw [(hlev he).1]
  unfold layersCandidates
  rw [List.map_append, List.map_append]
  conv_lhs => rw [hL]
  rw [List.filter_map, List.filter_map]
  congr 2
  · congr 1
    refine List.filter_congr fun d hd => ?_
    simp only [Function.comp_apply, ← hL, hmin, (hlev hd).1, (hlev hd).2]
  · congr 1
    refine List.filter_congr fun d hd => ?_
    simp only [Function.comp_apply, ← hL, hmin, (hlev hd).1, (hlev hd).2]

/-- The algorithm which peels the first candidate. -/
noncomputable def layersAlgorithm (hR : ReachableRegions) (b : ℝ) : PeelingAlgorithm where
  next _ h := (layersCandidates b h).head?
  mem_hole T h d hd := by
    obtain ⟨c, hc, -, hd⟩ := mem_activeDarts.mp
      (mem_activeDarts_of_candidate (List.mem_of_head? hd))
    exact ⟨c, hc, hd⟩
  next_eq T T' h h' f hh hh' hf := by
    obtain ⟨R, hr⟩ := hR T h hh
    obtain ⟨R', hr'⟩ := hR T' h' hh'
    rw [layersCandidates_map T.perimeter_pos T'.perimeter_pos hf (valid_of_reachable hh)
      (valid_of_reachable hh') hr hr', List.head?_map]

private theorem head_append_cases {α : Type*} {A B C : List α} {d : α}
    (h : (A ++ B ++ C).head? = some d) : d ∈ A ∨ A = [] ∧ d ∈ B ∨ A = [] ∧ B = [] := by
  cases A with
  | cons a A => simp_all
  | nil =>
    cases B with
    | cons a B => simp_all
    | nil => simp

/-- In a state which satisfies the invariant, the choice of the algorithm is that of a peeling by
layers. -/
theorem LayersState.candidates_spec (hl : LayersState h) (hv : Valid h) {R}
    (hr : IsRegions h R) : match (layersCandidates b h).head? with
    | none => h.holes.filter (fun c => b ≤ c.length) = []
    | some d => d ∈ activeDarts b h ∧
        (∀ e ∈ activeDarts b h, T.height (T.origin d) ≤ T.height (T.origin e)) ∧
        (T.height (T.target d) = T.height (T.origin d) + 1 ∨
          T.height (T.target d) = T.height (T.origin d) ∧
            ∀ e ∈ activeDarts b h, T.height (T.origin e) = T.height (T.origin d) →
              T.height (T.target e) ≠ T.height (T.origin d) + 1) := by
  have hlev {d : T.Dart} (hd : d ∈ activeDarts b h) :
      originLevel h d = T.height (T.origin d) ∧ targetLevel h d = T.height (T.target d) := by
    obtain ⟨c, hc, -, hd⟩ := mem_activeDarts.mp hd
    exact ⟨hl.originLevel_eq (hv.right_side c hc d hd), hl.targetLevel_eq (hv.right_side c hc d hd)⟩
  have hmin {d : T.Dart} (hd : d ∈ activeDarts b h) :
      (∀ e ∈ activeDarts b h, originLevel h d ≤ originLevel h e) ↔
        ∀ e ∈ activeDarts b h, T.height (T.origin d) ≤ T.height (T.origin e) := by
    refine forall₂_congr fun e he => ?_
    rw [(hlev hd).1, (hlev he).1]
  cases hd : (layersCandidates b h).head? with
  | none =>
    have he : activeDarts b h = [] := by
      have := List.head?_eq_none_iff.mp hd
      simp only [layersCandidates, List.append_eq_nil_iff] at this
      exact this.2
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    exact hv.nonempty c (List.mem_filter.mp hc).1 (List.flatten_eq_nil_iff.mp he c hc)
  | some d =>
    have hdm := mem_activeDarts_of_candidate (List.mem_of_head? hd)
    refine ⟨hdm, ?_⟩
    rcases head_append_cases hd with hA | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have h' := of_decide_eq_true (List.mem_filter.mp hA).2
      rw [hmin hdm, (hlev hdm).1, (hlev hdm).2] at h'
      exact ⟨h'.1, Or.inl h'.2⟩
    · have h' := of_decide_eq_true (List.mem_filter.mp hB).2
      rw [hmin hdm, (hlev hdm).1, (hlev hdm).2] at h'
      refine ⟨h'.1, Or.inr ⟨h'.2, fun e he ho ht => ?_⟩⟩
      have hn := List.filter_eq_nil_iff.mp hA e he
      apply hn
      rw [decide_eq_true_iff, hmin he, (hlev he).1, (hlev he).2, ht, ho]
      exact ⟨h'.1, rfl⟩
    · exfalso
      obtain ⟨a, ha, hmina⟩ := Set.exists_min_image {d | d ∈ activeDarts b h}
        (fun d => T.height (T.origin d)) (List.finite_toSet _) ⟨d, hdm⟩
      have hA' := List.filter_eq_nil_iff.mp hA a ha
      have hB' := List.filter_eq_nil_iff.mp hB a ha
      rw [decide_eq_true_iff, hmin ha, (hlev ha).1, (hlev ha).2] at hA' hB'
      obtain ⟨c, hc, hbc, hac⟩ := mem_activeDarts.mp ha
      have hnext : T.height (T.origin a) ≤ T.height (T.origin (c.formPerm a)) :=
        hmina (c.formPerm a)
          (mem_activeDarts.mpr ⟨c, hc, hbc, List.formPerm_apply_mem_of_mem hac⟩)
      rw [(hr.simple c hc).origin_formPerm hac] at hnext
      have hup := height_target_le a
      have h₁ : ¬ T.height (T.target a) = T.height (T.origin a) + 1 := fun he => hA' ⟨hmina, he⟩
      have h₂ : ¬ T.height (T.target a) = T.height (T.origin a) := fun he => hB' ⟨hmina, he⟩
      omega

/-- **The algorithm is a peeling by layers** frozen below level `b`. -/
theorem layersAlgorithm_isLayers (hR : ReachableRegions) (b : ℝ) :
    (layersAlgorithm hR b).IsLayersFrozenBelow b := by
  intro T n
  have hh := explore_reachable (layersAlgorithm hR b) T n
  obtain ⟨R, hr⟩ := hR T _ hh
  suffices hl : LayersState ((layersAlgorithm hR b).explore T n) by
    have hs := hl.candidates_spec (b := b) (valid_of_reachable hh) hr
    have hnext : (layersAlgorithm hR b).next T ((layersAlgorithm hR b).explore T n) =
        (layersCandidates b ((layersAlgorithm hR b).explore T n)).head? := rfl
    cases hd : (layersCandidates b ((layersAlgorithm hR b).explore T n)).head? with
    | none =>
      rw [hd] at hs
      simp only [hnext, hd]
      exact hs
    | some d =>
      rw [hd] at hs
      simp only [hnext, hd]
      exact hs
  refine layersState_explore_of hR _ T ?_ n
  intro m hl d hd c hc hdc e he
  have hh := explore_reachable (layersAlgorithm hR b) T m
  obtain ⟨R, hr⟩ := hR T _ hh
  have hs := hl.candidates_spec (b := b) (valid_of_reachable hh) hr
  rw [show (layersCandidates b ((layersAlgorithm hR b).explore T m)).head? = some d from hd] at hs
  obtain ⟨c', hc', hb, hdc'⟩ := mem_activeDarts.mp hs.1
  obtain rfl := hr.hole_unique hc hc' hdc hdc'
  exact hs.2.1 e (mem_activeDarts.mpr ⟨c, hc, hb, he⟩)

end PeelingD2
end PlanarMapsGrowthFragmentations
