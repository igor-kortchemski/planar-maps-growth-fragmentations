/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Layers.HeightDrift
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Choosing a peel within a marked layer contour

Once the layer algorithm selects a contour, the peel position depends only
on the cyclic word of heights on that contour.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles Lemma13Geometry

/-- Pair the height at each corner with the height at the following corner. -/
def cornerLevels (w : List ℕ) : List (ℕ × ℕ) := w.zip (w.rotate 1)

noncomputable def eligible (w : List (ℕ × ℕ)) (j : ℕ) (a : ℕ × ℕ) : Bool :=
  decide ((∀ b ∈ w, a.1 ≤ b.1) ∧ a.2 = a.1 + j)

/-- Choose the first rising minimum, or the first flat minimum if there is
no rising one. -/
noncomputable def layerPosition (w : List ℕ) : Option ℕ :=
  let v := cornerLevels w
  (v.findIdx? (eligible v 1)).or (v.findIdx? (eligible v 0))

set_option backward.isDefEq.respectTransparency false in
private theorem cornerLevels_heights {T : RootedMap} {c : List T.Dart}
    (hc : SimpleCycle c) :
    cornerLevels (heights c) =
      c.map fun d => (T.height (T.origin d), T.height (T.target d)) := by
  apply List.ext_getElem
  · simp [cornerLevels, heights]
  · intro j hj hk
    have hj' : j < c.length := by simpa using hk
    have hm : c[j] ∈ c := List.getElem_mem hj'
    unfold cornerLevels
    rw [List.getElem_zip, List.getElem_rotate, List.getElem_map]
    simp only [heights, List.length_map, List.getElem_map]
    rw [← List.formPerm_apply_getElem c hc.nodup j hj', hc.origin_formPerm hm]

private theorem findIdx?_of_find?_getElem {α : Type*} {c : List α} (hc : c.Nodup)
    {i : ℕ} (hi : i < c.length) {f : α → Bool} (hf : c.find? f = some c[i]) :
    c.findIdx? f = some i := by
  rw [List.find?_eq_map_findFinIdx?_getElem] at hf
  obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.mp hf
  rw [List.findIdx?_eq_map_findFinIdx?_val, hj, Option.map_some]
  congr 1
  exact (List.Nodup.getElem_inj_iff hc).mp hj'

private theorem find?_of_find?_flatten {α : Type*} {l : List (List α)} {c : List α}
    (hl : l.Pairwise List.Disjoint) (hc : c ∈ l) {d : α} (hd : d ∈ c) {f : α → Bool}
    (hf : l.flatten.find? f = some d) : c.find? f = some d := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
  have hd₁ : d ∉ p.flatten := by
    intro hm
    obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hm
    exact List.disjoint_left.mp ((List.pairwise_append.mp hl).2.2 b hb c (by simp)) hdb hd
  have hd₂ : d ∉ q.flatten := by
    intro hm
    obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hm
    exact List.disjoint_left.mp ((List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).1 b hb)
      hd hdb
  simp only [List.flatten_append, List.flatten_cons, List.find?_append] at hf
  cases hp : p.flatten.find? f with
  | some a =>
    simp only [hp, Option.some_or, Option.some.injEq] at hf
    exact (hd₁ (hf ▸ List.mem_of_find?_eq_some hp)).elim
  | none =>
    simp only [hp, Option.none_or] at hf
    cases hq : c.find? f with
    | some a => simpa only [hq, Option.some_or] using hf
    | none =>
      simp only [hq, Option.none_or] at hf
      exact (hd₂ (List.mem_of_find?_eq_some hf)).elim

private theorem activeDarts_zero {T : RootedMap} (H : WithHoles T) :
    activeDarts 0 H = H.holes.flatten := by
  simp [activeDarts]

/-- At every actual peel, its index in the chosen contour is determined by
the contour's heights. -/
theorem layerPosition_of_next {T : Triangulation} {n : ℕ} {c : List T.Dart}
    (hc : c ∈ ((layersAlgorithm reachableRegions 0).explore T n).holes)
    {i : ℕ} (hi : i < c.length)
    (hn : (layersAlgorithm reachableRegions 0).next T
      ((layersAlgorithm reachableRegions 0).explore T n) = some c[i]) :
    layerPosition (heights c) = some i := by
  let P := layersAlgorithm reachableRegions 0
  let H := P.explore T n
  let d := c[i]
  let a (e : T.Dart) := (T.height (T.origin e), T.height (T.target e))
  let v := c.map a
  let w := H.holes.flatten.map a
  let fg (j : ℕ) (e : T.Dart) := eligible w j (a e)
  let fl (j : ℕ) (e : T.Dart) := eligible v j (a e)
  have hh := explore_reachable P T n
  obtain ⟨S, hS⟩ := reachableRegions T H hh
  have hv := valid_of_reachable hh
  have hP := layersAlgorithm_isLayers reachableRegions 0
  have hl := layersState_explore reachableRegions hP T n
  have hlev (e : T.Dart) (he : e ∈ H.holes.flatten) :
      originLevel H e = (a e).1 ∧ targetLevel H e = (a e).2 := by
    obtain ⟨b, hb, hbe⟩ := List.mem_flatten.mp he
    exact ⟨hl.originLevel_eq (hv.right_side b hb e hbe),
      hl.targetLevel_eq (hv.right_side b hb e hbe)⟩
  have hrewrite (j : ℕ) :
      (activeDarts 0 H).filter (fun e => decide
        ((∀ y ∈ activeDarts 0 H, originLevel H e ≤ originLevel H y) ∧
          targetLevel H e = originLevel H e + j)) = H.holes.flatten.filter (fg j) := by
    rw [activeDarts_zero]
    apply List.filter_congr
    intro e he
    simp only [fg, eligible, w, List.forall_mem_map, (hlev e he).1, (hlev e he).2]
    have h : (∀ y ∈ H.holes.flatten, (a e).1 ≤ originLevel H y) ↔
        ∀ y ∈ H.holes.flatten, (a e).1 ≤ (a y).1 :=
      forall₂_congr fun y hy => by rw [(hlev y hy).1]
    exact decide_eq_decide.mpr (and_congr_left' h)
  have hsel :
      ((H.holes.flatten.find? (fg 1)).or
        ((H.holes.flatten.find? (fg 0)).or H.holes.flatten.head?)) = some d := by
    change (layersCandidates 0 H).head? = some d at hn
    change (((activeDarts 0 H).filter _ ++ (activeDarts 0 H).filter _) ++
      activeDarts 0 H).head? = _ at hn
    rw [hrewrite 1, show _ = _ from (by
      simpa only [Nat.add_zero] using hrewrite 0 :
        (activeDarts 0 H).filter (fun e => decide
          ((∀ y ∈ activeDarts 0 H, originLevel H e ≤ originLevel H y) ∧
            targetLevel H e = originLevel H e)) = H.holes.flatten.filter (fg 0)),
      activeDarts_zero, List.append_assoc] at hn
    simpa only [List.head?_append, List.head?_filter] using hn
  have hd : d ∈ c := List.getElem_mem hi
  have hdm : d ∈ H.holes.flatten := List.mem_flatten.mpr ⟨c, hc, hd⟩
  have hmin : ∀ e ∈ H.holes.flatten, (a d).1 ≤ (a e).1 := by
    have hs := hP T n
    rw [show P.next T H = some d from hn] at hs
    simpa [a] using hs.2.1
  have hlocal (j : ℕ) : ∀ e ∈ c, fl j e = fg j e := by
    intro e he
    have hem : e ∈ H.holes.flatten := List.mem_flatten.mpr ⟨c, hc, he⟩
    simp only [fl, fg, eligible, v, w, List.forall_mem_map, decide_eq_decide]
    constructor
    · rintro ⟨hg, h⟩
      exact ⟨fun y hy => (hg d hd).trans (hmin y hy), h⟩
    · rintro ⟨hg, h⟩
      exact ⟨fun y hy => hg y (List.mem_flatten.mpr ⟨c, hc, hy⟩), h⟩
  have hidx (j : ℕ) (hf : H.holes.flatten.find? (fg j) = some d) :
      v.findIdx? (eligible v j) = some i := by
    rw [List.findIdx?_map]
    apply findIdx?_of_find?_getElem (hS.simple c hc).nodup hi
    rw [show eligible v j ∘ a = fl j from rfl, List.find?_congr (hlocal j)]
    exact find?_of_find?_flatten hS.darts_disjoint hc hd hf
  unfold layerPosition
  rw [cornerLevels_heights (hS.simple c hc)]
  change ((v.findIdx? (eligible v 1)).or (v.findIdx? (eligible v 0))) = some i
  cases h₁ : H.holes.flatten.find? (fg 1) with
  | some e =>
    simp only [h₁, Option.some_or, Option.some.injEq] at hsel
    subst e
    rw [hidx 1 h₁, Option.some_or]
  | none =>
    have hv₁ : v.findIdx? (eligible v 1) = none := by
      rw [List.findIdx?_eq_none_iff, List.forall_mem_map]
      intro e he
      rw [show eligible v 1 (a e) = fg 1 e from hlocal 1 e he]
      exact Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h₁) e
        (List.mem_flatten.mpr ⟨c, hc, he⟩))
    rw [hv₁, Option.none_or]
    simp only [h₁, Option.none_or] at hsel
    cases h₀ : H.holes.flatten.find? (fg 0) with
    | some e =>
      simp only [h₀, Option.some_or, Option.some.injEq] at hsel
      subst e
      exact hidx 0 h₀
    | none =>
      have hs := hP T n
      rw [show P.next T H = some d from hn] at hs
      have hh' (j : ℕ) (he : (a d).2 = (a d).1 + j) : fg j d := by
        change decide ((∀ b ∈ w, (a d).1 ≤ b.1) ∧ (a d).2 = (a d).1 + j) = true
        exact decide_eq_true ⟨List.forall_mem_map.mpr hmin, he⟩
      rcases hs.2.2 with he | ⟨he, _⟩
      · exact ((List.find?_eq_none.mp h₁) d hdm (hh' 1 he)).elim
      · exact ((List.find?_eq_none.mp h₀) d hdm (hh' 0 (by simpa using he))).elim

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
