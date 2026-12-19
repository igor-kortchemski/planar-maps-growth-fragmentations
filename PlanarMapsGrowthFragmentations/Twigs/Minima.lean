/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.Coverage

/-!
# The minimal heights along a left-twig

`minOn T c` is the minimal height of a vertex of the cycle `c`, with the value `∞` for `[]`. For a
peeling by layers it is nondecreasing along each left-twig, the minimum of a daughter at birth is
that of the split cycle or one more, and the heights on a cycle differ from its minimum by at most
one. The triangulation may be infinite.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

/-! ## The minimal height on a cycle -/

/-- The minimal height of a vertex of the cycle `c`; `∞` if `c = []`. -/
noncomputable def minOn (T : RootedMap) (c : List T.Dart) : ℕ∞ :=
  ⨅ d ∈ c, (T.height (T.origin d) : ℕ∞)

section MinOn

variable {T : RootedMap} {c : List T.Dart} {d : T.Dart} {r : ℕ}

@[simp] theorem minOn_nil (T : RootedMap) : minOn T [] = ⊤ := by simp [minOn]

theorem minOn_le (hd : d ∈ c) : minOn T c ≤ T.height (T.origin d) := iInf₂_le d hd

theorem le_minOn_iff {a : ℕ∞} : a ≤ minOn T c ↔ ∀ d ∈ c, a ≤ T.height (T.origin d) := le_iInf₂_iff

theorem natCast_le_minOn_iff : (r : ℕ∞) ≤ minOn T c ↔ ∀ d ∈ c, r ≤ T.height (T.origin d) := by
  simp [le_minOn_iff]

theorem minOn_eq_of_lowest (hd : d ∈ c)
    (hm : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e)) :
    minOn T c = T.height (T.origin d) :=
  le_antisymm (minOn_le hd) (natCast_le_minOn_iff.mpr hm)

/-- The minimum is attained. -/
theorem exists_lowest (hc : c ≠ []) :
    ∃ d ∈ c, minOn T c = T.height (T.origin d) ∧
      ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e) := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c hc
  obtain ⟨d, hd, hm⟩ := Set.exists_min_image {d | d ∈ c} (fun d => T.height (T.origin d))
    (List.finite_toSet c) ⟨e, he⟩
  exact ⟨d, hd, minOn_eq_of_lowest hd hm, hm⟩

theorem minOn_eq_top_iff : minOn T c = ⊤ ↔ c = [] := by
  refine ⟨fun h => ?_, fun h => h ▸ minOn_nil T⟩
  by_contra hc
  obtain ⟨d, -, hd, -⟩ := exists_lowest hc
  rw [h] at hd
  exact ENat.top_ne_natCast _ hd

end MinOn

/-! ## The vertices of a new cycle -/

section Step

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face}
  {c q : List T.Dart} {d : T.Dart}

/-- If there is a new cycle, the peeled dart had an unrevealed face on its left. -/
theorem not_side_of_new (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q ∈ peelHole d (after d c)) : d ∉ h.sides := by
  intro hs
  rw [peelHole_eq_nil_of_side hr hv hc hd hs] at hq
  cases hq

/-- A vertex of a new cycle is on the peeled cycle, or is the third vertex of the new triangle. -/
theorem origin_new_cases (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q ∈ peelHole d (after d c)) {e : T.Dart} (he : e ∈ q) :
    (∃ a ∈ c, T.origin a = T.origin e) ∨ T.origin e = T.origin (T.face (T.face d)) := by
  have hs := not_side_of_new hr hv hc hd hq
  have hne : after d c ≠ [T.edge d] := fun hh => hs ((hr.close_iff_side hv hc hd).mp hh)
  rcases (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hq, he⟩) with rfl | rfl | he
  · exact Or.inr (origin_face_eq_target (T.face d)).symm
  · exact Or.inl ⟨d, hd, (target_third (leftFace_ne_external_of_not_side hv hs)).symm⟩
  · exact Or.inl ⟨e, (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ he), rfl⟩

end Step

/-! ## The minima along a left-twig -/

variable {A : PeelingAlgorithm} {T : Triangulation} {x y z : ℕ × List T.Dart} {m n k l : ℕ}
  {u : List ℕ} {j : ℕ} {c : List T.Dart} {d : T.Dart}

/-- A peeling by layers peels at a lowest vertex among all the holes. -/
theorem lowest_of_next (hR : ReachableRegions) (hA : A.IsLayers)
    (hn : A.next T (A.explore T n) = some d) (hc : c ∈ (A.explore T n).holes) {e : T.Dart}
    (he : e ∈ c) : T.height (T.origin d) ≤ T.height (T.origin e) := by
  obtain ⟨q, hq, hdq⟩ := A.mem_hole _ _ _ hn
  exact (IsLayersFrozenBelow.next_spec hA hR hn hq hdq).2 c hc (Nat.cast_nonneg _) e he

/-- **The heights on a hole are its minimum, or one more.** -/
theorem height_hole_le (hR : ReachableRegions) (hA : A.IsLayers)
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c) :
    (T.height (T.origin d) : ℕ∞) = minOn T.toRootedMap c ∨
      (T.height (T.origin d) : ℕ∞) = minOn T.toRootedMap c + 1 := by
  obtain ⟨a, ha, he, hm⟩ := exists_lowest (List.ne_nil_of_mem hd)
  rw [he]
  rcases (layersState_explore hR hA T n).height_hole hc ha hm hd with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; push_cast; rfl)

/-- **The minimum of a child** is that of its mother, or one more. -/
theorem minOn_child (hR : ReachableRegions) (hA : A.IsLayers) (hx : Recorded A x)
    (hy : y ∈ A.children T x) : minOn T.toRootedMap x.2 ≤ minOn T.toRootedMap y.2 ∧
      minOn T.toRootedMap y.2 ≤ minOn T.toRootedMap x.2 + 1 := by
  have hne := (hx.child hy).ne_nil
  rcases mem_children_cases hy with ⟨m, d, hd, ha, hn, -, hq⟩ | ⟨-, rfl⟩
  · have hc := ha.mem_holes hx
    have hv := valid_of_reachable (explore_reachable A T m)
    obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T m)
    have hm := fun e he => lowest_of_next hR hA hn hc (e := e) he
    have hs := not_side_of_new hr hv hc hd hq
    have key {e : T.Dart} (he : e ∈ y.2) : T.height (T.origin d) ≤ T.height (T.origin e) ∧
        T.height (T.origin e) ≤ T.height (T.origin d) + 1 := by
      have on {a : T.Dart} (ha : a ∈ x.2) : T.height (T.origin d) ≤ T.height (T.origin a) ∧
          T.height (T.origin a) ≤ T.height (T.origin d) + 1 := by
        have := (layersState_explore hR hA T m).height_hole hc hd hm ha
        omega
      rcases origin_new_cases hr hv hc hd hq he with ⟨a, ha, ho⟩ | ho
      · exact ho ▸ on ha
      · rw [ho]
        rcases third_vertex_height hr hv hc hd hs hm with ⟨a, ha, ho⟩ | h
        · exact ho ▸ on ha
        · omega
    rw [minOn_eq_of_lowest hd hm]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨natCast_le_minOn_iff.mpr fun e he => (key he).1,
      (minOn_le he).trans (by exact_mod_cast (key he).2)⟩
  · exact ⟨le_rfl, le_self_add⟩

/-- **The minimum is nondecreasing along each left-twig.** -/
theorem minOn_cycle_mono (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation)
    (u : List ℕ) : Monotone fun k => minOn T.toRootedMap (A.cycle T u k) := by
  apply monotone_nat_of_le_succ
  intro k
  cases hz : twig A T u (k + 1) with
  | none => simp [cycle_of_twig_none hz]
  | some z =>
    obtain ⟨y, hy, h⟩ := twig_succ_eq_some hz
    rw [cycle_of_twig hz, cycle_of_twig hy]
    exact (minOn_child hR hA (twig_recorded hy) (List.mem_of_getElem? h)).1

/-- The minimal height of the locally largest cycle is nondecreasing. -/
theorem minHeight_mono (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) :
    Monotone (A.minHeight T) := minOn_cycle_mono hR hA T []

/-- The minimum increases by at most one at each step of a left-twig, until its end. -/
theorem minOn_cycle_succ_le (hR : ReachableRegions) (hA : A.IsLayers)
    (hne : A.cycle T u (k + 1) ≠ []) : minOn T.toRootedMap (A.cycle T u (k + 1)) ≤
      minOn T.toRootedMap (A.cycle T u k) + 1 := by
  cases hz : twig A T u (k + 1) with
  | none => exact (hne (cycle_of_twig_none hz)).elim
  | some z =>
    obtain ⟨y, hy, h⟩ := twig_succ_eq_some hz
    rw [cycle_of_twig hz, cycle_of_twig hy]
    exact (minOn_child hR hA (twig_recorded hy) (List.mem_of_getElem? h)).2

/-- All the heights on a cycle of a left-twig are its minimum, or one more. -/
theorem height_cycle (hR : ReachableRegions) (hA : A.IsLayers) (hd : d ∈ A.cycle T u k) :
    (T.height (T.origin d) : ℕ∞) = minOn T.toRootedMap (A.cycle T u k) ∨
      (T.height (T.origin d) : ℕ∞) = minOn T.toRootedMap (A.cycle T u k) + 1 := by
  cases hy : twig A T u k with
  | none => simp [cycle_of_twig_none hy] at hd
  | some y =>
    rw [cycle_of_twig hy] at hd ⊢
    exact height_hole_le hR hA (twig_recorded hy) hd

/-- The daughter `j :: u` is born at the split of the cycle `k` of the left-twig `u`. -/
def BornAt (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) (j k : ℕ) : Prop :=
  ∃ z y, twig A T u k = some z ∧ (A.children T z)[1]? = some y ∧ A.twigStart T (j :: u) = some y

/-- A daughter which exists is born at a split of its mother. -/
theorem exists_bornAt (h : A.twigStart T (j :: u) ≠ none) : ∃ k, BornAt A T u j k := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨k, z, hz, hzy⟩ := exists_mother hy
  exact ⟨k, z, y, hz, hzy, hy⟩

/-- A daughter is born at one split only. -/
theorem BornAt.unique (h : BornAt A T u j k) (h' : BornAt A T u j l) : k = l := by
  obtain ⟨z, y, hz, hzy, hy⟩ := h
  obtain ⟨w, y', hw, hwy, hy'⟩ := h'
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  obtain ⟨x, hx, hz⟩ := twig_eq_some.mp hz
  rw [twig_of_start hx] at hw
  exact daughterAt_inj (daughterAt_eq_some.mpr ⟨z, hz, hzy⟩) (daughterAt_eq_some.mpr ⟨w, hw, hwy⟩)

/-- The size of the daughter born at step `k`, as recorded by `daughterSize`. -/
theorem BornAt.daughterSize_eq (h : BornAt A T u j k) :
    A.daughterSize T u k = (A.cycle T (j :: u) 0).length := by
  obtain ⟨z, y, hz, hzy, hy⟩ := h
  obtain ⟨x, hx, hz⟩ := twig_eq_some.mp hz
  rw [cycle_of_twig ((twig_zero A T _).trans hy), PeelingAlgorithm.daughterSize, hx,
    Option.bind_some, daughterAt_eq_some.mpr ⟨z, hz, hzy⟩]
  rfl

/-- **The minimum of a daughter at birth** is that of the split cycle, or one more. -/
theorem BornAt.minOn_le (hR : ReachableRegions) (hA : A.IsLayers) (h : BornAt A T u j k) :
    minOn T.toRootedMap (A.cycle T u k) ≤ minOn T.toRootedMap (A.cycle T (j :: u) 0) ∧
      minOn T.toRootedMap (A.cycle T (j :: u) 0) ≤ minOn T.toRootedMap (A.cycle T u k) + 1 := by
  obtain ⟨z, y, hz, hzy, hy⟩ := h
  rw [cycle_of_twig hz, cycle_of_twig ((twig_zero A T _).trans hy)]
  exact minOn_child hR hA (twig_recorded hz) (List.mem_of_getElem? hzy)

end Twigs
end PlanarMapsGrowthFragmentations
