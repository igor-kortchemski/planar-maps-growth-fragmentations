/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.Minima

/-!
# Distances between the cycles of a left-twig

The cycles of a left-twig are nested, and a path from the inside of a cycle to a vertex which is not
strictly inside it meets the cycle (`exists_walk_from_cycle`). Hence the distance from the first
cycle of a left-twig is nondecreasing, and it is comparable with the increase of the minimal height
(`minOn_cycle_compare`, `minOn_daughter_compare`, `minOn_start_compare`).
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

/-! ## Separation -/

/-- The vertex `x` is on the cycle `c` or strictly inside it. -/
def Within {T : RootedMap} (c : List T.Dart) (x : T.Vertex) : Prop :=
  (∃ e ∈ c, T.origin e = x) ∨ IsInterior c x

section Separation

variable {T : RootedMap} {c q : List T.Dart} {x y : T.Vertex}

/-- A neighbour of a vertex strictly inside a cycle is on the cycle or strictly inside it. -/
theorem within_target_of_isInterior (hc : Encloses T c) {d : T.Dart}
    (hx : IsInterior c (T.origin d)) : Within c (T.target d) := by
  have hi := hc.leftFace_of_isInterior hx rfl
  rw [← leftFace_face] at hi
  rw [← origin_face_eq_target]
  exact mem_cycle_or_isInterior hi

/-- **Separation.** A path from a vertex on or inside a cycle to a vertex which is not strictly
inside it meets the cycle. -/
theorem exists_walk_from_cycle (hc : Encloses T c) (hx : Within c x) (hy : ¬ IsInterior c y)
    (w : T.graph.Walk x y) :
    ∃ e ∈ c, ∃ w' : T.graph.Walk (T.origin e) y, w'.length ≤ w.length := by
  induction w with
  | nil =>
    obtain ⟨e, he, rfl⟩ := hx.resolve_right hy
    exact ⟨e, he, .nil, le_rfl⟩
  | cons hadj w ih =>
    rcases hx with ⟨e, he, rfl⟩ | hx
    · exact ⟨e, he, .cons hadj w, le_rfl⟩
    · obtain ⟨d, rfl, rfl⟩ := UIPT.BallIso.adj_darts hadj
      obtain ⟨e, he, w', hw⟩ := ih (within_target_of_isInterior hc hx) hy
      exact ⟨e, he, w', hw.trans (by simp)⟩

/-- The height of a vertex on or inside a cycle is reached through the cycle. -/
theorem exists_height_through (hc : Encloses T c) (hx : Within c x) :
    ∃ e ∈ c, T.height (T.origin e) + T.graph.dist x (T.origin e) ≤ T.height x := by
  induction hk : T.height x generalizing x with
  | zero =>
    rcases hx with ⟨e, he, rfl⟩ | hx
    · exact ⟨e, he, by simp [hk]⟩
    · have := hc.height_interior (s := 0) (fun _ _ => Nat.zero_le _) hx
      omega
  | succ k ih =>
    rcases hx with ⟨e, he, rfl⟩ | hx
    · exact ⟨e, he, by simp [hk]⟩
    · obtain ⟨d, rfl, hd⟩ := exists_lower_dart hk
      obtain ⟨e, he, h⟩ := ih (within_target_of_isInterior hc hx) hd
      have h₁ := UIPT.graph_dist_edge T d
      have h₂ := (graph_reachable (T.origin d) (T.target d)).dist_triangle_left (T.origin e)
      change T.graph.dist (T.origin d) (T.target d) ≤ 1 at h₁
      exact ⟨e, he, by omega⟩

theorem cycleDist_le {d e : T.Dart} (hd : d ∈ q) (he : e ∈ c) :
    T.cycleDist q c ≤ T.graph.dist (T.origin d) (T.origin e) := by
  rw [(graph_reachable _ _).coe_dist_eq_edist]
  exact iInf₂_le_of_le d hd (iInf₂_le e he)

theorem le_cycleDist_iff {a : ℕ∞} : a ≤ T.cycleDist q c ↔
    ∀ d ∈ q, ∀ e ∈ c, a ≤ T.graph.dist (T.origin d) (T.origin e) := by
  simp only [RootedMap.cycleDist, le_iInf_iff, (graph_reachable _ _).coe_dist_eq_edist]

@[simp] theorem cycleDist_nil (c : List T.Dart) : T.cycleDist [] c = ⊤ := by
  simp [RootedMap.cycleDist]

/-- The distance between two cycles is attained. -/
theorem exists_cycleDist_eq (hq : q ≠ []) (hc : c ≠ []) :
    ∃ d ∈ q, ∃ e ∈ c, T.cycleDist q c = T.graph.dist (T.origin d) (T.origin e) := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil q hq
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil c hc
  obtain ⟨⟨d, e⟩, ⟨hd, he⟩, hm⟩ := Set.exists_min_image ({d | d ∈ q} ×ˢ {e | e ∈ c})
    (fun p => T.graph.dist (T.origin p.1) (T.origin p.2))
    ((List.finite_toSet q).prod (List.finite_toSet c)) ⟨(a, b), ha, hb⟩
  exact ⟨d, hd, e, he, le_antisymm (cycleDist_le hd he)
    (le_cycleDist_iff.mpr fun d' hd' e' he' => by exact_mod_cast hm (d', e') ⟨hd', he'⟩)⟩

/-- If `q` is on or inside `c`, the minimal height of `q` is at least that of `c` plus the distance
between the two cycles. -/
theorem minOn_add_cycleDist_le (hc : Encloses T c) (hq : ∀ e ∈ q, Within c (T.origin e)) :
    minOn T c + T.cycleDist q c ≤ minOn T q := by
  refine le_minOn_iff.mpr fun d hd => ?_
  obtain ⟨e, he, h⟩ := exists_height_through hc (hq d hd)
  exact (add_le_add (minOn_le he) (cycleDist_le hd he)).trans (by exact_mod_cast h)

/-- If the heights on `c` are at most `a`, the minimal height of `q` is at most `a` plus the
distance between the two cycles. -/
theorem minOn_le_add_cycleDist (hc : c ≠ []) {a : ℕ∞}
    (ha : ∀ e ∈ c, (T.height (T.origin e) : ℕ∞) ≤ a) : minOn T q ≤ a + T.cycleDist q c := by
  by_cases hq : q = []
  · simp [hq]
  · obtain ⟨d, hd, e, he, h⟩ := exists_cycleDist_eq hq hc
    rw [h]
    exact (minOn_le hd).trans ((by exact_mod_cast height_le_add_dist (T.origin d) (T.origin e) :
      (T.height (T.origin d) : ℕ∞) ≤ _).trans (add_le_add_left (ha e he) _))

end Separation

/-! ## The cycles of a left-twig are nested -/

section Step

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R R' : List T.Dart → Set T.Face}
  {c q : List T.Dart} {d : T.Dart}

/-- The inside of a new cycle is contained in the inside of the peeled cycle. -/
theorem inside_new_subset (hr : IsRegions h R) (hv : Valid h) (hr' : IsRegions (h.peel d) R')
    (hv' : Valid (h.peel d)) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q ∈ peelHole d (after d c)) : T.inside q ⊆ T.inside c := by
  have hs := not_side_of_new hr hv hc hd hq
  have hne : after d c ≠ [T.edge d] := fun hh => hs ((hr.close_iff_side hv hc hd).mp hh)
  have hE := hr.encloses hv.external hc
  have hid : T.leftFace d ∈ T.inside c :=
    leftFace_mem_inside hd fun he => hs ((hr.side_iff_opposite_mem hv hc hd).mpr he)
  have hout {F : T.Face} (hF : F ∈ T.inside q) : F ∉ h.faces := by
    intro hm
    rw [hr'.inside_eq hv'.external (mem_holes_peel_of_mem hc hd hq)] at hF
    exact (hr'.cover F).mpr ⟨q, mem_holes_peel_of_mem hc hd hq, hF⟩ (Set.mem_insert_of_mem _ hm)
  -- One leaves the inside of `c` only to a revealed face.
  have key {e : T.Dart} (he : T.leftFace e ∈ T.inside c)
      (hn : T.leftFace (T.edge e) ∉ h.faces) : T.leftFace (T.edge e) ∈ T.inside c := by
    by_contra hi
    exact hn (hv.right_side c hc e ((hE.bound e).mp ⟨he, hi⟩).1)
  rintro F ⟨e, he, he', hF⟩
  have hstart : T.leftFace e ∈ T.inside q := leftFace_mem_inside he he'
  induction hF with
  | refl =>
    have hne' := hout hstart
    rcases (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hq, he⟩) with rfl | rfl | hm
    · exact key (by rwa [leftFace_face]) hne'
    · exact key (by rwa [leftFace_face, leftFace_face]) hne'
    · have hec := (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ hm)
      exact leftFace_mem_inside hec fun hm' => hne' ((hr.side_iff_opposite_mem hv hc hec).mpr hm')
  | tail hF' hstep ih =>
    have hG := hout ⟨e, he, he', hF'.tail hstep⟩
    obtain ⟨a, rfl, rfl, -, -⟩ := hstep
    exact key ih hG

/-- A vertex on or inside a new cycle is on or inside the peeled cycle. -/
theorem within_new (hr : IsRegions h R) (hv : Valid h) (hr' : IsRegions (h.peel d) R')
    (hv' : Valid (h.peel d)) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q ∈ peelHole d (after d c)) {x : T.Vertex} (hx : Within q x) : Within c x := by
  rcases hx with ⟨e, he, rfl⟩ | ⟨⟨z, rfl, hz⟩, -⟩
  · rcases origin_new_cases hr hv hc hd hq he with h' | h'
    · exact Or.inl h'
    · rw [h']
      exact third_vertex_cases hr hv hc hd (not_side_of_new hr hv hc hd hq)
  · exact mem_cycle_or_isInterior (inside_new_subset hr hv hr' hv' hc hd hq hz)

end Step

variable {A : PeelingAlgorithm} {T : Triangulation} {x y z : ℕ × List T.Dart} {m n k l r : ℕ}
  {u : List ℕ} {j : ℕ}

theorem Recorded.encloses (hR : ReachableRegions) (hx : Recorded A x) :
    Encloses T.toRootedMap x.2 := by
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T x.1)
  exact hr.encloses (valid_of_reachable (explore_reachable A T x.1)).external hx

/-- **A child is nested in its mother.** -/
theorem within_child (hR : ReachableRegions) (hx : Recorded A x) (hy : y ∈ A.children T x)
    {v : T.Vertex} (hv : Within y.2 v) : Within x.2 v := by
  rcases mem_children_cases hy with ⟨m, d, hd, ha, hn, -, hq⟩ | ⟨-, rfl⟩
  · obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T m)
    obtain ⟨R', hr'⟩ := hR T _ (explore_reachable A T (m + 1))
    have hv' := valid_of_reachable (explore_reachable A T (m + 1))
    rw [explore_succ_some hn] at hr' hv'
    exact within_new hr (valid_of_reachable (explore_reachable A T m)) hr' hv' (ha.mem_holes hx)
      hd hq hv
  · exact hv

/-- **The cycles of a left-twig are nested.** -/
theorem within_twig (hR : ReachableRegions) (hy : twig A T u k = some y)
    (hz : twig A T u l = some z) (hkl : k ≤ l) {v : T.Vertex} (hv : Within z.2 v) :
    Within y.2 v := by
  induction l, hkl using Nat.le_induction generalizing z with
  | base => rwa [Option.some.inj (hy.symm.trans hz)]
  | succ l _ ih =>
    obtain ⟨w, hw, hc⟩ := twig_succ_eq_some hz
    exact ih hw (within_child hR (twig_recorded hw) (List.mem_of_getElem? hc) hv)

/-- The vertices of a recorded cycle are not strictly inside a hole at a later time. -/
theorem not_isInterior_of_recorded (hR : ReachableRegions) (hx : Recorded A x)
    (hy : Recorded A y) (hxy : x.1 ≤ y.1) {e : T.Dart} (he : e ∈ x.2) :
    ¬ IsInterior y.2 (T.origin e) := by
  intro hi
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T y.1)
  refine hr.isInterior_notMem_vertices (valid_of_reachable (explore_reachable A T y.1)) hy hi ?_
  exact Set.image_mono (explore_sides_mono A T hxy)
    ((valid_of_reachable (explore_reachable A T x.1)).origin_mem_vertices hx he)

/-! ## The distance from the first cycle -/

/-- **The distance from the first cycle is nondecreasing along each left-twig**, for every peeling
algorithm. It is `∞` after the last cycle. -/
theorem cycleDist_cycle_mono (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation)
    (u : List ℕ) : Monotone fun k => T.cycleDist (A.cycle T u k) (A.cycle T u 0) := by
  intro k l hkl
  change T.cycleDist (A.cycle T u k) (A.cycle T u 0) ≤ T.cycleDist (A.cycle T u l) (A.cycle T u 0)
  cases hz : twig A T u l with
  | none => simp [cycle_of_twig_none hz]
  | some z =>
    obtain ⟨y, hy⟩ := twig_exists_of_le hz hkl
    obtain ⟨x, hx⟩ := twig_exists_of_le hz (Nat.zero_le l)
    rw [cycle_of_twig hz, cycle_of_twig hy, cycle_of_twig hx]
    refine le_cycleDist_iff.mpr fun d hd e he => ?_
    obtain ⟨w, hw⟩ := (graph_reachable (T.origin d) (T.origin e)).exists_walk_length_eq_dist
    obtain ⟨a, ha, w', hw'⟩ := exists_walk_from_cycle ((twig_recorded hy).encloses hR)
      (within_twig hR hy hz hkl (Or.inl ⟨d, hd, rfl⟩))
      (not_isInterior_of_recorded hR (twig_recorded hx) (twig_recorded hy)
        (twig_time_le hx hy (Nat.zero_le k)) he) w
    refine (cycleDist_le ha he).trans ?_
    exact_mod_cast (SimpleGraph.dist_le w').trans (hw'.trans hw.le)

/-- A recorded cycle and a cycle on or inside it: the minimal heights differ by the distance, or by
the distance plus one. -/
theorem minOn_compare (hR : ReachableRegions) (hA : A.IsLayers) (hx : Recorded A x)
    {q : List T.Dart} (hq : ∀ e ∈ q, Within x.2 (T.origin e)) :
    minOn T.toRootedMap x.2 + T.cycleDist q x.2 ≤ minOn T.toRootedMap q ∧
      minOn T.toRootedMap q ≤ minOn T.toRootedMap x.2 + T.cycleDist q x.2 + 1 := by
  refine ⟨minOn_add_cycleDist_le (hx.encloses hR) hq, ?_⟩
  rw [add_right_comm]
  refine minOn_le_add_cycleDist hx.ne_nil fun e he => ?_
  rcases height_hole_le hR hA hx he with h | h
  · exact h.le.trans le_self_add
  · exact h.le

/-- **(C3)** With `M k` the minimal height of the cycle `k` of the left-twig `u` and `D k` its
distance to the first cycle, `M 0 + D k ≤ M k ≤ M 0 + D k + 1`. After the last cycle the three
terms are `∞`. -/
theorem minOn_cycle_compare (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation)
    (u : List ℕ) (k : ℕ) :
    minOn T.toRootedMap (A.cycle T u 0) + T.cycleDist (A.cycle T u k) (A.cycle T u 0) ≤
        minOn T.toRootedMap (A.cycle T u k) ∧
      minOn T.toRootedMap (A.cycle T u k) ≤
        minOn T.toRootedMap (A.cycle T u 0) +
          T.cycleDist (A.cycle T u k) (A.cycle T u 0) + 1 := by
  cases hz : twig A T u k with
  | none => simp [cycle_of_twig_none hz]
  | some z =>
    obtain ⟨x, hx⟩ := twig_exists_of_le hz (Nat.zero_le k)
    rw [cycle_of_twig hz, cycle_of_twig hx]
    exact minOn_compare hR hA (twig_recorded hx) fun e he =>
      within_twig hR hx hz (Nat.zero_le k) (Or.inl ⟨e, he, rfl⟩)

/-- **(C3)** when all the vertices of the first cycle have the same height `a`: then
`M k = a + D k`. -/
theorem minOn_cycle_eq_of_flat (hR : ReachableRegions) (hx : A.cycle T u 0 ≠ []) {a : ℕ}
    (ha : ∀ e ∈ A.cycle T u 0, T.height (T.origin e) = a) (k : ℕ) :
    minOn T.toRootedMap (A.cycle T u k) =
      a + T.cycleDist (A.cycle T u k) (A.cycle T u 0) := by
  cases hz : twig A T u k with
  | none => simp [cycle_of_twig_none hz]
  | some z =>
    obtain ⟨x, hx'⟩ := twig_exists_of_le hz (Nat.zero_le k)
    have hm : minOn T.toRootedMap (A.cycle T u 0) = a := by
      obtain ⟨e, he, h, -⟩ := exists_lowest hx
      rw [h, ha e he]
    refine le_antisymm (minOn_le_add_cycleDist hx fun e he => by rw [ha e he]) ?_
    rw [← hm, cycle_of_twig hz, cycle_of_twig hx']
    exact minOn_add_cycleDist_le ((twig_recorded hx').encloses hR) fun e he =>
      within_twig hR hx' hz (Nat.zero_le k) (Or.inl ⟨e, he, rfl⟩)

/-- **(C4)** The minimal height of the first cycle of a daughter `v = j :: u` is that of the first
cycle of `u` plus `birthHeight v`, or one more. If there is no left-twig `v`, the terms are `∞`. -/
theorem minOn_daughter_compare (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation)
    (u : List ℕ) (j : ℕ) :
    minOn T.toRootedMap (A.cycle T u 0) + A.birthHeight T (j :: u) ≤
        minOn T.toRootedMap (A.cycle T (j :: u) 0) ∧
      minOn T.toRootedMap (A.cycle T (j :: u) 0) ≤
        minOn T.toRootedMap (A.cycle T u 0) + A.birthHeight T (j :: u) + 1 := by
  change minOn _ _ + T.cycleDist _ _ ≤ _ ∧ _ ≤ minOn _ _ + T.cycleDist _ _ + 1
  cases hy : A.twigStart T (j :: u) with
  | none => simp [cycle_of_twig_none ((twig_zero A T _).trans hy)]
  | some y =>
    obtain ⟨k, z, hz, hzy⟩ := exists_mother hy
    obtain ⟨x, hx⟩ := twig_exists_of_le hz (Nat.zero_le k)
    rw [cycle_of_twig ((twig_zero A T _).trans hy), cycle_of_twig hx]
    exact minOn_compare hR hA (twig_recorded hx) fun e he =>
      within_twig hR hx hz (Nat.zero_le k)
        (within_child hR (twig_recorded hz) (List.mem_of_getElem? hzy) (Or.inl ⟨e, he, rfl⟩))

/-- The boundary has minimal height `0`. -/
theorem minOn_start_nil (A : PeelingAlgorithm) (T : Triangulation) :
    minOn T.toRootedMap (A.cycle T [] 0) = 0 := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (simpleCycle_boundary T).nonempty
  have h := minOn_le hd
  rw [height_boundary T.perimeter_pos hd] at h
  exact le_antisymm h zero_le

/-- **(C5)** The minimal height of the first cycle of `u` is at least the sum of `birthHeight v`
over the ancestors `v` of `u`, `u` included, and it exceeds this sum by at most the length of `u`.
The ancestors of `u` are its suffixes `u.tails`. -/
theorem minOn_start_compare (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation)
    (u : List ℕ) :
    (u.tails.map (A.birthHeight T)).sum ≤ minOn T.toRootedMap (A.cycle T u 0) ∧
      minOn T.toRootedMap (A.cycle T u 0) ≤
        (u.tails.map (A.birthHeight T)).sum + u.length := by
  induction u with
  | nil =>
    have h : A.birthHeight T [] = 0 := rfl
    simp [minOn_start_nil, h]
  | cons j u ih =>
    obtain ⟨h₁, h₂⟩ := minOn_daughter_compare hR hA T u j
    rw [List.tails_cons, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor
    · rw [add_comm]
      exact (add_le_add_left ih.1 _).trans h₁
    · refine h₂.trans ((add_le_add_left (add_le_add_left ih.2 _) 1).trans (le_of_eq ?_))
      ring

end Twigs
end PlanarMapsGrowthFragmentations
