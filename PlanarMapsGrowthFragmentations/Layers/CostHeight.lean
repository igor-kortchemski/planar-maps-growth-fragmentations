/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Cost
public import PlanarMapsGrowthFragmentations.Layers.Theta
public import PlanarMapsGrowthFragmentations.Peeling.Termination

/-!
# The height of a triangulation is at most one plus the largest cost

Along a peeling by layers, frozen or not, the mean height of the vertices of a hole is at most the
cost of the hole (`meanHeight_le_cost`): in a split a child keeps a part of the vertices of its
mother, whose heights take two consecutive values, and a new vertex is at most one level above the
lowest vertices. A vertex is at most one level above the mean of the hole where it is revealed, and
a peeling by layers reveals every vertex, so the heights are at most `1 + maxCost`
(`iSup_height_le`).
-/

@[expose] public section

open Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations

open WithHoles PeelingD2

/-- The largest cost of a hole in the exploration of `T`. -/
noncomputable def PeelingAlgorithm.maxCost (A : PeelingAlgorithm) (T : Triangulation) : ℝ≥0∞ :=
  ⨆ n, ⨆ y ∈ A.costs T n, ENNReal.ofReal y

namespace PeelingD2

/-! ## Means of lists with two consecutive values -/

/-- The mean of a part of a list of integers with values in `{s, s + 1}` exceeds the mean of the
list by at most the proportion of the omitted terms. -/
theorem mean_le_of_subperm {l m : List ℕ} {s : ℕ} (h : l.Subperm m) (hl : l ≠ [])
    (hs : ∀ x ∈ m, x = s ∨ x = s + 1) :
    (l.sum : ℝ) / l.length ≤
      (m.sum : ℝ) / m.length + ((m.length : ℝ) - l.length) / m.length := by
  obtain ⟨r, hr⟩ : ∃ r, m.Perm (l ++ r) := by
    obtain ⟨w, hw, hws⟩ := h
    obtain ⟨r, hr⟩ := hws.exists_perm_append
    exact ⟨r, hr.trans (hw.append_right r)⟩
  have hk : 0 < l.length := List.length_pos_iff.mpr hl
  have h₁ : l.sum ≤ l.length * (s + 1) := by
    simpa using List.sum_le_length_nsmul l (s + 1) fun x hx => by
      have := hs x (hr.mem_iff.mpr (List.mem_append_left _ hx))
      omega
  have h₂ : r.length * s ≤ r.sum := by
    simpa using List.length_nsmul_le_sum r s fun x hx => by
      have := hs x (hr.mem_iff.mpr (List.mem_append_right _ hx))
      omega
  have hlen : m.length = l.length + r.length := by rw [hr.length_eq, List.length_append]
  have hsum : m.sum = l.sum + r.sum := by rw [hr.sum_eq, List.sum_append]
  rw [hlen, hsum]
  have hk' : (0 : ℝ) < l.length := by exact_mod_cast hk
  have hj : (0 : ℝ) ≤ r.length := Nat.cast_nonneg _
  have h₁' : (l.sum : ℝ) ≤ l.length * (s + 1) := by exact_mod_cast h₁
  have h₂' : (r.length : ℝ) * s ≤ r.sum := by exact_mod_cast h₂
  simp only [Nat.cast_add]
  rw [← add_div, div_le_div_iff₀ hk' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₁' hj, mul_le_mul_of_nonneg_left h₂' hk'.le]

/-! ## Mean heights -/

/-- The mean height of the origins of the darts of a cycle, counted along the cycle. -/
noncomputable def meanHeight {T : RootedMap} (c : List T.Dart) : ℝ :=
  (c.map fun e => (T.height (T.origin e) : ℝ)).sum / c.length

theorem meanHeight_eq {T : RootedMap} (c : List T.Dart) :
    meanHeight c = ((c.map fun e => T.height (T.origin e)).sum : ℝ) /
      (c.map fun e => T.height (T.origin e)).length := by
  rw [meanHeight, List.length_map, Nat.cast_list_sum, List.map_map]
  rfl

/-- The mean is at least the smallest height. -/
theorem le_meanHeight {T : RootedMap} {c : List T.Dart} {s : ℕ} (hc : c ≠ [])
    (hs : ∀ e ∈ c, s ≤ T.height (T.origin e)) : (s : ℝ) ≤ meanHeight c := by
  have hk : 0 < c.length := List.length_pos_iff.mpr hc
  have h := List.length_nsmul_le_sum (c.map fun e => T.height (T.origin e)) s (by simpa using hs)
  rw [meanHeight_eq, List.length_map, le_div_iff₀ (by exact_mod_cast hk)]
  rw [List.length_map, smul_eq_mul, mul_comm] at h
  exact_mod_cast h

section Step

variable {T : Triangulation} {c : List T.Dart} {d : T.Dart}

/-- In a split, the heights of a child are a part of the heights of its mother. -/
private theorem heights_subperm {l q : List T.Dart} (hf : T.leftFace d ≠ T.externalFace)
    (hex : ∃ e ∈ d :: l, T.origin e = T.origin (T.face (T.face d)))
    (hq : q = T.edge (T.face d) ::
        l.takeWhile (T.origin · ≠ T.origin (T.face (T.face d))) ∨
      q = T.edge (T.face (T.face d)) ::
        l.dropWhile (T.origin · ≠ T.origin (T.face (T.face d)))) :
    (q.map fun e => T.height (T.origin e)).Subperm
      ((d :: l).map fun e => T.height (T.origin e)) := by
  let v := T.origin (T.face (T.face d))
  let P : T.Dart → Bool := fun e => decide (T.origin e ≠ v)
  have hp : l.takeWhile P ++ l.dropWhile P = l := List.takeWhile_append_dropWhile
  have ha : T.origin (T.edge (T.face d)) = v := (origin_face_eq_target (T.face d)).symm
  have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := target_third hf
  rcases hq with rfl | rfl
  · change ((T.edge (T.face d) :: l.takeWhile P).map _).Subperm _
    cases ht : l.dropWhile P with
    | nil =>
      have hv : T.origin d = v := by
        obtain ⟨e, he, hv⟩ := hex
        rcases List.mem_cons.mp he with rfl | he
        · exact hv
        · have := List.dropWhile_eq_nil_iff.mp ht e he
          simp [P, v, hv] at this
      rw [List.map_cons, List.map_cons, ha, ← hv]
      exact (((List.takeWhile_sublist P).map _).cons_cons _).subperm
    | cons x xs =>
      have hx : T.origin x = v := by
        have hlen : 0 < (l.dropWhile P).length := by simp [ht]
        have hfail := List.dropWhile_get_zero_not (p := P) l hlen
        have hget : (l.dropWhile P)[0] = x := List.getElem_of_eq ht hlen
        simp only [List.get_eq_getElem, hget] at hfail
        simpa [P] using hfail
      rw [List.map_cons, ha, ← hx, ← List.map_cons (f := fun e => T.height (T.origin e))]
      have h₁ : (x :: l.takeWhile P).Subperm (d :: l) := by
        refine (List.perm_append_singleton x _).symm.subperm.trans ?_
        refine List.Sublist.subperm (List.Sublist.trans ?_ (List.sublist_cons_self d l))
        conv_rhs => rw [← hp, ht]
        exact (List.Sublist.refl _).append ((List.nil_sublist xs).cons_cons x)
      obtain ⟨w, hw, hws⟩ := h₁
      exact ⟨_, hw.map _, hws.map _⟩
  · rw [List.map_cons, List.map_cons, hb]
    exact (((List.dropWhile_sublist P).map _).cons_cons _).subperm

/-- **The mean height of a child exceeds that of its mother by at most the cost of the step**, when
one peels at a lowest vertex of a hole whose heights take two consecutive values. -/
theorem meanHeight_peelHole (hd : d ∈ c) (hf : after d c ≠ [T.edge d] →
      T.leftFace d ≠ T.externalFace)
    (hs : ∀ e ∈ c, T.height (T.origin e) = T.height (T.origin d) ∨
      T.height (T.origin e) = T.height (T.origin d) + 1)
    {q : List T.Dart} (hq : q ∈ peelHole d (after d c)) :
    meanHeight q ≤ meanHeight c + stepCost c.length q.length := by
  have hperm : (d :: after d c).Perm c := cons_after hd ▸ List.rotate_perm c _
  have hpos : 0 < c.length := List.length_pos_of_mem hd
  have hmean : (T.height (T.origin d) : ℝ) ≤ meanHeight c :=
    le_meanHeight (List.ne_nil_of_mem hd) fun e he => by
      have := hs e he
      omega
  unfold peelHole at hq
  split at hq
  · simp at hq
  rename_i hclose
  have hf := hf hclose
  dsimp only at hq
  split at hq
  · rename_i hex
    have hsub : (q.map fun e => T.height (T.origin e)).Subperm
        (c.map fun e => T.height (T.origin e)) :=
      (heights_subperm hf hex (by simpa using hq)).trans (hperm.map _).subperm
    have hne : q ≠ [] := by
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · rw [List.mem_singleton.mp hq]
        simp
    have hle : q.length ≤ c.length := by simpa using hsub.length_le
    have h := mean_le_of_subperm hsub (by simpa using hne) (s := T.height (T.origin d))
      (by simpa using hs)
    rw [← meanHeight_eq, ← meanHeight_eq, List.length_map, List.length_map] at h
    rwa [stepCost_of_le hle]
  · obtain rfl := List.mem_singleton.mp hq
    have hlen : (after d c).length + 1 = c.length := length_cons_after hd
    have hv : T.height (T.origin (T.face (T.face d))) ≤ T.height (T.origin d) + 1 := by
      have := height_origin_le (T.face (T.face d))
      rwa [target_third hf] at this
    have hv' : (T.height (T.origin (T.face (T.face d))) : ℝ) ≤ meanHeight c + 1 := by
      have : (T.height (T.origin (T.face (T.face d))) : ℝ) ≤ T.height (T.origin d) + 1 := by
        exact_mod_cast hv
      linarith
    have ha : T.origin (T.edge (T.face d)) = T.origin (T.face (T.face d)) :=
      (origin_face_eq_target (T.face d)).symm
    have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := target_third hf
    have hsum := (hperm.map fun e => (T.height (T.origin e) : ℝ)).sum_eq
    have hm : (c.map fun e => (T.height (T.origin e) : ℝ)).sum = meanHeight c * c.length := by
      rw [meanHeight, div_mul_cancel₀]
      exact_mod_cast hpos.ne'
    rw [hm, List.map_cons, List.sum_cons] at hsum
    have hl : (T.edge (T.face (T.face d)) :: T.edge (T.face d) :: after d c).length =
        c.length + 1 := by simp [← hlen]
    rw [hl, stepCost_succ, meanHeight, hl, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, ha, hb]
    push_cast
    have h0 : (0 : ℝ) < (c.length : ℝ) + 1 := by positivity
    rw [div_le_iff₀ h0, add_mul, one_div_mul_cancel h0.ne']
    linarith

end Step

/-! ## The mean heights along a peeling by layers -/

variable {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ} {b : ℝ}

/-- **The mean height of a hole is at most its cost**, along every peeling by layers, frozen or
not. -/
theorem meanHeight_le_cost (hR : ReachableRegions) (hA : A.IsLayersFrozenBelow b)
    (T : Triangulation) (n : ℕ) : ∀ x ∈ A.costHoles T n, meanHeight x.1 ≤ x.2 := by
  induction n with
  | zero =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    have h0 : (T.boundary.map fun e => (T.height (T.origin e) : ℝ)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      rw [height_boundary T.perimeter_pos he, Nat.cast_zero]
    simp [meanHeight, h0]
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => rwa [costHoles_succ_of_none hn]
    | some d =>
      rw [costHoles_succ_of_some hn]
      intro x hx
      obtain ⟨⟨c, y⟩, hy, hx⟩ := List.mem_flatMap.mp hx
      split at hx
      · rename_i hd
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have hh := explore_reachable A T n
        obtain ⟨R, hr⟩ := hR T _ hh
        have hv := valid_of_reachable hh
        have hc := mem_holes_of_mem_costHoles hy
        have hspec := IsLayersFrozenBelow.next_spec hA hR hn hc hd
        refine (meanHeight_peelHole hd (fun hne => ?_) (fun e he => ?_) hq).trans
          (add_le_add_left (ih _ hy) _)
        · exact leftFace_ne_external_of_not_side hv fun hs =>
            hne ((hr.close_iff_side hv hc hd).mpr hs)
        · exact (layersState_explore hR hA T n).height_hole hc hd (hspec.2 c hc hspec.1) he
      · exact List.mem_singleton.mp hx ▸ ih _ hy

/-- The same statement for the parallel lists of the holes and of the costs. -/
theorem meanHeight_le_costs (hR : ReachableRegions) (hA : A.IsLayersFrozenBelow b) {i : ℕ}
    {c : List T.Dart} {y : ℝ} (hc : (A.explore T n).holes[i]? = some c)
    (hy : (A.costs T n)[i]? = some y) : meanHeight c ≤ y := by
  rw [← costHoles_map_fst, List.getElem?_map] at hc
  rw [PeelingAlgorithm.costs, List.getElem?_map] at hy
  cases hx : (A.costHoles T n)[i]? with
  | none => simp [hx] at hc
  | some x =>
    rw [hx] at hc hy
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hy
    exact meanHeight_le_cost hR hA T n x (List.mem_of_getElem? hx)

/-- A hole whose vertices have height at least `r` has cost at least `r`. This applies to all the
holes at the time `θ_r`. -/
theorem le_cost_of_above (hR : ReachableRegions) (hA : A.IsLayersFrozenBelow b) {r : ℕ}
    {x : List T.Dart × ℝ} (hx : x ∈ A.costHoles T n)
    (hr : ∀ e ∈ x.1, r ≤ T.height (T.origin e)) : (r : ℝ) ≤ x.2 :=
  (le_meanHeight ((valid_of_reachable (explore_reachable A T n)).nonempty _
    (mem_holes_of_mem_costHoles hx)) hr).trans (meanHeight_le_cost hR hA T n x hx)

/-! ## The heights of the vertices -/

/-- A vertex revealed by a peeling by layers, frozen or not, is at most one level above a cost. -/
theorem exists_cost_of_mem_vertices (hR : ReachableRegions) (hA : A.IsLayersFrozenBelow b)
    {x : T.Vertex} (hx : x ∈ (A.explore T n).vertices) :
    ∃ m ≤ n, ∃ y ∈ A.costs T m, (T.height x : ℝ) ≤ 1 + y := by
  induction n with
  | zero =>
    obtain ⟨d, hd, rfl⟩ := hx
    refine ⟨0, le_rfl, 0, by simp [costs_zero], ?_⟩
    rw [height_eq_zero_iff.mpr ⟨d, rfl, hd⟩]
    simp
  | succ n ih =>
    have hold (hx : x ∈ (A.explore T n).vertices) :
        ∃ m ≤ n + 1, ∃ y ∈ A.costs T m, (T.height x : ℝ) ≤ 1 + y := by
      obtain ⟨m, hm, h⟩ := ih hx
      exact ⟨m, hm.trans (Nat.le_succ n), h⟩
    cases hn : A.next T (A.explore T n) with
    | none => exact hold (explore_succ_of_none hn ▸ hx)
    | some d =>
      rw [explore_succ_of_some hn] at hx
      have hh := explore_reachable A T n
      have hv := valid_of_reachable hh
      obtain ⟨R, hr⟩ := hR T _ hh
      obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ hn
      by_cases hs : d ∈ (A.explore T n).sides
      · rw [vertices_peel_of_side hs] at hx
        exact hold hx
      rw [vertices_peel hv hc hd] at hx
      rcases hx with rfl | hx
      · obtain ⟨y, hy⟩ := exists_cost_of_mem_holes hc
        have hspec := IsLayersFrozenBelow.next_spec hA hR hn hc hd
        have h₁ := le_cost_of_above hR hA hy (hspec.2 c hc hspec.1)
        have h₂ := height_origin_le (T.face (T.face d))
        rw [target_third (leftFace_ne_external_of_not_side hv hs)] at h₂
        refine ⟨n, Nat.le_succ n, y, mem_costs_of_mem_costHoles hy, ?_⟩
        have h₃ : (T.height (T.origin (T.face (T.face d))) : ℝ) ≤ T.height (T.origin d) + 1 := by
          exact_mod_cast h₂
        linarith
      · exact hold hx

/-- **A peeling by layers reveals every vertex.** The triangulation may be infinite. -/
theorem exists_mem_vertices (hR : ReachableRegions) (hA : A.IsLayers) (x : T.Vertex) :
    ∃ n, x ∈ (A.explore T n).vertices := by
  obtain ⟨n, hn⟩ := exists_holes_above hR hA T (T.height x)
  refine ⟨n, ?_⟩
  obtain ⟨z⟩ := x
  change ∀ c ∈ _, ∀ e ∈ c, T.height (T.origin z) ≤ _ at hn
  change T.origin z ∈ _
  have hh := explore_reachable A T n
  have hv := valid_of_reachable hh
  obtain ⟨R, hr⟩ := hR T _ hh
  by_cases hz : T.leftFace z ∈ (A.explore T n).faces
  · exact ⟨z, hz, rfl⟩
  obtain ⟨c, hc, hi⟩ := (hr.cover _).mp hz
  rw [← hr.inside_eq hv.external hc] at hi
  rcases mem_cycle_or_isInterior hi with ⟨e, he, ho⟩ | hx
  · exact ho ▸ hv.origin_mem_vertices hc he
  · have := (hr.encloses hv.external hc).height_interior (hn c hc) hx
    omega

/-- Every vertex is at most one level above the cost of a hole of the exploration. -/
theorem exists_cost_of_height (hR : ReachableRegions) (hA : A.IsLayers) (x : T.Vertex) :
    ∃ n, ∃ y ∈ A.costs T n, (T.height x : ℝ) ≤ 1 + y := by
  obtain ⟨n, hn⟩ := exists_mem_vertices hR hA x
  obtain ⟨m, -, h⟩ := exists_cost_of_mem_vertices hR hA hn
  exact ⟨m, h⟩

theorem ofReal_le_maxCost {y : ℝ} (hy : y ∈ A.costs T n) : ENNReal.ofReal y ≤ A.maxCost T :=
  le_iSup_of_le n (le_iSup₂_of_le y hy le_rfl)

/-- **The height of a vertex is at most `1 + maxCost`.** -/
theorem height_le_one_add_maxCost (hR : ReachableRegions) (hA : A.IsLayers) (x : T.Vertex) :
    (T.height x : ℝ≥0∞) ≤ 1 + A.maxCost T := by
  obtain ⟨n, y, hy, h⟩ := exists_cost_of_height hR hA x
  calc (T.height x : ℝ≥0∞) = ENNReal.ofReal (T.height x) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (1 + y) := ENNReal.ofReal_le_ofReal h
    _ = 1 + ENNReal.ofReal y := by
      rw [ENNReal.ofReal_add zero_le_one (costs_nonneg hy), ENNReal.ofReal_one]
    _ ≤ 1 + A.maxCost T := add_le_add_right (ofReal_le_maxCost hy) 1

/-- The supremum of the heights, with the value `0` if they are unbounded, is at most the height of
a vertex. -/
theorem exists_iSup_height_le (T : RootedMap) : ∃ x, (⨆ x, T.height x) ≤ T.height x := by
  have : Nonempty T.Vertex := ⟨T.origin T.root⟩
  by_cases hb : BddAbove (Set.range T.height)
  · obtain ⟨x, hx⟩ := Nat.sSup_mem (Set.range_nonempty T.height) hb
    exact ⟨x, hx.ge⟩
  · exact ⟨T.origin T.root, by simp [Nat.iSup_of_not_bddAbove hb]⟩

/-- **The maximal height is at most `1 + maxCost`**, for a peeling by layers. -/
theorem iSup_height_le (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) :
    ((⨆ x, T.height x : ℕ) : ℝ≥0∞) ≤ 1 + A.maxCost T := by
  obtain ⟨x, hx⟩ := exists_iSup_height_le T.toRootedMap
  exact (Nat.cast_le.mpr hx).trans (height_le_one_add_maxCost hR hA x)

/-- If the maximal height is at least `1 + a`, then some hole has cost at least `a`. -/
theorem exists_cost_of_le_iSup_height (hR : ReachableRegions) (hA : A.IsLayers) {a : ℝ}
    (ha : 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)) : ∃ n, ∃ y ∈ A.costs T n, a ≤ y := by
  obtain ⟨x, hx⟩ := exists_iSup_height_le T.toRootedMap
  obtain ⟨n, y, hy, h⟩ := exists_cost_of_height hR hA x
  have hx' : ((⨆ x, T.height x : ℕ) : ℝ) ≤ T.height x := by exact_mod_cast hx
  exact ⟨n, y, hy, by linarith⟩

/-! ## Finite triangulations -/

/-- The exploration of a finite triangulation stops. -/
theorem exists_next_eq_none (hR : ReachableRegions) [Finite T.Dart] (A : PeelingAlgorithm) :
    ∃ N, A.next T (A.explore T N) = none := by
  have h := stopTime_lt_top_of_trivial (T₀ := T) A fun {h} hh c hc d hd hs => by
    obtain ⟨R, hr⟩ := hR T h hh
    exact (hr.close_iff_side (valid_of_reachable hh) hc hd).mpr hs
  by_contra hn
  simp [PeelingAlgorithm.stopTime, firstTime, hn] at h

/-- After the exploration stops, nothing changes. -/
theorem explore_costHoles_of_stop {N : ℕ} (hN : A.next T (A.explore T N) = none) (k : ℕ) :
    A.explore T (N + k) = A.explore T N ∧ A.costHoles T (N + k) = A.costHoles T N := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hk : A.next T (A.explore T (N + k)) = none := by rw [ih.1, hN]
    rw [← add_assoc]
    exact ⟨(explore_succ_of_none hk).trans ih.1, (costHoles_succ_of_none hk).trans ih.2⟩

/-- For a finite triangulation the largest cost is a maximum. -/
theorem exists_maxCost_eq (hR : ReachableRegions) [Finite T.Dart] (A : PeelingAlgorithm) :
    ∃ n, ∃ y ∈ A.costs T n, A.maxCost T = ENNReal.ofReal y ∧ ∀ m, ∀ z ∈ A.costs T m, z ≤ y := by
  obtain ⟨N, hN⟩ := exists_next_eq_none hR (T := T) A
  let S : Set ℝ := ⋃ n ∈ Finset.range (N + 1), {y | y ∈ A.costs T n}
  have hS : S.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => List.finite_toSet _
  have hmem (m : ℕ) (z : ℝ) (hz : z ∈ A.costs T m) : z ∈ S := by
    rcases Nat.lt_or_ge m (N + 1) with hm | hm
    · exact Set.mem_biUnion (Finset.mem_range.mpr hm) hz
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hm)
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N)) ?_
      change z ∈ A.costs T N
      rwa [PeelingAlgorithm.costs, (explore_costHoles_of_stop hN k).2] at hz
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id hS
    ⟨0, hmem 0 0 (by simp [costs_zero])⟩
  obtain ⟨n, -, hn⟩ := Set.mem_iUnion₂.mp hy
  refine ⟨n, y, hn, le_antisymm ?_ (ofReal_le_maxCost hn), fun m z hz => hmax z (hmem m z hz)⟩
  exact iSup_le fun m => iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (hmax z (hmem m z hz))

theorem maxCost_ne_top (hR : ReachableRegions) [Finite T.Dart] (A : PeelingAlgorithm) :
    A.maxCost T ≠ ⊤ := by
  obtain ⟨n, y, -, h, -⟩ := exists_maxCost_eq hR (T := T) A
  exact h ▸ ENNReal.ofReal_ne_top

/-- The bound on the maximal height of a finite triangulation, in `ℝ`. -/
theorem iSup_height_le_toReal (hR : ReachableRegions) [Finite T.Dart] (hA : A.IsLayers) :
    ((⨆ x, T.height x : ℕ) : ℝ) ≤ 1 + (A.maxCost T).toReal := by
  have hm := maxCost_ne_top hR (T := T) A
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hm⟩)
    (iSup_height_le hR hA T)
  rwa [ENNReal.toReal_natCast, ENNReal.toReal_add ENNReal.one_ne_top hm,
    ENNReal.toReal_one] at h

end PeelingD2
end PlanarMapsGrowthFragmentations
