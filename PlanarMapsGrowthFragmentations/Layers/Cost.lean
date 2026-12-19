/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Rigidity

/-!
# The costs of the holes of a peeling exploration

When a hole of length `m` is peeled, each new hole of length `k` receives the cost of its mother
plus `stepCost m k`, which is `1 / (m + 1)` for a new vertex and `(m - k) / m` in a split. The cost
of the initial hole is `0`.

* `PeelingAlgorithm.costHoles`: the holes with their costs, in the order of the holes;
* `PeelingAlgorithm.costs`: the costs; `PeelingAlgorithm.costPairs`: the pairs (length, cost);
* `costs_succ`: the pairs at step `n + 1` are the function `stepPairs` of the index of the peeled
  hole, of the event, and of the pairs at step `n`;
* `costPairs_eq_of_same`: the pairs depend only on the state up to isomorphism.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations

open WithHoles

/-! ## The pairs (length, cost) -/

namespace PeelingD2

/-- The cost of the passage from a hole of length `m` to a child of length `k`. -/
noncomputable def stepCost (m k : ℕ) : ℝ :=
  if k ≤ m then ((m : ℝ) - k) / m else 1 / ((m : ℝ) + 1)

theorem stepCost_of_le {m k : ℕ} (h : k ≤ m) : stepCost m k = ((m : ℝ) - k) / m :=
  ite_eq_left h

theorem stepCost_succ (m : ℕ) : stepCost m (m + 1) = 1 / ((m : ℝ) + 1) :=
  ite_eq_right (Nat.not_succ_le_self m)

theorem stepCost_nonneg (m k : ℕ) : 0 ≤ stepCost m k := by
  unfold stepCost
  split
  · rename_i h
    have : (k : ℝ) ≤ m := by exact_mod_cast h
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · positivity

theorem stepCost_le_one (m k : ℕ) : stepCost m k ≤ 1 := by
  unfold stepCost
  split
  · exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (Nat.cast_nonneg _)
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The lengths of the holes that replace a hole of length `m`. -/
def childLengths (m : ℕ) : Event → List ℕ
  | .close => []
  | .split k => [k + 1, m - k]
  | .grow => [m + 1]

/-- The pairs (length, cost) that replace the pair `x`. -/
noncomputable def childPairs (x : ℕ × ℝ) (e : Event) : List (ℕ × ℝ) :=
  (childLengths x.1 e).map fun k => (k, x.2 + stepCost x.1 k)

/-- The list of the pairs (length, cost) after a step: the pair of index `i` is replaced in place by
its children for the event `e`. -/
noncomputable def stepPairs (i : ℕ) (e : Event) (l : List (ℕ × ℝ)) : List (ℕ × ℝ) :=
  l.take i ++ (l[i]?.elim [] fun x => childPairs x e) ++ l.drop (i + 1)

theorem stepPairs_append (p q : List (ℕ × ℝ)) (x : ℕ × ℝ) (e : Event) :
    stepPairs p.length e (p ++ x :: q) = p ++ childPairs x e ++ q := by
  simp [stepPairs, List.drop_append]

/-! ## The peeled hole and its event -/

section Peeled

variable {T : RootedMap}

/-- The index of the hole which contains the dart `d`. -/
noncomputable def peeledIndex (h : WithHoles T) (d : T.Dart) : ℕ :=
  h.holes.findIdx fun c => decide (d ∈ c)

/-- The event when the dart `d` is peeled. -/
noncomputable def peeledEvent (h : WithHoles T) (d : T.Dart) : Event :=
  event d (after d (h.holes.getD (peeledIndex h d) []))

theorem length_cons_after {c : List T.Dart} {d : T.Dart} (hd : d ∈ c) :
    (d :: after d c).length = c.length := by
  rw [cons_after hd, List.length_rotate]

theorem peelHole_lengths {c : List T.Dart} {d : T.Dart} (hd : d ∈ c) :
    (peelHole d (after d c)).map List.length = childLengths c.length (event d (after d c)) := by
  rw [peelHole_perimeters, length_cons_after hd]
  cases event d (after d c) <;> rfl

private theorem findIdx_append_cons {α : Type*} (P : α → Bool) {p q : List α} {c : α}
    (hp : ∀ a ∈ p, P a = false) (hc : P c = true) : (p ++ c :: q).findIdx P = p.length := by
  induction p with
  | nil => simp [List.findIdx_cons, hc]
  | cons a p ih =>
    rw [List.cons_append, List.findIdx_cons, hp a List.mem_cons_self,
      ih fun b hb => hp b (List.mem_cons_of_mem _ hb)]
    rfl

variable {h : WithHoles T} {R : List T.Dart → Set T.Face} {d : T.Dart} {c : List T.Dart}

/-- The other holes do not contain the peeled dart. -/
theorem IsRegions.notMem_of_append (hr : IsRegions h R) {p q : List (List T.Dart)}
    (hc : h.holes = p ++ c :: q) (hd : d ∈ c) : (∀ a ∈ p, d ∉ a) ∧ ∀ a ∈ q, d ∉ a := by
  have hpq := List.pairwise_append.mp (hc ▸ hr.darts_disjoint)
  exact ⟨fun a ha hm => List.disjoint_left.mp (hpq.2.2 _ ha _ (by simp)) hm hd,
    fun a ha hm => List.disjoint_left.mp ((List.pairwise_cons.mp hpq.2.1).1 _ ha) hd hm⟩

theorem peeledIndex_eq (hr : IsRegions h R) {p q : List (List T.Dart)}
    (hc : h.holes = p ++ c :: q) (hd : d ∈ c) : peeledIndex h d = p.length := by
  unfold peeledIndex
  rw [hc]
  exact findIdx_append_cons _ (fun a ha => by simpa using (hr.notMem_of_append hc hd).1 a ha)
    (by simpa using hd)

theorem peeledEvent_eq (hr : IsRegions h R) (hc : c ∈ h.holes) (hd : d ∈ c) :
    peeledEvent h d = event d (after d c) := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
  unfold peeledEvent
  rw [peeledIndex_eq hr hpq hd, hpq]
  simp

end Peeled

/-! ## The holes with their costs -/

/-- One step on the holes with their costs. -/
noncomputable def stepHoles {T : RootedMap} (d : T.Dart) (l : List (List T.Dart × ℝ)) :
    List (List T.Dart × ℝ) :=
  l.flatMap fun x => if d ∈ x.1 then
    (peelHole d (after d x.1)).map fun q => (q, x.2 + stepCost x.1.length q.length) else [x]

end PeelingD2

open PeelingD2

namespace PeelingAlgorithm

variable (A : PeelingAlgorithm) (T : Triangulation)

/-- The holes of `ℋ_n(T)`, in the same order, with their costs. -/
noncomputable def costHoles : ℕ → List (List T.Dart × ℝ)
  | 0 => [(T.boundary, 0)]
  | n + 1 =>
    match A.next T (A.explore T n) with
    | some d => stepHoles d (costHoles n)
    | none => costHoles n

/-- The costs of the holes of `ℋ_n(T)`, in the order of the holes. -/
noncomputable def costs (n : ℕ) : List ℝ := (A.costHoles T n).map Prod.snd

/-- The pairs (length, cost) of the holes of `ℋ_n(T)`, in the order of the holes. -/
noncomputable def costPairs (n : ℕ) : List (ℕ × ℝ) :=
  (A.costHoles T n).map fun x => (x.1.length, x.2)

end PeelingAlgorithm

namespace PeelingD2

variable {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ} {d : T.Dart}

theorem costHoles_succ_of_some (hn : A.next T (A.explore T n) = some d) :
    A.costHoles T (n + 1) = stepHoles d (A.costHoles T n) := by
  simp only [PeelingAlgorithm.costHoles, hn]

theorem costHoles_succ_of_none (hn : A.next T (A.explore T n) = none) :
    A.costHoles T (n + 1) = A.costHoles T n := by
  simp only [PeelingAlgorithm.costHoles, hn]

theorem costPairs_succ_of_none (hn : A.next T (A.explore T n) = none) :
    A.costPairs T (n + 1) = A.costPairs T n := by
  simp only [PeelingAlgorithm.costPairs, costHoles_succ_of_none hn]

private theorem map_fst_stepHoles {T : RootedMap} (d : T.Dart) (l : List (List T.Dart × ℝ)) :
    (stepHoles d l).map Prod.fst =
      (l.map Prod.fst).flatMap fun c => if d ∈ c then peelHole d (after d c) else [c] := by
  unfold stepHoles
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatMap_cons]
    congr 1
    split <;> simp [Function.comp_def]

/-- The costs are attached to the holes, in order. -/
theorem costHoles_map_fst (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.costHoles T n).map Prod.fst = (A.explore T n).holes := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none =>
      rw [costHoles_succ_of_none hn, ih]
      simp only [PeelingAlgorithm.explore, hn]
    | some d =>
      rw [costHoles_succ_of_some hn, map_fst_stepHoles, ih]
      simp only [PeelingAlgorithm.explore, hn]
      rfl

theorem costs_length (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.costs T n).length = (A.explore T n).holes.length := by
  rw [← costHoles_map_fst]
  simp [PeelingAlgorithm.costs]

/-- The first components of the pairs are the lengths of the holes. -/
theorem costPairs_map_fst (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.costPairs T n).map Prod.fst = (A.explore T n).holes.map List.length := by
  rw [← costHoles_map_fst]
  simp [PeelingAlgorithm.costPairs, Function.comp_def]

/-- The second components of the pairs are the costs. -/
theorem costPairs_map_snd (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.costPairs T n).map Prod.snd = A.costs T n := by
  simp [PeelingAlgorithm.costPairs, PeelingAlgorithm.costs, Function.comp_def]

theorem costPairs_zero (A : PeelingAlgorithm) (T : Triangulation) :
    A.costPairs T 0 = [(T.perimeter, 0)] := by
  simp [PeelingAlgorithm.costPairs, PeelingAlgorithm.costHoles, RootedMap.boundary]

theorem costs_zero (A : PeelingAlgorithm) (T : Triangulation) : A.costs T 0 = [0] := rfl

theorem mem_holes_of_mem_costHoles {x : List T.Dart × ℝ} (hx : x ∈ A.costHoles T n) :
    x.1 ∈ (A.explore T n).holes :=
  costHoles_map_fst A T n ▸ List.mem_map_of_mem hx

theorem exists_cost_of_mem_holes {c : List T.Dart} (hc : c ∈ (A.explore T n).holes) :
    ∃ y, (c, y) ∈ A.costHoles T n := by
  rw [← costHoles_map_fst] at hc
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.mp hc
  exact ⟨y, hy⟩

theorem mem_costs_of_mem_costHoles {x : List T.Dart × ℝ} (hx : x ∈ A.costHoles T n) :
    x.2 ∈ A.costs T n :=
  List.mem_map_of_mem hx

/-- The costs are nonnegative. -/
theorem costHoles_nonneg (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    ∀ x ∈ A.costHoles T n, 0 ≤ x.2 := by
  induction n with
  | zero =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact le_rfl
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => rwa [costHoles_succ_of_none hn]
    | some d =>
      rw [costHoles_succ_of_some hn]
      intro x hx
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
      split at hx
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
        exact add_nonneg (ih y hy) (stepCost_nonneg _ _)
      · exact List.mem_singleton.mp hx ▸ ih y hy

theorem costs_nonneg {y : ℝ} (hy : y ∈ A.costs T n) : 0 ≤ y := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact costHoles_nonneg A T n x hx

/-- The lengths are positive and the costs are nonnegative. -/
theorem costPairs_pos {x : ℕ × ℝ} (hx : x ∈ A.costPairs T n) : 1 ≤ x.1 ∧ 0 ≤ x.2 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  refine ⟨List.length_pos_iff.mpr ?_, costHoles_nonneg A T n z hz⟩
  exact (valid_of_reachable (explore_reachable A T n)).nonempty _ (mem_holes_of_mem_costHoles hz)

/-- **One step on the holes with their costs**: the peeled hole `c` is replaced in place, and the
other holes keep their costs. -/
theorem exists_costHoles_step (hR : ReachableRegions)
    (hn : A.next T (A.explore T n) = some d) :
    ∃ (p q : List (List T.Dart × ℝ)) (c : List T.Dart) (y : ℝ),
      A.costHoles T n = p ++ (c, y) :: q ∧ d ∈ c ∧
      A.costHoles T (n + 1) = p ++ ((peelHole d (after d c)).map fun r =>
        (r, y + stepCost c.length r.length)) ++ q ∧
      peeledIndex (A.explore T n) d = p.length ∧
      peeledEvent (A.explore T n) d = event d (after d c) := by
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ hn
  obtain ⟨y, hy⟩ := exists_cost_of_mem_holes hc
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hy
  have hh : (A.explore T n).holes = p.map Prod.fst ++ c :: q.map Prod.fst := by
    rw [← costHoles_map_fst, hpq, List.map_append, List.map_cons]
  obtain ⟨hp, hq⟩ := hr.notMem_of_append hh hd
  have keep (l : List (List T.Dart × ℝ)) (hl : ∀ a ∈ l.map Prod.fst, d ∉ a) :
      stepHoles d l = l := by
    unfold stepHoles
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ite_eq_right (hl _ (by simp)),
        ih fun a ha => hl a (by simpa using Or.inr (by simpa using ha))]
      rfl
  refine ⟨p, q, c, y, hpq, hd, ?_, ?_, peeledEvent_eq hr hc hd⟩
  · rw [costHoles_succ_of_some hn, hpq]
    have happ : stepHoles d (p ++ (c, y) :: q) =
        stepHoles d p ++ (stepHoles d [(c, y)] ++ stepHoles d q) := by
      simp [stepHoles]
    rw [happ, keep p hp, keep q hq]
    simp [stepHoles, hd]
  · rw [peeledIndex_eq hr hh hd, List.length_map]

/-- **The pairs (length, cost) after a step** are an explicit function of the pairs before the step,
of the index of the peeled hole and of the event. -/
theorem costs_succ (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d) :
    A.costPairs T (n + 1) = stepPairs (peeledIndex (A.explore T n) d)
      (peeledEvent (A.explore T n) d) (A.costPairs T n) := by
  obtain ⟨p, q, c, y, h₁, hd, h₂, h₃, h₄⟩ := exists_costHoles_step hR hn
  rw [h₃, h₄]
  unfold PeelingAlgorithm.costPairs
  rw [h₁, h₂]
  simp only [List.map_append, List.map_cons]
  have hl : p.length = (p.map fun x => (x.1.length, x.2)).length := List.length_map _ |>.symm
  rw [hl, stepPairs_append]
  congr 2
  unfold childPairs
  rw [← peelHole_lengths hd, List.map_map, List.map_map]
  rfl

/-- The pair of the peeled hole. -/
theorem exists_peeled_pair (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d) :
    ∃ (c : List T.Dart) (y : ℝ), c ∈ (A.explore T n).holes ∧ d ∈ c ∧ 0 ≤ y ∧
      (A.explore T n).holes[peeledIndex (A.explore T n) d]? = some c ∧
      (A.costPairs T n)[peeledIndex (A.explore T n) d]? = some (c.length, y) ∧
      peeledEvent (A.explore T n) d = event d (after d c) := by
  obtain ⟨p, q, c, y, h₁, hd, -, h₃, h₄⟩ := exists_costHoles_step hR hn
  have hm : (c, y) ∈ A.costHoles T n := by simp [h₁]
  refine ⟨c, y, mem_holes_of_mem_costHoles hm, hd, costHoles_nonneg A T n _ hm, ?_, ?_, h₄⟩
  · rw [h₃, ← costHoles_map_fst, h₁]
    simp
  · unfold PeelingAlgorithm.costPairs
    rw [h₃, h₁]
    simp

/-- **The pairs (length, cost) are determined by the state up to isomorphism.** Hence they are
adapted to the filtration of the exploration. -/
theorem costPairs_eq_of_same (hR : ReachableRegions) {U : Triangulation}
    (hs : (A.explore T n).Same (A.explore U n)) : A.costPairs T n = A.costPairs U n := by
  induction n with
  | zero =>
    have h := same_perimeters hs
    rw [← costPairs_map_fst, ← costPairs_map_fst, costPairs_zero, costPairs_zero] at h
    rw [costPairs_zero, costPairs_zero]
    simpa using h
  | succ n ih =>
    obtain ⟨f, hf, he⟩ := (explore_succ_same_iff hR A T U n).mp hs
    have ih := ih ⟨f, hf⟩
    rcases he with ⟨hx, hy⟩ | ⟨d, c, hx, hy, hc, hd, he⟩
    · rw [costPairs_succ_of_none hx, costPairs_succ_of_none hy, ih]
    · obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
      obtain ⟨R', hr'⟩ := hR U _ (explore_reachable A U n)
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
      have hpq' : (A.explore U n).holes = p.map (List.map (across f)) ++
          c.map (across f) :: q.map (List.map (across f)) := by
        rw [hf.holes, hpq, List.map_append, List.map_cons]
      rw [costs_succ hR hx, costs_succ hR hy, ih, peeledIndex_eq hr hpq hd,
        peeledIndex_eq hr' hpq' (List.mem_map_of_mem hd), List.length_map,
        peeledEvent_eq hr hc hd,
        peeledEvent_eq hr' (mapped_hole_mem hf hc) (List.mem_map_of_mem hd), he]

end PeelingD2
end PlanarMapsGrowthFragmentations
