/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.CostHeight

/-!
# Functionals of the costs along a peeling exploration

The one-step change of two functionals of the pairs (length, cost).

* `costSum G n T`, the sum of `G (length, cost)` over the holes: `costSum_succ_sub` is its one-step
  change, and `le_costSum` bounds it from below when a hole has a large cost.
* `costProd F n T`, the product of `F (length, cost)` over the holes: see `costProd_succ`. It is
  meant for `F (m, y)` the probability that all the costs stay below `a` in the exploration of a
  hole of length `m` and cost `y`. The variant `costProdBelow a F`, which is `0` once a cost has
  reached `a`, is at most the indicator that no cost has reached `a`
  (`costProdBelow_le_indicator`).

The sum counts all the holes of large cost, so it bounds the mean number of such holes and not only
the probability that there is one (`length_holes_mul_le_costSum`). The product gives the probability
of the maximum.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations

open WithHoles

namespace PeelingD2

/-! ## Functionals of a list of pairs -/

/-- The pairs which remain when the pair of index `i` is removed, and the children of this pair. -/
theorem stepPairs_perm (i : ℕ) (e : Event) {l : List (ℕ × ℝ)} {x : ℕ × ℝ} (hx : l[i]? = some x) :
    l.Perm (x :: l.eraseIdx i) ∧ (stepPairs i e l).Perm (childPairs x e ++ l.eraseIdx i) := by
  obtain ⟨hi, hx'⟩ := List.getElem?_eq_some_iff.mp hx
  have hl : l = l.take i ++ x :: l.drop (i + 1) := by
    rw [← hx', List.getElem_cons_drop, List.take_append_drop]
  have he : l.eraseIdx i = l.take i ++ l.drop (i + 1) := List.eraseIdx_eq_take_drop_succ l i
  constructor
  · rw [he]
    conv_lhs => rw [hl]
    exact List.perm_middle
  · rw [he, stepPairs, hx, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- One step for the sum of a function of the pairs. -/
theorem sum_stepPairs (G : ℕ → ℝ → ℝ) {i : ℕ} (e : Event) {l : List (ℕ × ℝ)} {m : ℕ} {y : ℝ}
    (hx : l[i]? = some (m, y)) :
    (l.map fun x => G x.1 x.2).sum =
        G m y + ((l.eraseIdx i).map fun x => G x.1 x.2).sum ∧
      ((stepPairs i e l).map fun x => G x.1 x.2).sum =
        ((childLengths m e).map fun k => G k (y + stepCost m k)).sum +
          ((l.eraseIdx i).map fun x => G x.1 x.2).sum := by
  obtain ⟨h₁, h₂⟩ := stepPairs_perm i e hx
  constructor
  · rw [(h₁.map _).sum_eq, List.map_cons, List.sum_cons]
  · rw [(h₂.map _).sum_eq, List.map_append, List.sum_append, childPairs, List.map_map]
    rfl

/-- One step for the product of a function of the pairs. -/
theorem prod_stepPairs (F : ℕ → ℝ → ℝ) {i : ℕ} (e : Event) {l : List (ℕ × ℝ)} {m : ℕ} {y : ℝ}
    (hx : l[i]? = some (m, y)) :
    (l.map fun x => F x.1 x.2).prod =
        F m y * ((l.eraseIdx i).map fun x => F x.1 x.2).prod ∧
      ((stepPairs i e l).map fun x => F x.1 x.2).prod =
        ((childLengths m e).map fun k => F k (y + stepCost m k)).prod *
          ((l.eraseIdx i).map fun x => F x.1 x.2).prod := by
  obtain ⟨h₁, h₂⟩ := stepPairs_perm i e hx
  constructor
  · rw [(h₁.map _).prod_eq, List.map_cons, List.prod_cons]
  · rw [(h₂.map _).prod_eq, List.map_append, List.prod_append, childPairs, List.map_map]
    rfl

end PeelingD2

open PeelingD2

/-! ## The two functionals -/

namespace PeelingAlgorithm

variable (A : PeelingAlgorithm)

/-- `∑ G (length, cost)` over the holes of `ℋ_n(T)`. -/
noncomputable def costSum (G : ℕ → ℝ → ℝ) (n : ℕ) (T : Triangulation) : ℝ :=
  ((A.costPairs T n).map fun x => G x.1 x.2).sum

/-- `∏ F (length, cost)` over the holes of `ℋ_n(T)`. -/
noncomputable def costProd (F : ℕ → ℝ → ℝ) (n : ℕ) (T : Triangulation) : ℝ :=
  ((A.costPairs T n).map fun x => F x.1 x.2).prod

/-- All the costs until step `n` are less than `a`. -/
def CostsBelow (a : ℝ) (n : ℕ) (T : Triangulation) : Prop :=
  ∀ i ≤ n, ∀ y ∈ A.costs T i, y < a

/-- The product `∏ F (length, cost)`, replaced by `0` once a cost has reached `a`. -/
noncomputable def costProdBelow (a : ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (T : Triangulation) : ℝ :=
  if A.CostsBelow a n T then A.costProd F n T else 0

end PeelingAlgorithm

namespace PeelingD2

variable {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ} {d : T.Dart} {m : ℕ} {a y : ℝ}
  {G F : ℕ → ℝ → ℝ}

theorem costSum_zero (A : PeelingAlgorithm) (G : ℕ → ℝ → ℝ) (T : Triangulation) :
    A.costSum G 0 T = G T.perimeter 0 := by
  simp [PeelingAlgorithm.costSum, costPairs_zero]

theorem costProd_zero (A : PeelingAlgorithm) (F : ℕ → ℝ → ℝ) (T : Triangulation) :
    A.costProd F 0 T = F T.perimeter 0 := by
  simp [PeelingAlgorithm.costProd, costPairs_zero]

/-! ## The sum -/

theorem costSum_succ_of_none (hn : A.next T (A.explore T n) = none) :
    A.costSum G (n + 1) T = A.costSum G n T := by
  simp only [PeelingAlgorithm.costSum, costPairs_succ_of_none hn]

/-- **The one-step change of the sum**: the term of the peeled hole, of length `m` and cost `y`, is
replaced by those of its children. See `exists_peeled_pair` for the pair `(m, y)`. -/
theorem costSum_succ_sub (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d)
    (hx : (A.costPairs T n)[peeledIndex (A.explore T n) d]? = some (m, y)) :
    A.costSum G (n + 1) T - A.costSum G n T =
      ((childLengths m (peeledEvent (A.explore T n) d)).map fun k =>
        G k (y + stepCost m k)).sum - G m y := by
  have h := sum_stepPairs G (peeledEvent (A.explore T n) d) hx
  unfold PeelingAlgorithm.costSum
  rw [costs_succ hR hn, h.1, h.2]
  ring

/-- If `G ≥ 0`, the sum is at least each of its terms. -/
theorem le_costSum_of_mem (hG : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ G k z) {x : ℕ × ℝ}
    (hx : x ∈ A.costPairs T n) : G x.1 x.2 ≤ A.costSum G n T := by
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem (f := fun x : ℕ × ℝ => G x.1 x.2) hx)
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  exact hG _ (costPairs_pos hw).1 _ (costPairs_pos hw).2

/-- A cost belongs to a pair. -/
theorem exists_pair_of_mem_costs (hy : y ∈ A.costs T n) : ∃ k, (k, y) ∈ A.costPairs T n := by
  rw [← costPairs_map_snd] at hy
  obtain ⟨⟨k, _⟩, hx, rfl⟩ := List.mem_map.mp hy
  exact ⟨k, hx⟩

/-- **A hole of cost at least `a` makes the sum large**: if `G ≥ 0` is nondecreasing in the cost and
`B ≤ G k a` for every `k ≥ 1`, then `B ≤ costSum`. -/
theorem le_costSum (hG : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ G k z)
    (hmono : ∀ k, 1 ≤ k → MonotoneOn (G k) (Set.Ici 0)) (ha : 0 ≤ a) {B : ℝ}
    (hB : ∀ k, 1 ≤ k → B ≤ G k a) (hy : y ∈ A.costs T n) (hay : a ≤ y) :
    B ≤ A.costSum G n T := by
  obtain ⟨k, hk⟩ := exists_pair_of_mem_costs hy
  have hk1 := (costPairs_pos hk).1
  exact (hB k hk1).trans ((hmono k hk1 ha (ha.trans hay) hay).trans (le_costSum_of_mem hG hk))

/-- The same bound with the infimum of `G k a` over `k ≥ 1`. -/
theorem iInf_le_costSum (hG : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ G k z)
    (hmono : ∀ k, 1 ≤ k → MonotoneOn (G k) (Set.Ici 0)) (ha : 0 ≤ a)
    (hy : y ∈ A.costs T n) (hay : a ≤ y) : ⨅ k : ℕ, G (k + 1) a ≤ A.costSum G n T := by
  refine le_costSum hG hmono ha (fun k hk => ?_) hy hay
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact hG _ (Nat.le_add_left 1 i) _ ha⟩ j

/-- The sum counts the holes: if all the costs are at least `a`, for instance at the time `θ_r` with
`a = r`, it is at least `B` times the number of holes. -/
theorem length_holes_mul_le_costSum (hmono : ∀ k, 1 ≤ k → MonotoneOn (G k) (Set.Ici 0))
    (ha : 0 ≤ a) {B : ℝ} (hB : ∀ k, 1 ≤ k → B ≤ G k a) (hall : ∀ y ∈ A.costs T n, a ≤ y) :
    (A.explore T n).holes.length * B ≤ A.costSum G n T := by
  have hl : ((A.costPairs T n).map fun x => G x.1 x.2).length =
      (A.explore T n).holes.length := by
    rw [List.length_map, ← costs_length A, ← costPairs_map_snd, List.length_map]
  have h := List.length_nsmul_le_sum ((A.costPairs T n).map fun x => G x.1 x.2) B ?_
  · rwa [hl, nsmul_eq_mul] at h
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hp := costPairs_pos hx
    have hax : a ≤ x.2 := hall _ (costPairs_map_snd A T n ▸ List.mem_map_of_mem hx)
    exact (hB _ hp.1).trans (hmono _ hp.1 ha hp.2 hax)

/-- If the maximal height is at least `1 + a`, then the sum is at least `B` at some time. -/
theorem exists_le_costSum_of_height (hR : ReachableRegions) (hA : A.IsLayers)
    (hG : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ G k z)
    (hmono : ∀ k, 1 ≤ k → MonotoneOn (G k) (Set.Ici 0)) (ha : 0 ≤ a) {B : ℝ}
    (hB : ∀ k, 1 ≤ k → B ≤ G k a) (hT : 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)) :
    ∃ n, B ≤ A.costSum G n T := by
  obtain ⟨n, y, hy, hay⟩ := exists_cost_of_le_iSup_height hR hA hT
  exact ⟨n, le_costSum hG hmono ha hB hy hay⟩

/-! ## The product -/

theorem costProd_succ_of_none (hn : A.next T (A.explore T n) = none) :
    A.costProd F (n + 1) T = A.costProd F n T := by
  simp only [PeelingAlgorithm.costProd, costPairs_succ_of_none hn]

/-- **The one-step change of the product**: the factor of the peeled hole, of length `m` and cost
`y`, is replaced by those of its children. The other factor is the same before and after the step,
and does not depend on the event. -/
theorem costProd_succ (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d)
    (hx : (A.costPairs T n)[peeledIndex (A.explore T n) d]? = some (m, y)) :
    let rest := (((A.costPairs T n).eraseIdx (peeledIndex (A.explore T n) d)).map fun x =>
      F x.1 x.2).prod
    A.costProd F n T = F m y * rest ∧
      A.costProd F (n + 1) T =
        ((childLengths m (peeledEvent (A.explore T n) d)).map fun k =>
          F k (y + stepCost m k)).prod * rest := by
  have h := prod_stepPairs F (peeledEvent (A.explore T n) d) hx
  refine ⟨h.1, ?_⟩
  unfold PeelingAlgorithm.costProd
  rw [costs_succ hR hn]
  exact h.2

theorem costProd_nonneg (hF : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ F k z) : 0 ≤ A.costProd F n T := by
  refine List.prod_nonneg fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact hF _ (costPairs_pos hx).1 _ (costPairs_pos hx).2

private theorem prod_le_one_of {l : List ℝ} (h0 : ∀ z ∈ l, 0 ≤ z) (h1 : ∀ z ∈ l, z ≤ 1) :
    l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.prod_cons]
    have h2 := ih (fun w hw => h0 w (List.mem_cons_of_mem _ hw)) fun w hw =>
      h1 w (List.mem_cons_of_mem _ hw)
    exact (mul_le_of_le_one_right (h0 z List.mem_cons_self) h2).trans (h1 z List.mem_cons_self)

theorem costProd_le_one (hF : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ F k z)
    (hF1 : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → F k z ≤ 1) : A.costProd F n T ≤ 1 := by
  apply prod_le_one_of <;> intro z hz <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  · exact hF _ (costPairs_pos hx).1 _ (costPairs_pos hx).2
  · exact hF1 _ (costPairs_pos hx).1 _ (costPairs_pos hx).2

/-- The product vanishes if a hole has cost at least `a` and `F` vanishes from `a` on. -/
theorem costProd_eq_zero (hF : ∀ k, 1 ≤ k → ∀ z, a ≤ z → F k z = 0) (hy : y ∈ A.costs T n)
    (hay : a ≤ y) : A.costProd F n T = 0 := by
  obtain ⟨k, hk⟩ := exists_pair_of_mem_costs hy
  exact List.prod_eq_zero (List.mem_map.mpr ⟨(k, y), hk, hF k (costPairs_pos hk).1 y hay⟩)

/-- **The stopped product at the next step**: the event that no cost has reached `a` is needed until
step `n` only, so it is determined by the state at step `n`. -/
theorem costProdBelow_succ (hF : ∀ k, 1 ≤ k → ∀ z, a ≤ z → F k z = 0) :
    A.costProdBelow a F (n + 1) T =
      if A.CostsBelow a n T then A.costProd F (n + 1) T else 0 := by
  unfold PeelingAlgorithm.costProdBelow
  by_cases h : A.CostsBelow a n T
  · rw [ite_eq_left h]
    by_cases h' : A.CostsBelow a (n + 1) T
    · rw [ite_eq_left h']
    · rw [ite_eq_right h']
      unfold PeelingAlgorithm.CostsBelow at h'
      push Not at h'
      obtain ⟨i, hi, y, hy, hay⟩ := h'
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact absurd (h i hi y hy) (not_lt.mpr hay)
      · exact (costProd_eq_zero hF hy hay).symm
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun i hi => h' i (hi.trans (Nat.le_succ n))]

theorem costProdBelow_zero (hF : ∀ k, 1 ≤ k → ∀ z, a ≤ z → F k z = 0) :
    A.costProdBelow a F 0 T = F T.perimeter 0 := by
  unfold PeelingAlgorithm.costProdBelow
  rw [costProd_zero]
  split
  · rfl
  · rename_i h
    refine (hF _ T.perimeter_pos 0 ?_).symm
    by_contra ha
    refine h fun i hi y hy => ?_
    obtain rfl := Nat.le_zero.mp hi
    rw [costs_zero, List.mem_singleton] at hy
    exact hy ▸ not_le.mp ha

/-- **The stopped product is at most the indicator that no cost has reached `a`.** -/
theorem costProdBelow_le_indicator (hF : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → 0 ≤ F k z)
    (hF1 : ∀ k, 1 ≤ k → ∀ z, 0 ≤ z → F k z ≤ 1) :
    A.costProdBelow a F n T ≤ if A.CostsBelow a n T then 1 else 0 := by
  unfold PeelingAlgorithm.costProdBelow
  split
  · exact costProd_le_one hF hF1
  · exact le_rfl

/-- If the maximal height is at least `1 + a`, then the costs do not stay below `a`. -/
theorem exists_not_costsBelow_of_height (hR : ReachableRegions) (hA : A.IsLayers)
    (hT : 1 + a ≤ ((⨆ x, T.height x : ℕ) : ℝ)) : ∃ n, ¬ A.CostsBelow a n T := by
  obtain ⟨n, y, hy, hay⟩ := exists_cost_of_le_iSup_height hR hA hT
  exact ⟨n, fun h => absurd (h n le_rfl y hy) (not_lt.mpr hay)⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
