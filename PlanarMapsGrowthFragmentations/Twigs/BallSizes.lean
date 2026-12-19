/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Contraction
public import PlanarMapsGrowthFragmentations.Twigs.Activation

/-!
# The perimeters of the cycles of the balls

If the exploration ends, the cycles of `B_r(T)` are in bijection with the left-twigs `u` such that
`sizeAtHeight T u r ≠ 0`, and the perimeters correspond (`bijOn_ballCycles`). Hence the ranked
sequence of the perimeters is that of the family `sizeAtHeight T u r` (`ranked_ballCycles_eq`), in
the form used in Theorem 1. We also compare `relativeSize` and `sizeAtHeight`.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

variable {A : PeelingAlgorithm} {T : Triangulation} {n k r : ℕ} {u : List ℕ} {j : ℕ}

/-! ## The cycles of the ball and the left-twigs -/

theorem ncard_darts {T : RootedMap} {c : List T.Dart} (hc : c.Nodup) :
    {d | d ∈ c}.ncard = c.length := by
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc]

/-- The set of the darts of the cycle of `B_r(T)` which belongs to the left-twig `u`. -/
noncomputable def ballCycleOf (A : PeelingAlgorithm) (T : Triangulation) (r : ℕ) (u : List ℕ) :
    Set T.Dart := {d | d ∈ cycleAt A T u ((A.theta r T).untopD 0)}

/-- **The cycles of the ball are the cycles of the left-twigs.** If the exploration ends, the cycles
of `B_r(T)` are in bijection with the words `u` such that `sizeAtHeight T u r ≠ 0`. -/
theorem bijOn_ballCycles (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) (r : ℕ) :
    Set.BijOn (ballCycleOf A T r) {u | A.sizeAtHeight T u r ≠ 0} (T.ballCycles r) := by
  obtain ⟨n, hn, hb, -⟩ := theta_spec hR hA T r
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  have he (u : List ℕ) : ballCycleOf A T r u = {d | d ∈ cycleAt A T u n} := by
    rw [ballCycleOf, hn]
    rfl
  have hs : {u | A.sizeAtHeight T u r ≠ 0} = {u | cycleAt A T u n ≠ []} := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sizeAtHeight_eq_length hR hA hn, ne_eq,
      List.length_eq_zero_iff]
  have hc := bijOn_cycleAt hR hE n
  rw [hs, ← hb.holes_eq hr (valid_of_reachable (explore_reachable A T n))]
  refine ⟨fun u hu => ?_, fun u hu v _ h => ?_, fun s hs => ?_⟩
  · rw [he]
    exact List.mem_map.mpr ⟨_, hc.mapsTo hu, rfl⟩
  · rw [he, he] at h
    by_contra huv
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hu
    exact List.disjoint_left.mp (cycleAt_disjoint hR A T n huv) hd ((Set.ext_iff.mp h d).mp hd)
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hs
    obtain ⟨u, hu, rfl⟩ := hc.surjOn hc'
    exact ⟨u, hu, he u⟩

/-- The perimeter of the cycle of `B_r(T)` which belongs to the left-twig `u`. -/
theorem ncard_ballCycleOf (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) (r : ℕ)
    (u : List ℕ) : (ballCycleOf A T r u).ncard = A.sizeAtHeight T u r := by
  obtain ⟨n, hn, -⟩ := theta_spec hR hA T r
  rw [sizeAtHeight_eq_length hR hA hn, ballCycleOf, hn]
  change {d | d ∈ cycleAt A T u n}.ncard = _
  apply ncard_darts
  by_cases h : cycleAt A T u n = []
  · rw [h]
    exact List.nodup_nil
  · obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
    exact (hr.simple _ (cycleAt_mem_holes h)).nodup

/-- **The perimeters of the cycles of `B_r(T)`, as a multiset**, are the nonzero values of
`sizeAtHeight T u r`, with `u` over all words. There are finitely many. -/
theorem multiset_ballCycles (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) (r : ℕ) :
    ∃ (W : Finset (List ℕ)) (S : Finset (Set T.Dart)),
      (∀ u, u ∈ W ↔ A.sizeAtHeight T u r ≠ 0) ∧ (∀ c, c ∈ S ↔ c ∈ T.ballCycles r) ∧
      S.val.map Set.ncard = W.val.map fun u => A.sizeAtHeight T u r := by
  have hb := bijOn_ballCycles hR hA hE r
  have hf : {u | A.sizeAtHeight T u r ≠ 0}.Finite := by
    obtain ⟨n, hn, -⟩ := theta_spec hR hA T r
    obtain ⟨W, hW, -⟩ := holes_eq_map_cycleAt hR hE n
    refine W.finite_toSet.subset fun u hu => (hW u).mpr fun h => hu ?_
    rw [sizeAtHeight_eq_length hR hA hn, h, List.length_nil]
  refine ⟨hf.toFinset, hf.toFinset.image (ballCycleOf A T r), fun u => by simp, fun c => ?_, ?_⟩
  · rw [← hb.image_eq]
    simp
  · rw [Finset.image_val_of_injOn (by simpa using hb.injOn), Multiset.map_map]
    exact Multiset.map_congr rfl fun u _ => ncard_ballCycleOf hR hA T r u

/-- A bijection between the indices of the positive terms of two families preserves the ranking. -/
theorem ranked_eq_of_bijOn {I J : Type*} {s : Set I} {t : Set J} {f : I → J}
    (hf : Set.BijOn f s t) (x : I → ℝ) (y : J → ℝ) (hx : ∀ i ∉ s, x i ≤ 0)
    (hxy : ∀ i ∈ s, y (f i) = x i) : ranked (fun c : t => y c) = ranked x := by
  apply NodeB2.ranked_congr
  intro a ha
  rw [← Subtype.val_injective.encard_image]
  have hb : Set.BijOn f {i | a < x i} (Subtype.val '' {c : t | a < y c}) := by
    have hs {i} (hi : a < x i) : i ∈ s := by
      by_contra h
      exact absurd (hx i h) (not_le.mpr (ha.trans hi))
    refine ⟨fun i hi => ?_, hf.injOn.mono fun i hi => hs hi, ?_⟩
    · refine ⟨⟨f i, hf.mapsTo (hs hi)⟩, ?_, rfl⟩
      change a < y (f i)
      rw [hxy i (hs hi)]
      exact hi
    · rintro _ ⟨⟨c, hc⟩, hac, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hf.surjOn hc
      exact ⟨i, show a < x i from hxy i hi ▸ hac, rfl⟩
  rw [← hb.image_eq, hb.injOn.encard_image]

/-- **The ranked perimeters of the cycles at height `r`**, for any function `φ` of the perimeter
with `φ 0 = 0`. -/
theorem ranked_ballCycles_eq_of (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) (r : ℕ)
    {φ : ℕ → ℝ} (hφ : φ 0 = 0) :
    ranked (fun c : T.ballCycles r => φ c.1.ncard) =
      ranked fun u : List ℕ => φ (A.sizeAtHeight T u r) := by
  refine ranked_eq_of_bijOn (bijOn_ballCycles hR hA hE r)
    (fun u => φ (A.sizeAtHeight T u r)) (fun c => φ c.ncard) (fun u hu => ?_) fun u _ => ?_
  · rw [show A.sizeAtHeight T u r = 0 from not_not.mp hu, hφ]
  · rw [ncard_ballCycleOf hR hA]

/-- **The ranked perimeters of the cycles at height `r`, divided by `p`**, as in Theorem 1. -/
theorem ranked_ballCycles_eq (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) (p : ℝ)
    (r : ℕ) : ranked (fun c : T.ballCycles r => (c.1.ncard : ℝ) / p) =
      ranked fun u : List ℕ => (A.sizeAtHeight T u r : ℝ) / p :=
  ranked_ballCycles_eq_of hR hA hE r (φ := fun m => (m : ℝ) / p) (by simp)

/-- The ranked perimeters of the cycles at height `r`. -/
theorem ranked_ballCycles (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) (r : ℕ) :
    ranked (fun c : T.ballCycles r => (c.1.ncard : ℝ)) =
      ranked fun u : List ℕ => (A.sizeAtHeight T u r : ℝ) :=
  ranked_ballCycles_eq_of hR hA hE r (φ := fun m => (m : ℝ)) (by simp)

/-! ## Comparison with `relativeSize` -/

/-- **The locally largest cycle at height `r`**: `sizeAtHeight T [] r = relativeSize T [] r`, the
perimeter of the first locally largest cycle of minimal height at least `r`. -/
theorem relativeSize_nil (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) (r : ℕ) :
    A.relativeSize T [] r = A.sizeAtHeight T [] r := by
  rw [sizeAtHeight_nil hR hA, PeelingAlgorithm.relativeSize, ← length_firstCycle,
    ← length_firstCycle]
  congr 1
  refine firstCycle_congr fun k => ?_
  have h := minOn_cycle_eq_of_flat (A := A) (T := T) (u := []) hR (simpleCycle_boundary T).nonempty
    (a := 0) (fun e he => height_boundary T.perimeter_pos he) k
  rw [h, Nat.cast_zero, zero_add]

/-- The relative size and the size at height `a + r`, if all the vertices of the first cycle of `u`
have height `a` and `r ≥ 1`. -/
theorem relativeSize_eq_of_flat (hR : ReachableRegions) (hA : A.IsLayers) {a : ℕ}
    (hne : A.cycle T u 0 ≠ []) (ha : ∀ e ∈ A.cycle T u 0, T.height (T.origin e) = a)
    (hr : 1 ≤ r) : A.relativeSize T u r = A.sizeAtHeight T u (a + r) := by
  have hm : minOn T.toRootedMap (A.cycle T u 0) = a := by
    obtain ⟨e, he, h, -⟩ := exists_lowest hne
    rw [h, ha e he]
  have hu : Activated A T (a + r) u := by
    cases u with
    | nil => trivial
    | cons j u =>
      obtain ⟨k, hk⟩ := exists_bornAt (A := A) (T := T) (u := u) (j := j) fun h =>
        hne (cycle_of_twig_none ((twig_zero A T _).trans h))
      exact ⟨k, hk, (hk.minOn_le hR hA).1.trans_lt (by rw [hm]; exact_mod_cast (by omega))⟩
  rw [sizeAtHeight_eq hR hA, ite_eq_left hu, PeelingAlgorithm.relativeSize, ← length_firstCycle,
    ← length_firstCycle]
  congr 1
  refine firstCycle_congr fun k => ?_
  rw [minOn_cycle_eq_of_flat hR hne ha k, Nat.cast_add,
    ENat.add_le_add_iff_left (ENat.natCast_ne_top a)]

/-- The index of the first cycle of `u` at distance at least `r` from its first cycle:
`relativeSize T u r` is the perimeter of this cycle. -/
noncomputable def relativeIndex (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) (r : ℕ) :
    ℕ := sInf {k | (r : ℕ∞) ≤ T.cycleDist (A.cycle T u k) (A.cycle T u 0)}

/-- The index of the first cycle of `u` of minimal height at least `r`: `sizeAtHeight T u r` is the
perimeter of this cycle if `u` is activated. -/
noncomputable def heightIndex (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) (r : ℕ) : ℕ :=
  sInf {k | (r : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T u k)}

theorem firstLength_eq_sInf {P : List T.Dart → Prop} (h : ∃ k, P (A.cycle T u k)) :
    A.firstLength T u P = (A.cycle T u (sInf {k | P (A.cycle T u k)})).length := by
  rw [← length_firstCycle, firstCycle_eq (Nat.sInf_mem (s := {k | P (A.cycle T u k)}) h)
    fun i hi => Nat.notMem_of_lt_sInf hi]

theorem exists_cycle_eq_nil (hE : Ends A T) (u : List ℕ) : ∃ k, A.cycle T u k = [] := by
  obtain ⟨N, hN⟩ := hE
  exact ⟨N, cycle_eq_nil_of_ends hN u le_rfl⟩

theorem relativeSize_eq_index (hE : Ends A T) (u : List ℕ) (r : ℕ) :
    A.relativeSize T u r = (A.cycle T u (relativeIndex A T u r)).length := by
  obtain ⟨k, hk⟩ := exists_cycle_eq_nil hE u
  exact firstLength_eq_sInf (P := fun c => (r : ℕ∞) ≤ T.cycleDist c (A.cycle T u 0))
    ⟨k, by simp [hk]⟩

theorem sizeAtHeight_eq_index (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T)
    (hu : Activated A T r u) :
    A.sizeAtHeight T u r = (A.cycle T u (heightIndex A T u r)).length := by
  obtain ⟨k, hk⟩ := exists_cycle_eq_nil hE u
  rw [sizeAtHeight_eq hR hA, ite_eq_left hu]
  exact firstLength_eq_sInf (P := fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c) ⟨k, by simp [hk]⟩

/-- **The relative heights and the heights.** Let `a` be the minimal height of the first cycle of
`u`. The index of the first cycle at distance at least `r` from the first one is between the indices
of the first cycles of minimal height at least `a + r` and at least `a + r + 1`. -/
theorem relativeIndex_bounds (hR : ReachableRegions) (hA : A.IsLayers) (hE : Ends A T) {a : ℕ}
    (ha : minOn T.toRootedMap (A.cycle T u 0) = a) (r : ℕ) :
    heightIndex A T u (a + r) ≤ relativeIndex A T u r ∧
      relativeIndex A T u r ≤ heightIndex A T u (a + r + 1) := by
  obtain ⟨N, hN⟩ := exists_cycle_eq_nil hE u
  have hc := fun k => minOn_cycle_compare hR hA T u k
  rw [ha] at hc
  constructor
  · have h : (r : ℕ∞) ≤ T.cycleDist (A.cycle T u (relativeIndex A T u r)) (A.cycle T u 0) :=
      Nat.sInf_mem (s := {k | (r : ℕ∞) ≤ T.cycleDist (A.cycle T u k) (A.cycle T u 0)})
        ⟨N, by simp [hN]⟩
    refine Nat.sInf_le ?_
    rw [Set.mem_ofPred_eq, Nat.cast_add]
    exact (add_le_add_right h _).trans (hc _).1
  · have h : ((a + r + 1 : ℕ) : ℕ∞) ≤
        minOn T.toRootedMap (A.cycle T u (heightIndex A T u (a + r + 1))) :=
      Nat.sInf_mem (s := {k | ((a + r + 1 : ℕ) : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T u k)})
        ⟨N, by simp [hN]⟩
    refine Nat.sInf_le ?_
    have h' := h.trans (hc _).2
    push_cast at h'
    rw [ENat.add_le_add_iff_right ENat.one_ne_top,
      ENat.add_le_add_iff_left (ENat.natCast_ne_top a)] at h'
    exact h'

end Twigs
end PlanarMapsGrowthFragmentations
