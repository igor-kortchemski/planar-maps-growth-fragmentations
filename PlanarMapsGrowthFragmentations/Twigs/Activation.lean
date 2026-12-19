/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Ball
public import PlanarMapsGrowthFragmentations.Twigs.Distances

/-!
# The activation rule

A peeling by layers performs before `θ_r` exactly the steps which peel a cycle of minimal height
less than `r`. So at the time `θ_r` the left-twig `u` is at its first cycle of minimal height at
least `r`, if `u = []` or if the cycle of the mother which splits at the birth of `u` has minimal
height less than `r` (`Activated`); otherwise `u` is not born yet. The length of this cycle is
`sizeAtHeight T u r` (`sizeAtHeight_eq`). Nothing is assumed on `T` in this file.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

variable {A : PeelingAlgorithm} {T : Triangulation} {x y z : ℕ × List T.Dart} {m n k l r : ℕ}
  {u : List ℕ} {j : ℕ} {c q : List T.Dart} {d : T.Dart}

/-! ## The steps before and after `θ_r` -/

/-- The time `θ_r` is an integer `n`, the state at this time is that of the ball, and before it a
hole has a vertex below height `r`. -/
theorem theta_spec (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) (r : ℕ) :
    ∃ n : ℕ, A.theta r T = n ∧ BallState r (A.explore T n) ∧
      ∀ m < n, ¬ ∀ c ∈ (A.explore T m).holes, ∀ e ∈ c, r ≤ T.height (T.origin e) := by
  obtain ⟨n, hn, -, hb⟩ := ballState_theta hR hA T r
  obtain ⟨N, hN, -, hmin⟩ := firstTime_spec (exists_holes_above hR hA T r)
  have h : n = N := WithTop.coe_injective (hn.symm.trans hN)
  exact ⟨n, hn, hb, h ▸ hmin⟩

/-- A hole after a step is an old hole, or a child of an old hole. -/
theorem hole_succ_cases (hq : q ∈ (A.explore T (n + 1)).holes) :
    q ∈ (A.explore T n).holes ∨
      ∃ c ∈ (A.explore T n).holes, ((n + 1, q) : ℕ × List T.Dart) ∈ A.children T (n, c) := by
  cases hn : A.next T (A.explore T n) with
  | none => exact Or.inl (by rwa [explore_succ_none hn] at hq)
  | some d =>
    rw [explore_succ_some hn] at hq
    rcases mem_holes_peel_cases hq with ⟨hq, -⟩ | ⟨c, hc, hd, hq⟩
    · exact Or.inl hq
    · refine Or.inr ⟨c, hc, ?_⟩
      rw [children_of_peel (x := (n, c)) (aliveAt_self A _) hd hn]
      exact List.mem_map_of_mem (mem_newCycles.mpr hq)

/-- If all the holes are at height at least `r`, this remains true. -/
theorem le_minOn_of_le (hR : ReachableRegions) (hA : A.IsLayers)
    (hb : ∀ c ∈ (A.explore T n).holes, (r : ℕ∞) ≤ minOn T.toRootedMap c) (hnm : n ≤ m) :
    ∀ c ∈ (A.explore T m).holes, (r : ℕ∞) ≤ minOn T.toRootedMap c := by
  induction m, hnm using Nat.le_induction with
  | base => exact hb
  | succ m _ ih =>
    intro q hq
    rcases hole_succ_cases hq with hq | ⟨c, hc, hq⟩
    · exact ih q hq
    · exact (ih c hc).trans (minOn_child hR hA (x := (m, c)) hc hq).1

/-- **The steps before `θ_r`** are those which peel a cycle of minimal height less than `r`. -/
theorem peel_before_theta_iff (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hc : c ∈ (A.explore T m).holes) (hd : d ∈ c) (hm : A.next T (A.explore T m) = some d) :
    m < n ↔ minOn T.toRootedMap c < r := by
  obtain ⟨N, hN, hb, hmin⟩ := theta_spec hR hA T r
  obtain rfl : n = N := WithTop.coe_injective (hn.symm.trans hN)
  constructor
  · intro hlt
    obtain ⟨e, he, hlt'⟩ := IsLayers.next_of_lt hR hA (hmin m hlt)
    obtain rfl := Option.some.inj (hm.symm.trans he)
    exact (minOn_le hd).trans_lt (by exact_mod_cast hlt')
  · intro hlt
    by_contra hnm
    exact not_le.mpr hlt (le_minOn_of_le hR hA
      (fun q hq => natCast_le_minOn_iff.mpr (hb.above q hq)) (not_lt.mp hnm) c hc)

/-- **A peeling by layers peels every cycle**, even if `T` is infinite. So a cycle is never its own
child. -/
theorem peeled_of_isLayers (hR : ReachableRegions) (hA : A.IsLayers) (hx : Recorded A x) :
    ∃ m, PeeledAt A x m := by
  by_contra hp
  obtain ⟨d, hd, hmin, -⟩ := exists_lowest hx.ne_nil
  obtain ⟨n, -, hb, -⟩ := theta_spec hR hA T (T.height (T.origin d) + 1)
  have hc := AliveAt.mem_holes (n := max n x.1)
    ⟨le_max_right _ _, fun m _ => not_exists.mp hp m⟩ hx
  have h := le_minOn_of_le hR hA (fun q hq => natCast_le_minOn_iff.mpr (hb.above q hq))
    (le_max_left n x.1) _ hc
  rw [hmin] at h
  exact absurd (Nat.cast_le.mp h) (by omega)

/-- For a peeling by layers, the cycles of a left-twig are recorded at strictly increasing times. -/
theorem twig_time_strict (hR : ReachableRegions) (hA : A.IsLayers) (hy : twig A T u k = some y)
    (hz : twig A T u l = some z) (hkl : k < l) : y.1 < z.1 :=
  twig_time_lt hy hz hkl (peeled_of_isLayers hR hA (twig_recorded hy))

/-- A cycle alive at the time `θ_r` is at height at least `r`. -/
theorem le_minOn_of_alive (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hy : Recorded A y) (ha : AliveAt A y n) : (r : ℕ∞) ≤ minOn T.toRootedMap y.2 := by
  obtain ⟨N, hN, hb, -⟩ := theta_spec hR hA T r
  obtain rfl : n = N := WithTop.coe_injective (hn.symm.trans hN)
  exact natCast_le_minOn_iff.mpr (hb.above _ (ha.mem_holes hy))

/-- A cycle recorded before `θ_r` and at height at least `r` is alive at the time `θ_r`. -/
theorem alive_of_le_minOn (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hy : Recorded A y) (ht : y.1 ≤ n) (hr : (r : ℕ∞) ≤ minOn T.toRootedMap y.2) :
    AliveAt A y n := by
  refine ⟨ht, fun i hi hp => ?_⟩
  obtain ⟨m, ha, d, hd, hm⟩ := exists_first_peel ⟨i, hp⟩
  have hmi : m ≤ i := not_lt.mp fun hlt => ha.2 i hlt hp
  exact not_lt.mpr hr
    ((peel_before_theta_iff hR hA hn (ha.mem_holes hy) hd hm).mp (hmi.trans_lt hi))

/-- The children of a peeled cycle `x` are recorded at time `θ_r` or before if and only if the
minimal height of `x` is less than `r`. In particular the two children of a split have the same
activation height. -/
theorem child_time_le_theta_iff (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hx : Recorded A x) (hp : ∃ m, PeeledAt A x m) (hy : y ∈ A.children T x) :
    y.1 ≤ n ↔ minOn T.toRootedMap x.2 < r := by
  rcases mem_children_cases hy with ⟨m, d, hd, ha, hm, ht, -⟩ | ⟨h, -⟩
  · rw [← peel_before_theta_iff hR hA hn (ha.mem_holes hx) hd hm, ht, Nat.succ_le_iff]
  · exact (not_exists.mpr h hp).elim

/-! ## The rule -/

/-- The first cycle of the left-twig `u` with the property `P`; `[]` if there is none. -/
noncomputable def firstCycle (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ)
    (P : List T.Dart → Prop) : List T.Dart :=
  if h : ∃ k, P (A.cycle T u k) then A.cycle T u (Nat.find h) else []

theorem length_firstCycle (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ)
    (P : List T.Dart → Prop) : (firstCycle A T u P).length = A.firstLength T u P := by
  unfold firstCycle PeelingAlgorithm.firstLength
  split <;> rfl

theorem firstCycle_eq {P : List T.Dart → Prop} (hk : P (A.cycle T u k))
    (hm : ∀ i < k, ¬ P (A.cycle T u i)) : firstCycle A T u P = A.cycle T u k := by
  have h : ∃ k, P (A.cycle T u k) := ⟨k, hk⟩
  rw [firstCycle, dite_eq_left h, (Nat.find_eq_iff h).mpr ⟨hk, hm⟩]

theorem firstCycle_congr {P Q : List T.Dart → Prop}
    (h : ∀ k, P (A.cycle T u k) ↔ Q (A.cycle T u k)) :
    firstCycle A T u P = firstCycle A T u Q := by
  by_cases hP : ∃ k, P (A.cycle T u k)
  · have h₁ := Nat.find_spec hP
    have h₂ := fun i (hi : i < Nat.find hP) => Nat.find_min hP hi
    rw [firstCycle_eq h₁ h₂, firstCycle_eq ((h _).mp h₁) fun i hi hq => h₂ i hi ((h i).mpr hq)]
  · have hQ : ¬ ∃ k, Q (A.cycle T u k) := fun ⟨k, hk⟩ => hP ⟨k, (h k).mpr hk⟩
    rw [firstCycle, firstCycle, dite_eq_right hP, dite_eq_right hQ]

/-- The left-twig `u` is born at height `r` or below: `u = []`, or `u` is born at the split of a
cycle of its mother of minimal height less than `r`. The mother is then born as well. -/
def Activated (A : PeelingAlgorithm) (T : Triangulation) (r : ℕ) : List ℕ → Prop
  | [] => True
  | j :: u => ∃ k, BornAt A T u j k ∧ minOn T.toRootedMap (A.cycle T u k) < r

/-- The first cycle of `u` is recorded at time `θ_r` or before if and only if `u` is activated. -/
theorem start_time_le_theta_iff (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hx : A.twigStart T u = some x) : x.1 ≤ n ↔ Activated A T r u := by
  cases u with
  | nil =>
    obtain rfl := Option.some.inj hx
    exact ⟨fun _ => trivial, fun _ => Nat.zero_le n⟩
  | cons j u =>
    constructor
    · intro ht
      obtain ⟨k, z, hz, hzy⟩ := exists_mother hx
      refine ⟨k, ⟨z, x, hz, hzy, hx⟩, ?_⟩
      rw [cycle_of_twig hz]
      exact (child_time_le_theta_iff hR hA hn (twig_recorded hz) (peeled_of_second hzy)
        (List.mem_of_getElem? hzy)).mp ht
    · rintro ⟨k, ⟨z, y, hz, hzy, hy⟩, hlt⟩
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      rw [cycle_of_twig hz] at hlt
      exact (child_time_le_theta_iff hR hA hn (twig_recorded hz) (peeled_of_second hzy)
        (List.mem_of_getElem? hzy)).mpr hlt

/-- An activated daughter has an activated mother. -/
theorem Activated.mother (hR : ReachableRegions) (hA : A.IsLayers)
    (h : Activated A T r (j :: u)) : Activated A T r u := by
  obtain ⟨n, hn, -⟩ := theta_spec hR hA T r
  obtain ⟨k, ⟨z, y, hz, hzy, hy⟩, hlt⟩ := h
  obtain ⟨x, hx, -⟩ := twig_eq_some.mp hz
  refine (start_time_le_theta_iff hR hA hn hx).mp ?_
  have h₁ := twig_time_le ((twig_zero A T u).trans hx) hz (Nat.zero_le k)
  have h₂ := child_time_le (List.mem_of_getElem? hzy)
  have h₃ := (start_time_le_theta_iff hR hA hn hy).mpr ⟨k, ⟨z, y, hz, hzy, hy⟩, hlt⟩
  omega

/-- **The activation rule.** At the time `θ_r`, the cycle of the left-twig `u` is its first cycle of
minimal height at least `r` if `u` is activated; otherwise there is none. -/
theorem cycleAt_theta (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (u : List ℕ) : cycleAt A T u n = if Activated A T r u then
      firstCycle A T u fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c else [] := by
  by_cases h : cycleAt A T u n = []
  · rw [h]
    split
    · rename_i hu
      by_contra hne
      have hex : ∃ k, (r : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T u k) := by
        by_contra hex
        rw [firstCycle, dite_eq_right hex] at hne
        exact hne rfl
      have hs := Nat.find_spec hex
      have hm := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
      rw [firstCycle_eq (P := fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c) hs hm] at hne
      generalize Nat.find hex = k at hs hm hne
      cases hy : twig A T u k with
      | none => exact hne (cycle_of_twig_none hy).symm
      | some y =>
        rw [cycle_of_twig hy] at hs
        have hry := twig_recorded hy
        suffices ht : y.1 ≤ n by
          rw [cycleAt_of_alive hy (alive_of_le_minOn hR hA hn hry ht hs)] at h
          exact hry.ne_nil h
        cases k with
        | zero => exact (start_time_le_theta_iff hR hA hn (twig_zero A T u ▸ hy)).mpr hu
        | succ k =>
          obtain ⟨z, hz, hzy⟩ := twig_succ_eq_some hy
          have hlt := hm k (Nat.lt_succ_self k)
          rw [cycle_of_twig hz] at hlt
          have hzy := List.mem_of_getElem? hzy
          by_cases hp : ∃ m, PeeledAt A z m
          · exact (child_time_le_theta_iff hR hA hn (twig_recorded hz) hp hzy).mpr (not_le.mp hlt)
          · rw [children_of_never (not_exists.mp hp), List.mem_singleton] at hzy
            exact (hlt (hzy ▸ hs)).elim
    · rfl
  · obtain ⟨k, y, hy, ha, he⟩ := cycleAt_spec h
    have hu : Activated A T r u := by
      obtain ⟨x, hx⟩ := twig_exists_of_le hy (Nat.zero_le k)
      exact (start_time_le_theta_iff hR hA hn ((twig_zero A T u).symm.trans hx)).mp
        ((twig_time_le hx hy (Nat.zero_le k)).trans ha.1)
    rw [ite_eq_left hu, he]
    have hk : (r : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T u k) := by
      rw [cycle_of_twig hy]
      exact le_minOn_of_alive hR hA hn (twig_recorded hy) ha
    have hex : ∃ k, (r : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T u k) := ⟨k, hk⟩
    have hs := Nat.find_spec hex
    have hm := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
    have hle : Nat.find hex ≤ k := Nat.find_min' hex hk
    rw [firstCycle_eq (P := fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c) hs hm]
    generalize Nat.find hex = i at hs hm hle
    obtain ⟨w, hw⟩ := twig_exists_of_le hy hle
    rw [cycle_of_twig hw] at hs ⊢
    have hwn := (twig_time_le hw hy hle).trans ha.1
    exact congrArg Prod.snd (alive_unique_same hy hw ha
      (alive_of_le_minOn hR hA hn (twig_recorded hw) hwn hs))

/-! ## The cycles of the ball -/

/-- A cycle of a left-twig is a cycle of the ball `B_r(T)` if and only if it is alive at the time
`θ_r`. -/
theorem mem_ballCycles_iff (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (hy : twig A T u k = some y) : {d | d ∈ y.2} ∈ T.ballCycles r ↔ AliveAt A y n := by
  obtain ⟨N, hN, hb, -⟩ := theta_spec hR hA T r
  obtain rfl : n = N := WithTop.coe_injective (hn.symm.trans hN)
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  rw [← hb.holes_eq hr (valid_of_reachable (explore_reachable A T n))]
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    exact alive_of_darts_eq hR hy hq fun d hd => (he ▸ hd : d ∈ {d | d ∈ q})
  · exact fun ha => List.mem_map.mpr ⟨y.2, ha.mem_holes (twig_recorded hy), rfl⟩

theorem empty_notMem_ballCycles (T : RootedMap) (r : ℕ) : (∅ : Set T.Dart) ∉ T.ballCycles r := by
  rintro ⟨d, -, h⟩
  exact (h ▸ (⟨0, rfl⟩ : ∃ k : ℕ, (T.ballNext r)^[k] d = d) : d ∈ (∅ : Set T.Dart))

/-- `sizeAtHeight T u r` is the perimeter of the cycle of the left-twig `u` at the time `θ_r`. -/
theorem sizeAtHeight_eq_length (hR : ReachableRegions) (hA : A.IsLayers) (hn : A.theta r T = n)
    (u : List ℕ) : A.sizeAtHeight T u r = (cycleAt A T u n).length := by
  rw [PeelingAlgorithm.sizeAtHeight, ← length_firstCycle]
  congr 1
  have alive {k} (hk : {d | d ∈ A.cycle T u k} ∈ T.ballCycles r) :
      cycleAt A T u n = A.cycle T u k := by
    cases hy : twig A T u k with
    | none =>
      rw [cycle_of_twig_none hy] at hk
      exact (empty_notMem_ballCycles _ r (by simpa using hk)).elim
    | some y =>
      rw [cycle_of_twig hy] at hk ⊢
      exact cycleAt_of_alive hy ((mem_ballCycles_iff hR hA hn hy).mp hk)
  by_cases hex : ∃ k, {d | d ∈ A.cycle T u k} ∈ T.ballCycles r
  · rw [firstCycle, dite_eq_left hex]
    exact (alive (Nat.find_spec hex)).symm
  · rw [firstCycle, dite_eq_right hex]
    by_contra h
    obtain ⟨k, y, hy, ha, -⟩ := cycleAt_spec (Ne.symm h)
    exact hex ⟨k, by rw [cycle_of_twig hy]; exact (mem_ballCycles_iff hR hA hn hy).mpr ha⟩

/-- **The activation rule for the sizes.** `sizeAtHeight T u r` is the perimeter of the first cycle
of `u` of minimal height at least `r` if `u` is activated, and `0` otherwise. -/
theorem sizeAtHeight_eq (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation)
    (u : List ℕ) (r : ℕ) : A.sizeAtHeight T u r = if Activated A T r u then
      A.firstLength T u fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c else 0 := by
  obtain ⟨n, hn, -⟩ := theta_spec hR hA T r
  rw [sizeAtHeight_eq_length hR hA hn, cycleAt_theta hR hA hn]
  split
  · exact length_firstCycle A T u _
  · rfl

/-- The rule for the locally largest cycle. -/
theorem sizeAtHeight_nil (hR : ReachableRegions) (hA : A.IsLayers) (T : Triangulation) (r : ℕ) :
    A.sizeAtHeight T [] r = A.firstLength T [] fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c := by
  rw [sizeAtHeight_eq hR hA, ite_eq_left (show Activated A T r [] from trivial)]

/-- The rule for a daughter born at the split of the cycle `k` of its mother. -/
theorem BornAt.sizeAtHeight_eq (hR : ReachableRegions) (hA : A.IsLayers) (h : BornAt A T u j k)
    (r : ℕ) : A.sizeAtHeight T (j :: u) r = if minOn T.toRootedMap (A.cycle T u k) < r then
      A.firstLength T (j :: u) fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c else 0 := by
  have hiff : Activated A T r (j :: u) ↔ minOn T.toRootedMap (A.cycle T u k) < r :=
    ⟨fun ⟨_, hl, hlt⟩ => h.unique hl ▸ hlt, fun hlt => ⟨k, h, hlt⟩⟩
  rw [Twigs.sizeAtHeight_eq hR hA]
  simp only [hiff]

/-- A left-twig which does not exist has size `0`. -/
theorem sizeAtHeight_of_none (hu : A.twigStart T u = none) (r : ℕ) : A.sizeAtHeight T u r = 0 := by
  rw [PeelingAlgorithm.sizeAtHeight, PeelingAlgorithm.firstLength]
  split
  · rw [cycle_of_twig_none (by simp [twig, hu]), List.length_nil]
  · rfl

end Twigs
end PlanarMapsGrowthFragmentations
