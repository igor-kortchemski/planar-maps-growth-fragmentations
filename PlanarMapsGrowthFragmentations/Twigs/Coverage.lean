/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Theta
public import PlanarMapsGrowthFragmentations.Peeling.Rigidity
public import PlanarMapsGrowthFragmentations.Peeling.Termination
public import PlanarMapsGrowthFragmentations.Twigs.Basic

/-!
# The left-twigs cover the holes

`cycleAt A T u n` is the cycle of the left-twig `u` at time `n`. Distinct left-twigs have disjoint
cycles at time `n`. If the exploration ends (`Ends A T`), which is the case for a finite `T` and a
peeling by layers, then every hole at time `n` is the cycle at time `n` of exactly one left-twig.
The existence of the regions of the holes, `ReachableRegions`, is a hypothesis.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

variable {A : PeelingAlgorithm} {T : Triangulation} {x y z : ℕ × List T.Dart} {m n k l : ℕ}
  {u v : List ℕ} {j : ℕ} {c q : List T.Dart} {d : T.Dart}

/-! ## Holes share no dart -/

theorem pairwise_holes (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.explore T n).holes.Pairwise List.Disjoint := by
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  exact hr.darts_disjoint

theorem hole_ne_nil (hc : c ∈ (A.explore T n).holes) : c ≠ [] :=
  (valid_of_reachable (explore_reachable A T n)).nonempty c hc

theorem Recorded.ne_nil (hx : Recorded A x) : x.2 ≠ [] := hole_ne_nil hx

theorem hole_eq_of_not_disjoint (hR : ReachableRegions) (hc : c ∈ (A.explore T n).holes)
    (hq : q ∈ (A.explore T n).holes) (h : ¬ c.Disjoint q) : c = q := by
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  simp only [List.Disjoint, not_forall] at h
  obtain ⟨d, hd, hd', -⟩ := h
  exact hr.hole_unique hc hq hd hd'

theorem nodup_holes (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.explore T n).holes.Nodup := by
  refine (pairwise_holes hR A T n).imp_of_mem fun {c q} hc _ hcq he => ?_
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (hole_ne_nil hc)
  exact List.disjoint_left.mp hcq hd (he ▸ hd)

/-- The holes after a step, in order: the peeled hole is replaced in place. -/
theorem holes_succ_split (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d)
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c) :
    ∃ p r, (A.explore T n).holes = p ++ c :: r ∧
      (p ++ peelHole d (after d c) ++ r).Pairwise List.Disjoint := by
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  obtain ⟨p, r, hpr⟩ := List.append_of_mem hc
  refine ⟨p, r, hpr, ?_⟩
  rw [← peel_holes_append hr hpr hd, ← explore_succ_some hn]
  exact pairwise_holes hR A T (n + 1)

/-- A new cycle shares no dart with an old hole. -/
theorem disjoint_new_old (hR : ReachableRegions) (hn : A.next T (A.explore T n) = some d)
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c) {a b : List T.Dart}
    (ha : a ∈ peelHole d (after d c)) (hb : b ∈ (A.explore T n).holes) (hdb : d ∉ b) :
    a.Disjoint b := by
  obtain ⟨p, r, hpr, hp⟩ := holes_succ_split hR hn hc hd
  rw [hpr, List.mem_append, List.mem_cons] at hb
  obtain ⟨hp₁, -, hp₂⟩ := List.pairwise_append.mp hp
  rcases hb with hb | rfl | hb
  · exact ((List.pairwise_append.mp hp₁).2.2 b hb a ha).symm
  · exact (hdb hd).elim
  · exact hp₂ a (List.mem_append_right _ ha) b hb

/-- The two children of a cycle share no dart. -/
theorem children_disjoint (hR : ReachableRegions) (hx : Recorded A x)
    (hy : (A.children T x)[0]? = some y) (hz : (A.children T x)[1]? = some z) :
    y.2.Disjoint z.2 := by
  rcases children_cases A x with ⟨m, d, hd, ha, hn, hc⟩ | ⟨-, hc⟩
  · obtain ⟨p, r, -, hp⟩ := holes_succ_split hR hn (ha.mem_holes hx) hd
    have hp' := (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.1
    have hp'' : (newCycles d x.2).Pairwise List.Disjoint :=
      ((newCycles_perm d x.2).pairwise_iff fun h => h.symm).mpr hp'
    rw [hc] at hy hz
    rcases hl : newCycles d x.2 with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [hl] at hy
    · simp [hl] at hz
    · rw [hl] at hp'' hy hz
      obtain rfl : (m + 1, a) = y := by simpa using hy
      obtain rfl : (m + 1, b) = z := by simpa using hz
      exact (List.pairwise_cons.mp hp'').1 b (by simp)
  · simp [hc] at hz

/-! ## The birth of a cycle -/

/-- A cycle of a left-twig is the boundary at time `0`, or the first child of a peeled cycle of the
same left-twig, or the second child of a peeled cycle of the mother. -/
theorem twig_birth_cases (hy : twig A T u k = some y) :
    (u = [] ∧ y = (0, T.boundary)) ∨
    (∃ i z, twig A T u i = some z ∧ (∃ m, PeeledAt A z m) ∧ (A.children T z)[0]? = some y) ∨
    ∃ j w i z, u = j :: w ∧ A.twigStart T u = some y ∧ twig A T w i = some z ∧
      (∃ m, PeeledAt A z m) ∧ (A.children T z)[1]? = some y := by
  induction k with
  | zero =>
    rcases twig_origin_cases hy with ⟨hu, -, h⟩ | ⟨i, z, hi, -⟩ | ⟨j, w, i, z, hu, -, hz, h⟩
    · exact Or.inl ⟨hu, h⟩
    · omega
    · exact Or.inr (Or.inr ⟨j, w, i, z, hu, twig_zero A T u ▸ hy, hz, peeled_of_second h, h⟩)
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := twig_succ_eq_some hy
    by_cases hp : ∃ m, PeeledAt A z m
    · exact Or.inr (Or.inl ⟨k, z, hz, hp, h⟩)
    · rw [children_of_never (not_exists.mp hp), List.getElem?_cons_zero] at h
      exact ih (h ▸ hz)

/-- A child of a peeled cycle, recorded at time `n + 1`: its mother is alive at time `n`, when one
of its darts is peeled. -/
theorem parent_of_child (hp : ∃ m, PeeledAt A x m) (hy : y ∈ A.children T x) (hn : y.1 = n + 1) :
    AliveAt A x n ∧ ∃ d ∈ x.2, A.next T (A.explore T n) = some d ∧
      y.2 ∈ peelHole d (after d x.2) := by
  rcases mem_children_cases hy with ⟨m, d, hd, ha, hm, ht, hq⟩ | ⟨h, -⟩
  · obtain rfl : n = m := by omega
    exact ⟨ha, d, hd, hm, hq⟩
  · exact (not_exists.mpr h hp).elim

/-! ## Distinct left-twigs have disjoint cycles -/

/-- A left-twig has at most one cycle alive at time `n`. -/
theorem alive_unique_same (hy : twig A T u k = some y) (hz : twig A T u l = some z)
    (ha : AliveAt A y n) (hb : AliveAt A z n) : y = z := by
  wlog hkl : k < l generalizing k l y z
  · rcases lt_trichotomy k l with h | h | h
    · exact this hy hz ha hb h
    · subst h
      exact Option.some.inj (hy.symm.trans hz)
    · exact (this hz hy hb ha h).symm
  by_cases hp : ∃ m, PeeledAt A y m
  · exfalso
    obtain ⟨w, hw⟩ := twig_exists_of_le hz (Nat.succ_le_of_lt hkl)
    have h₁ := twig_time_le hw hz hkl
    rw [twig_succ_of hy] at hw
    rcases mem_children_cases (List.mem_of_getElem? hw) with ⟨m, d, hd, hm, hn, ht, -⟩ | ⟨h, -⟩
    · exact ha.2 m (by have := hb.1; omega) ⟨hm.1, d, hd, hn⟩
    · exact not_exists.mpr h hp
  · exact Option.some.inj ((twig_of_never hy (not_exists.mp hp) hkl.le).symm.trans hz)

/-- **Distinct left-twigs have disjoint cycles at each time.** -/
theorem alive_unique (hR : ReachableRegions) (hy : twig A T u k = some y)
    (hz : twig A T v l = some z) (ha : AliveAt A y n) (hb : AliveAt A z n)
    (hd : ¬ y.2.Disjoint z.2) : u = v ∧ y = z := by
  induction n generalizing u v k l y z with
  | zero =>
    have key {u k y} (hy : twig A T u k = some y) (ha : AliveAt A y 0) :
        u = [] ∧ y = (0, T.boundary) := by
      have h0 := Nat.le_zero.mp ha.1
      rcases twig_birth_cases hy with h | ⟨i, w, -, hp, h⟩ | ⟨j, w, i, w', -, -, -, hp, h⟩
      · exact h
      · have := child_time_lt hp (List.mem_of_getElem? h)
        omega
      · have := child_time_lt hp (List.mem_of_getElem? h)
        omega
    obtain ⟨rfl, rfl⟩ := key hy ha
    obtain ⟨rfl, rfl⟩ := key hz hb
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    -- The cycles born at time `n + 1` come from a mother alive at time `n`.
    have birth {u k y} (hy : twig A T u k = some y) (h : y.1 = n + 1) :
        ∃ w i x, twig A T w i = some x ∧ (∃ m, PeeledAt A x m) ∧ y ∈ A.children T x ∧
          (u = w ∧ (A.children T x)[0]? = some y ∨
            ∃ j, u = j :: w ∧ A.twigStart T u = some y ∧ (A.children T x)[1]? = some y) := by
      rcases twig_birth_cases hy with
        ⟨-, rfl⟩ | ⟨i, x, hx, hp, hc⟩ | ⟨j, w, i, x, hu, hs, hx, hp, hc⟩
      · cases h
      · exact ⟨u, i, x, hx, hp, List.mem_of_getElem? hc, Or.inl ⟨rfl, hc⟩⟩
      · exact ⟨w, i, x, hx, hp, List.mem_of_getElem? hc, Or.inr ⟨j, hu, hs, hc⟩⟩
    have mixed {u v k l y z} (hy : twig A T u k = some y) (hz : twig A T v l = some z)
        (hb : AliveAt A z (n + 1)) (h₁ : y.1 = n + 1) (h₂ : z.1 ≤ n) : y.2.Disjoint z.2 := by
      obtain ⟨w, i, x, hx, hp, hc, -⟩ := birth hy h₁
      obtain ⟨hax, d, hdx, hn, hq⟩ := parent_of_child hp hc h₁
      exact disjoint_new_old hR hn (hax.mem_holes (twig_recorded hx)) hdx hq
        ((hb.mono h₂ (Nat.le_succ n)).mem_holes (twig_recorded hz))
        fun hm => hb.2 n (Nat.lt_succ_self n) ⟨h₂, d, hm, hn⟩
    rcases Nat.le_succ_iff.mp ha.1 with h₁ | h₁ <;> rcases Nat.le_succ_iff.mp hb.1 with h₂ | h₂
    · exact ih hy hz (ha.mono h₁ (Nat.le_succ n)) (hb.mono h₂ (Nat.le_succ n)) hd
    · exact (hd (mixed hz hy ha h₂ h₁).symm).elim
    · exact (hd (mixed hy hz hb h₁ h₂)).elim
    · obtain ⟨w, i, x, hx, hp, hc, hu⟩ := birth hy h₁
      obtain ⟨w', i', x', hx', hp', hc', hv⟩ := birth hz h₂
      obtain ⟨hax, d, hdx, hn, -⟩ := parent_of_child hp hc h₁
      obtain ⟨hax', d', hdx', hn', -⟩ := parent_of_child hp' hc' h₂
      obtain rfl : d = d' := Option.some.inj (hn.symm.trans hn')
      obtain ⟨rfl, rfl⟩ := ih hx hx' hax hax' fun h => List.disjoint_left.mp h hdx hdx'
      have hrx := twig_recorded hx
      rcases hu with ⟨rfl, hu⟩ | ⟨j, rfl, hs, hu⟩ <;> rcases hv with ⟨rfl, hv⟩ | ⟨j', rfl, hs', hv⟩
      · exact ⟨rfl, Option.some.inj (hu.symm.trans hv)⟩
      · exact (hd (children_disjoint hR hrx hu hv)).elim
      · exact (hd (children_disjoint hR hrx hv hu).symm).elim
      · obtain rfl := Option.some.inj (hu.symm.trans hv)
        refine ⟨?_, rfl⟩
        obtain ⟨a, ha, hj⟩ := Option.bind_eq_some_iff.mp hs
        obtain ⟨a', ha', hj'⟩ := Option.bind_eq_some_iff.mp hs'
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        have hlt : j < (A.daughters T a).length := (List.getElem?_eq_some_iff.mp hj).1
        rw [((daughters_nodup A a).getElem?_inj hlt).mp (hj.trans hj'.symm)]

/-! ## The cycle of a left-twig at a given time -/

/-- The cycle of the left-twig `u` at time `n`: the one which is recorded at time `n` or before and
has no dart peeled before `n`; `[]` if there is none. -/
noncomputable def cycleAt (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) (n : ℕ) :
    List T.Dart :=
  if h : ∃ y, (∃ k, twig A T u k = some y) ∧ AliveAt A y n then h.choose.2 else []

theorem cycleAt_of_alive (hy : twig A T u k = some y) (ha : AliveAt A y n) :
    cycleAt A T u n = y.2 := by
  have h : ∃ y, (∃ k, twig A T u k = some y) ∧ AliveAt A y n := ⟨y, ⟨k, hy⟩, ha⟩
  obtain ⟨⟨l, hl⟩, hb⟩ := h.choose_spec
  rw [cycleAt, dite_eq_left h, alive_unique_same hl hy hb ha]

theorem cycleAt_spec (h : cycleAt A T u n ≠ []) :
    ∃ k y, twig A T u k = some y ∧ AliveAt A y n ∧ cycleAt A T u n = y.2 := by
  by_cases h' : ∃ y, (∃ k, twig A T u k = some y) ∧ AliveAt A y n
  · obtain ⟨y, ⟨k, hy⟩, ha⟩ := h'
    exact ⟨k, y, hy, ha, cycleAt_of_alive hy ha⟩
  · exact (h (by rw [cycleAt, dite_eq_right h'])).elim

/-- The cycle of a left-twig at time `n` is one of its cycles. -/
theorem exists_cycleAt_eq_cycle (h : cycleAt A T u n ≠ []) :
    ∃ k, cycleAt A T u n = A.cycle T u k := by
  obtain ⟨k, y, hy, -, he⟩ := cycleAt_spec h
  exact ⟨k, he.trans (cycle_of_twig hy).symm⟩

theorem cycleAt_mem_holes (h : cycleAt A T u n ≠ []) :
    cycleAt A T u n ∈ (A.explore T n).holes := by
  obtain ⟨k, y, hy, ha, he⟩ := cycleAt_spec h
  exact he ▸ ha.mem_holes (twig_recorded hy)

/-- At time `0` the only cycle is the boundary, for the left-twig `[]`. -/
theorem cycleAt_nil_zero (A : PeelingAlgorithm) (T : Triangulation) :
    cycleAt A T [] 0 = T.boundary :=
  cycleAt_of_alive (k := 0) (y := (0, T.boundary)) (by rw [twig_zero]; rfl) (aliveAt_self A _)

/-- **Distinct left-twigs have disjoint cycles at time `n`.** -/
theorem cycleAt_disjoint (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) (huv : u ≠ v) : (cycleAt A T u n).Disjoint (cycleAt A T v n) := by
  by_contra hd
  have h₁ : cycleAt A T u n ≠ [] := fun h => hd (by simp [h])
  have h₂ : cycleAt A T v n ≠ [] := fun h => hd (by simp [h])
  obtain ⟨k, y, hy, ha, he⟩ := cycleAt_spec h₁
  obtain ⟨l, z, hz, hb, he'⟩ := cycleAt_spec h₂
  rw [he, he'] at hd
  exact huv (alive_unique hR hy hz ha hb hd).1

/-! ## The exploration ends -/

/-- The exploration ends: there is a time without holes. -/
def Ends (A : PeelingAlgorithm) (T : Triangulation) : Prop := ∃ N, (A.explore T N).holes = []

/-- A peeling by layers of a finite triangulation ends. -/
theorem ends_of_finite (hR : ReachableRegions) (hA : A.IsLayers) [Finite T.Dart] : Ends A T := by
  have hs := stopTime_lt_top_of_trivial (T₀ := T) A fun {h} hh c hc d hd hds => by
    obtain ⟨R, hr⟩ := hR T h hh
    exact (hr.close_iff_side (valid_of_reachable hh) hc hd).mpr hds
  have he : ∃ n, A.next T (A.explore T n) = none := by
    by_contra hn
    simp [PeelingAlgorithm.stopTime, firstTime, hn] at hs
  obtain ⟨N, hN⟩ := he
  exact ⟨N, IsLayers.holes_of_next_none hA hN⟩

theorem holes_eq_nil_of_le {N : ℕ} (hN : (A.explore T N).holes = []) (hn : N ≤ n) :
    (A.explore T n).holes = [] := by
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ n _ ih =>
    cases hd : A.next T (A.explore T n) with
    | none => rwa [explore_succ_none hd]
    | some d =>
      obtain ⟨c, hc, -⟩ := A.mem_hole _ _ _ hd
      simp [ih] at hc

/-- If the exploration ends, every recorded cycle is peeled before the end. -/
theorem peeled_of_ends {N : ℕ} (hN : (A.explore T N).holes = []) (hx : Recorded A x) :
    x.1 < N ∧ ∃ m, PeeledAt A x m := by
  have h₁ : x.1 < N := by
    by_contra h
    have := holes_eq_nil_of_le hN (not_lt.mp h)
    rw [Recorded, this] at hx
    cases hx
  refine ⟨h₁, ?_⟩
  by_contra hp
  have := AliveAt.mem_holes (n := N) ⟨h₁.le, fun m _ => not_exists.mp hp m⟩ hx
  simp [hN] at this

/-- **If the exploration ends, the left-twigs are finite**: they have no cycle of index `N`, if
there is no hole at time `N`. -/
theorem twigFrom_eq_none {N : ℕ} (hN : (A.explore T N).holes = []) (hx : Recorded A x) :
    A.twigFrom T x N = none := by
  cases hy : A.twigFrom T x N with
  | none => rfl
  | some y =>
    have h₁ := (peeled_of_ends hN (twigFrom_recorded hx hy)).1
    have h₂ := le_twigFrom_time hy fun l z _ hz => (peeled_of_ends hN (twigFrom_recorded hx hz)).2
    omega

theorem cycle_eq_nil_of_ends {N : ℕ} (hN : (A.explore T N).holes = []) (u : List ℕ) (hk : N ≤ k) :
    A.cycle T u k = [] := by
  apply cycle_of_twig_none
  cases hx : A.twigStart T u with
  | none => simp [twig, hx]
  | some x =>
    rw [twig_of_start hx]
    exact twigFrom_none_of_le (twigFrom_eq_none hN (twigStart_recorded hx)) hk

/-- The second child of a cycle of a finite left-twig is the first cycle of a daughter. -/
theorem exists_daughter_start (hE : Ends A T) (hx : twig A T u k = some x)
    (hy : (A.children T x)[1]? = some y) : ∃ j, A.twigStart T (j :: u) = some y := by
  obtain ⟨N, hN⟩ := hE
  obtain ⟨a, ha, hx⟩ := twig_eq_some.mp hx
  have hm : y ∈ A.daughters T a :=
    (mem_daughters_iff ⟨N, twigFrom_eq_none hN (twigStart_recorded ha)⟩).mpr
      ⟨k, daughterAt_eq_some.mpr ⟨x, hx, hy⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨j, Option.bind_eq_some_iff.mpr ⟨a, ha, hj⟩⟩

/-! ## Coverage -/

/-- **Every hole belongs to a left-twig**, if the exploration ends. -/
theorem exists_twig_of_hole (hE : Ends A T) (hc : c ∈ (A.explore T n).holes) :
    ∃ u k y, twig A T u k = some y ∧ AliveAt A y n ∧ y.2 = c := by
  induction n generalizing c with
  | zero =>
    obtain rfl : c = T.boundary := List.mem_singleton.mp hc
    exact ⟨[], 0, (0, T.boundary), by rw [twig_zero]; rfl, aliveAt_self A _, rfl⟩
  | succ n ih =>
    have old (hc : c ∈ (A.explore T n).holes)
        (hd : ∀ d ∈ c, A.next T (A.explore T n) ≠ some d) :
        ∃ u k y, twig A T u k = some y ∧ AliveAt A y (n + 1) ∧ y.2 = c := by
      obtain ⟨u, k, y, hy, ha, rfl⟩ := ih hc
      refine ⟨u, k, y, hy, ⟨ha.1.trans (Nat.le_succ n), fun m hm => ?_⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact ha.2 m hm
      · exact fun ⟨_, d, hd', hn⟩ => hd d hd' hn
    cases hn : A.next T (A.explore T n) with
    | none =>
      rw [explore_succ_none hn] at hc
      exact old hc (by simp [hn])
    | some d =>
      rw [explore_succ_some hn] at hc
      rcases mem_holes_peel_cases hc with ⟨hc, hd⟩ | ⟨q, hq, hd, hc⟩
      · refine old hc fun e he hne => hd ?_
        rw [hn] at hne
        exact Option.some.inj hne ▸ he
      · obtain ⟨u, k, y, hy, ha, rfl⟩ := ih hq
        have hch := children_of_peel ha hd hn
        have hm : (n + 1, c) ∈ A.children T y := by
          rw [hch]
          exact List.mem_map_of_mem (mem_newCycles.mpr hc)
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
        have hi2 : i < 2 := by
          have h₁ := (List.getElem?_eq_some_iff.mp hi).1
          have h₂ : (A.children T y).length ≤ 2 := by
            rcases children_perimeters A y with ⟨h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨-, h⟩ <;>
              simp [h]
          omega
        interval_cases i
        · exact ⟨u, k + 1, (n + 1, c), by rw [twig_succ_of hy, hi], aliveAt_self A _, rfl⟩
        · obtain ⟨j, hj⟩ := exists_daughter_start hE hy hi
          exact ⟨j :: u, 0, (n + 1, c), by rw [twig_zero, hj], aliveAt_self A _, rfl⟩

/-- **Coverage.** If the exploration ends, `u ↦ cycleAt A T u n` is a bijection between the words
alive at time `n` and the holes at time `n`. -/
theorem bijOn_cycleAt (hR : ReachableRegions) (hE : Ends A T) (n : ℕ) :
    Set.BijOn (fun u => cycleAt A T u n) {u | cycleAt A T u n ≠ []}
      {c | c ∈ (A.explore T n).holes} := by
  refine ⟨fun u hu => cycleAt_mem_holes hu, fun u hu v _ he => ?_, fun c hc => ?_⟩
  · by_contra huv
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hu
    exact List.disjoint_left.mp (cycleAt_disjoint hR A T n huv) hd
      ((show cycleAt A T u n = cycleAt A T v n from he) ▸ hd)
  · obtain ⟨u, k, y, hy, ha, rfl⟩ := exists_twig_of_hole hE hc
    have h := cycleAt_of_alive hy ha
    exact ⟨u, by rw [Set.mem_ofPred_eq, h]; exact hole_ne_nil hc, h⟩

/-- **Coverage, as multisets.** Finitely many words are alive at time `n`, and the holes at time
`n` are their cycles. -/
theorem holes_eq_map_cycleAt (hR : ReachableRegions) (hE : Ends A T) (n : ℕ) :
    ∃ W : Finset (List ℕ), (∀ u, u ∈ W ↔ cycleAt A T u n ≠ []) ∧
      ((A.explore T n).holes : Multiset (List T.Dart)) = W.val.map fun u => cycleAt A T u n := by
  have hb := bijOn_cycleAt hR hE n
  have hf : {u | cycleAt A T u n ≠ []}.Finite :=
    Set.Finite.of_finite_image ((List.finite_toSet _).subset hb.mapsTo.image_subset) hb.injOn
  refine ⟨hf.toFinset, fun u => by simp, ?_⟩
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_holes hR A T n)) ?_).mpr fun c => ?_
  · refine Multiset.Nodup.map_on (fun u hu v hv he => ?_) hf.toFinset.nodup
    exact hb.injOn (by simpa using hu) (by simpa using hv) he
  · rw [Multiset.mem_coe, Multiset.mem_map]
    constructor
    · intro hc
      obtain ⟨u, hu, he⟩ := hb.surjOn hc
      exact ⟨u, by simpa using hu, he⟩
    · rintro ⟨u, hu, rfl⟩
      exact cycleAt_mem_holes (by simpa using hu)

/-! ## A cycle appears only once -/

theorem mem_peelHole_new {T : RootedMap} {d : T.Dart} {l q : List T.Dart}
    (hq : q ∈ peelHole d l) :
    T.edge (T.face d) ∈ q ∨ T.edge (T.face (T.face d)) ∈ q := by
  unfold peelHole at hq
  split at hq
  · simp at hq
  · dsimp only at hq
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · rw [List.mem_singleton] at hq
      exact Or.inl (by simp [hq])

/-- **A cycle appears only once in the exploration**: if the darts of a cycle of a left-twig are
those of a hole at time `n`, this cycle is alive at time `n`. -/
theorem alive_of_darts_eq (hR : ReachableRegions) (hy : twig A T u k = some y)
    (hq : q ∈ (A.explore T n).holes) (h : ∀ d ∈ y.2, d ∈ q) : AliveAt A y n := by
  have hry := twig_recorded hy
  have h₁ : y.1 ≤ n := by
    by_contra hlt
    have late {x} (hx : Recorded A x) (hp : ∃ m, PeeledAt A x m) (hc : y ∈ A.children T x) :
        False := by
      obtain ⟨m, hm⟩ : ∃ m, y.1 = m + 1 := ⟨y.1 - 1, by omega⟩
      obtain ⟨ha, d, hd, hn, hm'⟩ := parent_of_child hp hc hm
      have hv := valid_of_reachable (explore_reachable A T m)
      obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T m)
      have hs : d ∉ (A.explore T m).sides := fun hs => by
        rw [peelHole_eq_nil_of_side hr hv (ha.mem_holes hx) hd hs] at hm'
        cases hm'
      have hmono := explore_sides_mono A T (show n ≤ m by omega)
      have hv' := valid_of_reachable (explore_reachable A T n)
      rcases mem_peelHole_new hm' with he | he
      · have := hmono (hv'.right_side q hq _ (h _ he))
        rw [T.edge_edge] at this
        exact hs (face_mem_sides.mp this)
      · have := hmono (hv'.right_side q hq _ (h _ he))
        rw [T.edge_edge] at this
        exact hs (face_mem_sides.mp (face_mem_sides.mp this))
    rcases twig_birth_cases hy with ⟨-, rfl⟩ | ⟨i, x, hx, hp, hc⟩ | ⟨j, w, i, x, -, -, hx, hp, hc⟩
    · exact hlt (Nat.zero_le n)
    · exact late (twig_recorded hx) hp (List.mem_of_getElem? hc)
    · exact late (twig_recorded hx) hp (List.mem_of_getElem? hc)
  refine ⟨h₁, fun i hi hp => ?_⟩
  obtain ⟨m, ha, d, hd, hn⟩ := exists_first_peel ⟨i, hp⟩
  have hmi : m ≤ i := by
    by_contra hlt
    exact ha.2 i (not_le.mp hlt) hp
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T m)
  have hg := glued_peeled hr (valid_of_reachable (explore_reachable A T m)) (ha.mem_holes hry) hd
  rw [← explore_succ_some hn] at hg
  exact (explore_glued_mono hR A T d (show m + 1 ≤ n by omega) hg).2.2.1 ⟨q, hq, h d hd⟩

/-- **Uniqueness of the label.** If the exploration ends, each cycle is `cycle T u k` for at most
one word `u` and one `k`. -/
theorem cycle_injective (hR : ReachableRegions) (hE : Ends A T)
    (h : A.cycle T u k = A.cycle T v l) (hne : A.cycle T u k ≠ []) : u = v ∧ k = l := by
  cases hy : twig A T u k with
  | none => exact (hne (cycle_of_twig_none hy)).elim
  | some y =>
    cases hz : twig A T v l with
    | none => exact (hne (h.trans (cycle_of_twig_none hz))).elim
    | some z =>
      rw [cycle_of_twig hy, cycle_of_twig hz] at h
      have hry := twig_recorded hy
      have hb := alive_of_darts_eq hR hz hry (by simp [h])
      have hd : ¬ y.2.Disjoint z.2 := fun hd => by
        obtain ⟨d, hd'⟩ := List.exists_mem_of_ne_nil _ hry.ne_nil
        exact List.disjoint_left.mp hd hd' (h ▸ hd')
      obtain ⟨rfl, rfl⟩ := alive_unique hR hy hz (aliveAt_self A y) hb hd
      obtain ⟨N, hN⟩ := hE
      have hp := (peeled_of_ends hN hry).2
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy k l with hkl | hkl | hkl
      · exact absurd (twig_time_lt hy hz hkl hp) (lt_irrefl _)
      · exact hkl
      · exact absurd (twig_time_lt hz hy hkl hp) (lt_irrefl _)

/-- **Coverage, with the labels.** If the exploration ends, each hole at time `n` is
`cycle T u k` for exactly one word `u` and one `k`. -/
theorem existsUnique_cycle_of_hole (hR : ReachableRegions) (hE : Ends A T)
    (hc : c ∈ (A.explore T n).holes) : ∃! p : List ℕ × ℕ, A.cycle T p.1 p.2 = c := by
  obtain ⟨u, k, y, hy, -, rfl⟩ := exists_twig_of_hole hE hc
  have he := cycle_of_twig hy
  refine ⟨(u, k), he, fun ⟨v, l⟩ h => ?_⟩
  obtain ⟨rfl, rfl⟩ := cycle_injective hR hE (h.trans he.symm)
    (by rw [show A.cycle T v l = y.2 from h]; exact hole_ne_nil hc)
  rfl

end Twigs
end PlanarMapsGrowthFragmentations
