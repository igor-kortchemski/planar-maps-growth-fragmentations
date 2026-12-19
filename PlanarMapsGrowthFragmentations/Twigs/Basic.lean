/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Layers
public import PlanarMapsGrowthFragmentations.Peeling.Events

/-!
# The children of a recorded cycle

A cycle which appears in an exploration is recorded as a pair `x = (n, c)`. It stays a hole until
one of its darts is peeled, and its children are the holes created at this step. Everything here
holds for every peeling algorithm and every triangulation, finite or infinite.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Twigs

open WithHoles PeelingD2

/-! ## Holes after a step -/

section Step

variable {T : RootedMap} {h : WithHoles T} {c q : List T.Dart} {d : T.Dart}

theorem mem_holes_peel_of_notMem (hc : c ∈ h.holes) (hd : d ∉ c) : c ∈ (h.peel d).holes :=
  List.mem_flatMap.mpr ⟨c, hc, by simp [hd]⟩

theorem mem_holes_peel_of_mem (hc : c ∈ h.holes) (hd : d ∈ c)
    (hq : q ∈ peelHole d (after d c)) : q ∈ (h.peel d).holes :=
  List.mem_flatMap.mpr ⟨c, hc, by simpa [hd] using hq⟩

/-- The holes after a step are the holes without the peeled dart and the new ones. -/
theorem mem_holes_peel_cases (hq : q ∈ (h.peel d).holes) :
    (q ∈ h.holes ∧ d ∉ q) ∨ ∃ c ∈ h.holes, d ∈ c ∧ q ∈ peelHole d (after d c) := by
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  by_cases hd : d ∈ c
  · exact Or.inr ⟨c, hc, hd, by simpa [hd] using hq⟩
  · obtain rfl : q = c := by simpa [hd] using hq
    exact Or.inl ⟨hc, hd⟩

/-- The cycles that replace `c` when its dart `d` is peeled, the largest first. -/
noncomputable def newCycles (d : T.Dart) (c : List T.Dart) : List (List T.Dart) :=
  (peelHole d (after d c)).mergeSort fun c c' => c'.length ≤ c.length

theorem newCycles_perm (d : T.Dart) (c : List T.Dart) :
    (newCycles d c).Perm (peelHole d (after d c)) := List.mergeSort_perm _ _

theorem mem_newCycles : q ∈ newCycles d c ↔ q ∈ peelHole d (after d c) := List.mem_mergeSort

theorem length_cons_after (hd : d ∈ c) : (d :: after d c).length = c.length := by
  rw [cons_after hd, List.length_rotate]

/-- The number and the perimeters of the new cycles: none if a `2`-gon is closed, one of perimeter
`m + 1`, or two of perimeters `k ≥ k' ≥ 1` with `k + k' = m + 1`. -/
theorem newCycles_cases (hd : d ∈ c) :
    (newCycles d c = [] ∧ after d c = [T.edge d] ∧ c.length = 2) ∨
    (∃ q, newCycles d c = [q] ∧ q.length = c.length + 1) ∨
    ∃ q q', newCycles d c = [q, q'] ∧ q'.length ≤ q.length ∧ 1 ≤ q'.length ∧
      q.length + q'.length = c.length + 1 := by
  have hp := peelHole_perimeters d (after d c)
  have hl := length_cons_after hd
  have hperm := (newCycles_perm d c).map List.length
  have hsum := hperm.sum_eq
  have hlen := hperm.length_eq
  have hmem := fun n => hperm.mem_iff (a := n)
  have hsort : (newCycles d c).Pairwise fun a b => b.length ≤ a.length := by
    have := List.pairwise_mergeSort (le := fun c c' : List T.Dart => decide (c'.length ≤ c.length))
      (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (peelHole d (after d c))
    exact this.imp fun h => by simpa using h
  rw [hp] at hsum hlen hmem
  cases he : event d (after d c) with
  | close =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [he] at hlen
      simpa using hlen
    · have hc : after d c = [T.edge d] := by
        unfold event at he
        split at he
        · assumption
        · split at he <;> cases he
      refine ⟨hc, ?_⟩
      rw [← hl, hc]
      rfl
  | grow =>
    refine Or.inr (Or.inl ?_)
    rw [he] at hlen hsum
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    refine ⟨q, hq, ?_⟩
    simpa [hq, hl] using hsum
  | split k =>
    refine Or.inr (Or.inr ?_)
    have hk := event_split_lt he
    rw [he] at hlen hsum hmem
    obtain ⟨q, q', hq⟩ := List.length_eq_two.mp (by simpa using hlen)
    refine ⟨q, q', hq, ?_, ?_, ?_⟩
    · rw [hq] at hsort
      simpa using hsort
    · have := (hmem q'.length).mp (by simp [hq])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · have hs : q.length + q'.length = k + 1 + ((d :: after d c).length - k) := by
        simpa [hq] using hsum
      omega

end Step

/-! ## Recorded cycles, and the time when they are peeled -/

variable {A : PeelingAlgorithm} {T : Triangulation} {x y z : ℕ × List T.Dart} {m n k l : ℕ}

/-- The pair `x = (n, c)` is recorded: `c` is a hole at time `n`. -/
def Recorded (A : PeelingAlgorithm) {T : Triangulation} (x : ℕ × List T.Dart) : Prop :=
  x.2 ∈ (A.explore T x.1).holes

/-- A dart of the cycle `x` is peeled at time `m`, after the time at which `x` is recorded. -/
def PeeledAt (A : PeelingAlgorithm) {T : Triangulation} (x : ℕ × List T.Dart) (m : ℕ) : Prop :=
  x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d

/-- The cycle `x` is recorded at time `n` or before, and none of its darts is peeled before `n`. -/
def AliveAt (A : PeelingAlgorithm) {T : Triangulation} (x : ℕ × List T.Dart) (n : ℕ) : Prop :=
  x.1 ≤ n ∧ ∀ m < n, ¬ PeeledAt A x m

theorem explore_succ_some {d : T.Dart} (hn : A.next T (A.explore T n) = some d) :
    A.explore T (n + 1) = (A.explore T n).peel d := by
  simp only [PeelingAlgorithm.explore, hn]

theorem explore_succ_none (hn : A.next T (A.explore T n) = none) :
    A.explore T (n + 1) = A.explore T n := by
  simp only [PeelingAlgorithm.explore, hn]

theorem aliveAt_self (A : PeelingAlgorithm) (x : ℕ × List T.Dart) : AliveAt A x x.1 :=
  ⟨le_rfl, fun _ hm hp => absurd hp.1 (by omega)⟩

theorem AliveAt.mono (ha : AliveAt A x n) (hm : x.1 ≤ m) (hmn : m ≤ n) : AliveAt A x m :=
  ⟨hm, fun i hi => ha.2 i (hi.trans_le hmn)⟩

/-- **A recorded cycle stays a hole until one of its darts is peeled.** -/
theorem AliveAt.mem_holes (ha : AliveAt A x n) (hx : Recorded A x) :
    x.2 ∈ (A.explore T n).holes := by
  obtain ⟨hn, ha⟩ := ha
  induction n, hn using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    have hh := ih fun m hm => ha m (hm.trans (Nat.lt_succ_self n))
    cases hd : A.next T (A.explore T n) with
    | none => rwa [explore_succ_none hd]
    | some d =>
      rw [explore_succ_some hd]
      exact mem_holes_peel_of_notMem hh fun hm => ha n (Nat.lt_succ_self n) ⟨hn, d, hm, hd⟩

/-- The first time when a dart of `x` is peeled. -/
theorem exists_first_peel (h : ∃ m, PeeledAt A x m) :
    ∃ m, AliveAt A x m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d :=
  ⟨Nat.find h, ⟨(Nat.find_spec h).1, fun _ hm => Nat.find_min h hm⟩, (Nat.find_spec h).2⟩

/-! ## The children -/

/-- The children are the cycles created at the first time when a dart of `x` is peeled. -/
theorem children_of_peel {d : T.Dart} (ha : AliveAt A x m) (hd : d ∈ x.2)
    (hn : A.next T (A.explore T m) = some d) :
    A.children T x = (newCycles d x.2).map fun c => (m + 1, c) := by
  have h : ∃ m, x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d := ⟨m, ha.1, d, hd, hn⟩
  have hfind : Nat.find h = m := (Nat.find_eq_iff h).mpr ⟨⟨ha.1, d, hd, hn⟩, ha.2⟩
  have hch : (Nat.find_spec h).2.choose = d := by
    have key : ∀ e, A.next T (A.explore T (Nat.find h)) = some e → e = d := by
      rw [hfind]
      intro e he
      exact Option.some.inj (he.symm.trans hn)
    exact key _ (Nat.find_spec h).2.choose_spec.2
  unfold PeelingAlgorithm.children
  rw [dite_eq_left h, hch, hfind]
  rfl

/-- If no dart of `x` is ever peeled, `x` is its own only child, for ever. This does not happen for
a peeling by layers. -/
theorem children_of_never (h : ∀ m, ¬ PeeledAt A x m) : A.children T x = [x] := by
  unfold PeelingAlgorithm.children
  exact dite_eq_right fun ⟨m, hm⟩ => h m hm

theorem children_cases (A : PeelingAlgorithm) (x : ℕ × List T.Dart) :
    (∃ m, ∃ d ∈ x.2, AliveAt A x m ∧ A.next T (A.explore T m) = some d ∧
      A.children T x = (newCycles d x.2).map fun c => (m + 1, c)) ∨
    (∀ m, ¬ PeeledAt A x m) ∧ A.children T x = [x] := by
  by_cases h : ∃ m, PeeledAt A x m
  · obtain ⟨m, ha, d, hd, hn⟩ := exists_first_peel h
    exact Or.inl ⟨m, d, hd, ha, hn, children_of_peel ha hd hn⟩
  · exact Or.inr ⟨not_exists.mp h, children_of_never (not_exists.mp h)⟩

/-- A child comes from the first peeling of a dart of `x`, unless no dart is ever peeled. -/
theorem mem_children_cases (hy : y ∈ A.children T x) :
    (∃ m, ∃ d ∈ x.2, AliveAt A x m ∧ A.next T (A.explore T m) = some d ∧ y.1 = m + 1 ∧
      y.2 ∈ peelHole d (after d x.2)) ∨ (∀ m, ¬ PeeledAt A x m) ∧ y = x := by
  rcases children_cases A x with ⟨m, d, hd, ha, hn, hc⟩ | ⟨hp, hc⟩
  · rw [hc] at hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact Or.inl ⟨m, d, hd, ha, hn, rfl, mem_newCycles.mp hq⟩
  · rw [hc] at hy
    exact Or.inr ⟨hp, List.mem_singleton.mp hy⟩

/-- The children of a recorded cycle are recorded. -/
theorem Recorded.child (hx : Recorded A x) (hy : y ∈ A.children T x) : Recorded A y := by
  rcases mem_children_cases hy with ⟨m, d, hd, ha, hn, ht, hq⟩ | ⟨-, rfl⟩
  · unfold Recorded
    rw [ht, explore_succ_some hn]
    exact mem_holes_peel_of_mem (ha.mem_holes hx) hd hq
  · exact hx

/-- **Structure, times.** Let `(n', c')` be a child of the recorded cycle `(n, c)`. Then `c'` is a
hole at time `n'`. Either `n < n'`, the cycle `c` is a hole at all times from `n` to `n' - 1` and
one of its darts is peeled at time `n' - 1`; or no dart of `c` is ever peeled and
`(n', c') = (n, c)`. -/
theorem child_spec (hx : Recorded A x) (hy : y ∈ A.children T x) :
    y.2 ∈ (A.explore T y.1).holes ∧
      ((x.1 < y.1 ∧ PeeledAt A x (y.1 - 1) ∧
        ∀ i, x.1 ≤ i → i < y.1 → x.2 ∈ (A.explore T i).holes) ∨
      (∀ m, ¬ PeeledAt A x m) ∧ y = x) := by
  refine ⟨hx.child hy, (mem_children_cases hy).imp_left ?_⟩
  rintro ⟨m, d, hd, ha, hn, ht, -⟩
  refine ⟨by have := ha.1; omega, ?_, fun i hi hi' => ?_⟩
  · rw [ht]
    exact ⟨ha.1, d, hd, hn⟩
  · exact (ha.mono hi (by omega)).mem_holes hx

/-- **Structure, perimeters.** A cycle of perimeter `m` has no child (a `2`-gon is closed), one
child of perimeter `m + 1`, or two children of perimeters `k ≥ k' ≥ 1` with `k + k' = m + 1`; or
none of its darts is ever peeled and it is its own only child. -/
theorem children_perimeters (A : PeelingAlgorithm) (x : ℕ × List T.Dart) :
    (A.children T x = [] ∧ x.2.length = 2) ∨
    (∃ y, A.children T x = [y] ∧ y.2.length = x.2.length + 1) ∨
    (∃ y y', A.children T x = [y, y'] ∧ y'.2.length ≤ y.2.length ∧ 1 ≤ y'.2.length ∧
      y.2.length + y'.2.length = x.2.length + 1) ∨
    (∀ m, ¬ PeeledAt A x m) ∧ A.children T x = [x] := by
  rcases children_cases A x with ⟨m, d, hd, -, -, hc⟩ | h
  · rcases newCycles_cases hd with ⟨h, -, h'⟩ | ⟨q, h, h'⟩ | ⟨q, q', h, h'⟩
    · exact Or.inl ⟨by simp [hc, h], h'⟩
    · exact Or.inr (Or.inl ⟨(m + 1, q), by simp [hc, h], h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(m + 1, q), (m + 1, q'), by simp [hc, h], h'⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- All the children are recorded at the same time. -/
theorem child_time_eq (hy : y ∈ A.children T x) (hz : z ∈ A.children T x) : y.1 = z.1 := by
  rcases children_cases A x with ⟨m, d, -, -, -, hc⟩ | ⟨-, hc⟩ <;> rw [hc] at hy hz
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    rfl
  · rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]

theorem child_time_lt (hp : ∃ m, PeeledAt A x m) (hy : y ∈ A.children T x) : x.1 < y.1 := by
  rcases mem_children_cases hy with ⟨m, d, -, ha, -, ht, -⟩ | ⟨h, -⟩
  · have := ha.1
    omega
  · exact (not_exists.mpr h hp).elim

theorem child_time_le (hy : y ∈ A.children T x) : x.1 ≤ y.1 := by
  by_cases hp : ∃ m, PeeledAt A x m
  · exact (child_time_lt hp hy).le
  · rcases mem_children_cases hy with ⟨m, d, hd, ha, hn, -⟩ | ⟨-, rfl⟩
    · exact (hp ⟨m, ha.1, d, hd, hn⟩).elim
    · exact le_rfl

/-- A cycle with a second child has been peeled. -/
theorem peeled_of_second (hy : (A.children T x)[1]? = some y) : ∃ m, PeeledAt A x m := by
  rcases children_cases A x with ⟨m, d, hd, ha, hn, -⟩ | ⟨-, hc⟩
  · exact ⟨m, ha.1, d, hd, hn⟩
  · simp [hc] at hy

/-! ## The cycles of a left-twig -/

variable {u : List ℕ} {j : ℕ}

theorem twigFrom_succ (A : PeelingAlgorithm) (x : ℕ × List T.Dart) (k : ℕ) :
    A.twigFrom T x (k + 1) = (A.twigFrom T x k).bind fun y => (A.children T y)[0]? := rfl

theorem twigFrom_succ_of (hy : A.twigFrom T x k = some y) :
    A.twigFrom T x (k + 1) = (A.children T y)[0]? := by
  rw [twigFrom_succ, hy, Option.bind_some]

theorem twigFrom_succ_eq_some (h : A.twigFrom T x (k + 1) = some y) :
    ∃ z, A.twigFrom T x k = some z ∧ (A.children T z)[0]? = some y :=
  Option.bind_eq_some_iff.mp h

theorem twigFrom_recorded (hx : Recorded A x) (hy : A.twigFrom T x k = some y) :
    Recorded A y := by
  induction k generalizing y with
  | zero => exact Option.some.inj hy ▸ hx
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := twigFrom_succ_eq_some hy
    exact (ih hz).child (List.mem_of_getElem? hy)

/-- A left-twig has no gap. -/
theorem twigFrom_exists_of_le (hy : A.twigFrom T x l = some y) (hk : k ≤ l) :
    ∃ z, A.twigFrom T x k = some z := by
  induction l, hk using Nat.le_induction generalizing y with
  | base => exact ⟨y, hy⟩
  | succ l _ ih =>
    obtain ⟨z, hz, -⟩ := twigFrom_succ_eq_some hy
    exact ih hz

theorem twigFrom_none_of_le (hk : A.twigFrom T x k = none) (hl : k ≤ l) :
    A.twigFrom T x l = none := by
  cases hy : A.twigFrom T x l with
  | none => rfl
  | some y =>
    obtain ⟨z, hz⟩ := twigFrom_exists_of_le hy hl
    simp [hk] at hz

/-- The times of the cycles of a left-twig are nondecreasing. -/
theorem twigFrom_time_le (hy : A.twigFrom T x k = some y) (hz : A.twigFrom T x l = some z)
    (hkl : k ≤ l) : y.1 ≤ z.1 := by
  induction l, hkl using Nat.le_induction generalizing z with
  | base => rw [Option.some.inj (hy.symm.trans hz)]
  | succ l _ ih =>
    obtain ⟨w, hw, hz⟩ := twigFrom_succ_eq_some hz
    exact (ih hw).trans (child_time_le (List.mem_of_getElem? hz))

/-- **The cycles of a left-twig are holes at increasing times**, as long as they are peeled. -/
theorem twigFrom_time_lt (hy : A.twigFrom T x k = some y) (hz : A.twigFrom T x l = some z)
    (hkl : k < l) (hp : ∃ m, PeeledAt A y m) : y.1 < z.1 := by
  obtain ⟨w, hw⟩ := twigFrom_exists_of_le hz (Nat.succ_le_of_lt hkl)
  have h := hw
  rw [twigFrom_succ_of hy] at h
  exact (child_time_lt hp (List.mem_of_getElem? h)).trans_le (twigFrom_time_le hw hz hkl)

/-- If no dart of a cycle of a left-twig is ever peeled, the left-twig stays at this cycle. -/
theorem twigFrom_of_never (hy : A.twigFrom T x k = some y) (hp : ∀ m, ¬ PeeledAt A y m)
    (hkl : k ≤ l) : A.twigFrom T x l = some y := by
  induction l, hkl using Nat.le_induction with
  | base => exact hy
  | succ l _ ih => rw [twigFrom_succ_of ih, children_of_never hp, List.getElem?_cons_zero]

/-- The times of the cycles of a left-twig tend to infinity as long as they are peeled. -/
theorem le_twigFrom_time (hy : A.twigFrom T x k = some y)
    (hp : ∀ l z, l < k → A.twigFrom T x l = some z → ∃ m, PeeledAt A z m) : k ≤ y.1 := by
  induction k generalizing y with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨z, hz, -⟩ := twigFrom_succ_eq_some hy
    have h₁ := ih hz fun l w hl => hp l w (hl.trans (Nat.lt_succ_self k))
    have h₂ := twigFrom_time_lt hz hy (Nat.lt_succ_self k) (hp k z (Nat.lt_succ_self k) hz)
    omega

/-! ## The daughters of a left-twig -/

theorem daughterAt_eq_some : A.daughterAt T x k = some y ↔
    ∃ z, A.twigFrom T x k = some z ∧ (A.children T z)[1]? = some y := Option.bind_eq_some_iff

/-- A daughter is born at one step only. -/
theorem daughterAt_inj (hk : A.daughterAt T x k = some y) (hl : A.daughterAt T x l = some y) :
    k = l := by
  wlog hkl : k < l generalizing k l
  · rcases lt_trichotomy k l with h | h | h
    · exact this hk hl h
    · exact h
    · exact (this hl hk h).symm
  exfalso
  obtain ⟨z, hz, hzy⟩ := daughterAt_eq_some.mp hk
  obtain ⟨w, hw, hwy⟩ := daughterAt_eq_some.mp hl
  obtain ⟨v, hv⟩ := twigFrom_exists_of_le hw (Nat.succ_le_of_lt hkl)
  have hv' := hv
  rw [twigFrom_succ_of hz] at hv'
  have h₁ := child_time_eq (List.mem_of_getElem? hzy) (List.mem_of_getElem? hv')
  have h₂ := twigFrom_time_le hv hw hkl
  have h₃ := child_time_lt (peeled_of_second hwy) (List.mem_of_getElem? hwy)
  omega

theorem exists_daughterAt_of_mem (hy : y ∈ A.daughters T x) : ∃ k, A.daughterAt T x k = some y := by
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp hy)
  exact ⟨k, hk⟩

theorem firstTime_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ N : ℕ, firstTime P = N ∧ P N ∧ ∀ m < N, ¬ P m := by
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun _ => Nat.find_min h⟩
  unfold firstTime
  rw [dite_eq_left h]

/-- The daughters of a finite left-twig are the second children of its cycles. -/
theorem mem_daughters_iff (hx : ∃ k, A.twigFrom T x k = none) :
    y ∈ A.daughters T x ↔ ∃ k, A.daughterAt T x k = some y := by
  refine ⟨exists_daughterAt_of_mem, fun ⟨k, hk⟩ => ?_⟩
  refine List.mem_mergeSort.mpr (List.mem_filterMap.mpr ⟨k, ?_, hk⟩)
  obtain ⟨N, hN, hs, -⟩ := firstTime_spec hx
  rw [hN, List.mem_range]
  change k < N
  by_contra hlt
  obtain ⟨z, hz, -⟩ := daughterAt_eq_some.mp hk
  rw [twigFrom_none_of_le hs (not_lt.mp hlt)] at hz
  cases hz

theorem daughters_nodup (A : PeelingAlgorithm) (x : ℕ × List T.Dart) : (A.daughters T x).Nodup :=
  List.nodup_mergeSort.mpr
    (List.Nodup.filterMap (fun _ _ _ hb hb' => daughterAt_inj hb hb') List.nodup_range)

/-! ## The left-twigs of the Ulam tree -/

/-- The `k`-th cycle of the left-twig `u`, with the time at which it is recorded. -/
noncomputable def twig (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) (k : ℕ) :
    Option (ℕ × List T.Dart) := (A.twigStart T u).bind fun x => A.twigFrom T x k

theorem twig_eq_some : twig A T u k = some y ↔
    ∃ x, A.twigStart T u = some x ∧ A.twigFrom T x k = some y := Option.bind_eq_some_iff

theorem twig_of_start (hx : A.twigStart T u = some x) (k : ℕ) :
    twig A T u k = A.twigFrom T x k := by
  rw [twig, hx, Option.bind_some]

theorem twig_zero (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) :
    twig A T u 0 = A.twigStart T u := by
  cases h : A.twigStart T u with
  | none => simp [twig, h]
  | some x => rw [twig_of_start h]; rfl

theorem cycle_of_twig (hy : twig A T u k = some y) : A.cycle T u k = y.2 := by
  change ((twig A T u k).map Prod.snd).getD [] = y.2
  rw [hy]
  rfl

theorem cycle_of_twig_none (hy : twig A T u k = none) : A.cycle T u k = [] := by
  change ((twig A T u k).map Prod.snd).getD [] = []
  rw [hy]
  rfl

theorem twig_succ_eq_some (h : twig A T u (k + 1) = some y) :
    ∃ z, twig A T u k = some z ∧ (A.children T z)[0]? = some y := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp h
  rw [twig_of_start hx]
  exact twigFrom_succ_eq_some h

theorem twig_succ_of (hy : twig A T u k = some y) :
    twig A T u (k + 1) = (A.children T y)[0]? := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  rw [twig_of_start hx]
  exact twigFrom_succ_of h

theorem twig_exists_of_le (hy : twig A T u l = some y) (hk : k ≤ l) :
    ∃ z, twig A T u k = some z := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  rw [twig_of_start hx]
  exact twigFrom_exists_of_le h hk

theorem twig_none_of_le (hk : twig A T u k = none) (hl : k ≤ l) : twig A T u l = none := by
  cases hy : twig A T u l with
  | none => rfl
  | some y =>
    obtain ⟨z, hz⟩ := twig_exists_of_le hy hl
    simp [hk] at hz

theorem twig_time_le (hy : twig A T u k = some y) (hz : twig A T u l = some z) (hkl : k ≤ l) :
    y.1 ≤ z.1 := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  rw [twig_of_start hx] at hz
  exact twigFrom_time_le h hz hkl

theorem twig_time_lt (hy : twig A T u k = some y) (hz : twig A T u l = some z) (hkl : k < l)
    (hp : ∃ m, PeeledAt A y m) : y.1 < z.1 := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  rw [twig_of_start hx] at hz
  exact twigFrom_time_lt h hz hkl hp

theorem twig_of_never (hy : twig A T u k = some y) (hp : ∀ m, ¬ PeeledAt A y m) (hkl : k ≤ l) :
    twig A T u l = some y := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  rw [twig_of_start hx]
  exact twigFrom_of_never h hp hkl

/-- The mother of a left-twig, and the split at which it is born. -/
theorem exists_mother (hy : A.twigStart T (j :: u) = some y) :
    ∃ k z, twig A T u k = some z ∧ (A.children T z)[1]? = some y := by
  obtain ⟨x, hx, hj⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨k, hk⟩ := exists_daughterAt_of_mem (List.mem_of_getElem? hj)
  obtain ⟨z, hz, hzy⟩ := daughterAt_eq_some.mp hk
  exact ⟨k, z, by rw [twig_of_start hx, hz], hzy⟩

theorem recorded_boundary (A : PeelingAlgorithm) (T : Triangulation) :
    Recorded A ((0, T.boundary) : ℕ × List T.Dart) :=
  List.mem_singleton_self _

theorem twigStart_recorded (hy : A.twigStart T u = some y) : Recorded A y := by
  induction u generalizing y with
  | nil => exact Option.some.inj hy ▸ recorded_boundary A T
  | cons j u ih =>
    obtain ⟨k, z, hz, hzy⟩ := exists_mother hy
    obtain ⟨x, hx, hz⟩ := twig_eq_some.mp hz
    exact (twigFrom_recorded (ih hx) hz).child (List.mem_of_getElem? hzy)

/-- **The cycles of the left-twigs are recorded**: each one is a hole at its time. -/
theorem twig_recorded (hy : twig A T u k = some y) : Recorded A y := by
  obtain ⟨x, hx, h⟩ := twig_eq_some.mp hy
  exact twigFrom_recorded (twigStart_recorded hx) h

/-- A cycle of a left-twig is the boundary at time `0`, or a child of another cycle of the
left-twig, or the first cycle of a daughter. -/
theorem twig_origin_cases (hy : twig A T u k = some y) :
    (u = [] ∧ k = 0 ∧ y = (0, T.boundary)) ∨
    (∃ i z, k = i + 1 ∧ twig A T u i = some z ∧ (A.children T z)[0]? = some y) ∨
    ∃ j w i z, u = j :: w ∧ k = 0 ∧ twig A T w i = some z ∧ (A.children T z)[1]? = some y := by
  cases k with
  | succ k =>
    obtain ⟨z, hz, h⟩ := twig_succ_eq_some hy
    exact Or.inr (Or.inl ⟨k, z, rfl, hz, h⟩)
  | zero =>
    rw [twig_zero] at hy
    cases u with
    | nil => exact Or.inl ⟨rfl, rfl, (Option.some.inj hy).symm⟩
    | cons j u =>
      obtain ⟨i, z, hz, h⟩ := exists_mother hy
      exact Or.inr (Or.inr ⟨j, u, i, z, rfl, rfl, hz, h⟩)

end Twigs
end PlanarMapsGrowthFragmentations
