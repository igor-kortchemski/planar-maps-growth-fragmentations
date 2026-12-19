/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightDrift

/-!
# Exact mean-height changes in a peeling step

The oriented counts and mean heights use the old layer as their common reference, including
when a split completes the layer.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Twigs

variable {T : Triangulation} {c q : List T.Dart} {d : T.Dart}

/-- A boundary has a high arc of length `j` and a low arc of length `r`, at levels `h+1` and
`h`. Either arc may be empty. -/
def Profile {T : RootedMap} (c : List T.Dart) (h j r : ℕ) : Prop :=
  List.IsRotated (List.replicate j (h + 1) ++ List.replicate r h) (heights c)

/-- The lengths of the two arcs add up to the perimeter. -/
theorem Profile.length {T : RootedMap} {c : List T.Dart} {h j r : ℕ} (hc : Profile c h j r) :
    c.length = j + r := by
  simpa only [heights, List.length_map, List.length_append, List.length_replicate] using
    hc.perm.length_eq.symm

/-- The arithmetic mean on a nonempty two-arc boundary is the common base height plus the high
fraction. -/
theorem Profile.mean {T : RootedMap} {c : List T.Dart} {h j r : ℕ} (hc : Profile c h j r)
    (hne : c ≠ []) : meanHeight c = h + (j : ℝ) / c.length := by
  have hp : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hs := hc.perm.sum_eq.symm
  simp only [List.sum_append, List.sum_replicate_nat] at hs
  rw [meanHeight_eq, List.length_map]
  change ((heights c).sum : ℝ) / c.length = _
  rw [hs, div_eq_iff hp.ne']
  push_cast
  rw [add_mul, div_mul_cancel₀ _ hp.ne', hc.length, Nat.cast_add]
  ring

/-- An arc profile with a low vertex has minimum equal to its base level. -/
theorem Profile.minOn {T : RootedMap} {c : List T.Dart} {h j r : ℕ} (hc : Profile c h j r)
    (hr : 0 < r) : minOn T c = h := by
  have hlo : h ∈ heights c := hc.mem_iff.mp
    (List.mem_append_right _ (List.mem_replicate.mpr ⟨hr.ne', rfl⟩))
  obtain ⟨d, hd, he⟩ := List.mem_map.mp hlo
  rw [← he]
  apply minOn_eq_of_lowest hd
  intro e hm
  have hmem := hc.mem_iff.mpr (List.mem_map.mpr ⟨e, hm, rfl⟩)
  simp only [List.mem_append, List.mem_replicate] at hmem
  change T.height (T.origin d) = h at he
  omega

/-- The rotated word at the peeled dart gives the old boundary profile. -/
theorem profile_at_peel (hd : d ∈ c) {j r : ℕ}
    (hw : heights (after d c) = List.replicate j (T.height (T.origin d) + 1) ++
      List.replicate r (T.height (T.origin d))) :
    Profile c (T.height (T.origin d)) j (r + 1) := by
  rw [Profile, List.replicate_succ', ← List.append_assoc, ← hw]
  exact (List.isRotated_concat _ _).trans (rotated_heights hd).symm

/-- Creation keeps the old low count, adds one high vertex, and gives the exact mean increment
in Lemma 13. -/
theorem grow_profile_of_isLayers {A : PeelingAlgorithm} (hA : A.IsLayers) {n : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hg : event d (after d c) = .grow)
    (hq : q ∈ peelHole d (after d c)) :
    ∃ j r : ℕ, let h := T.height (T.origin d)
      Profile c h j (r + 1) ∧ Profile q h (j + 1) (r + 1) ∧
        meanHeight q - meanHeight c = growIncrement c.length j := by
  obtain ⟨j, r, hw⟩ := after_heights_of_isLayers hA hc hd hn
  have hp := profile_at_peel hd hw
  have hgrow := grow_heights (explore_reachable A T n) hc hd
    (fun _ ha => lowest_of_next reachableRegions hA hn hc ha) hg hq
  have hprof : Profile q (T.height (T.origin d)) (j + 1) (r + 1) := by
    rw [Profile, List.replicate_succ' (n := r), ← List.append_assoc, List.replicate_succ (n := j),
      List.cons_append, ← hw, hgrow]
    exact List.isRotated_concat _ _
  refine ⟨j, r, hp, hprof, ?_⟩
  have hqne : q ≠ [] := by
    intro he
    simp [heights, he] at hgrow
  have hlen : q.length = c.length + 1 := by rw [hprof.length, hp.length]; omega
  rw [hprof.mean hqne, hp.mean (List.ne_nil_of_mem hd), hlen,
    growIncrement_eq (List.length_pos_of_mem hd)]
  push_cast
  ring

/-- In a split with ordered perimeters `k+1,m-k`, the first child keeps the high vertices in
the first `k+1` slots after the peeled dart. The second keeps the highs past slot `k`. The
counts refer to the old layer even when the new boundary is homogeneous. -/
theorem split_profiles_of_isLayers {A : PeelingAlgorithm} (hA : A.IsLayers) {n k : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hk : event d (after d c) = .split k) :
    ∃ j r : ℕ, ∃ q₁ q₂, let h := T.height (T.origin d)
      peelHole d (after d c) = [q₁, q₂] ∧
      Profile c h j (r + 1) ∧
      Profile q₁ h (min j (k + 1)) (k + 1 - j) ∧
      Profile q₂ h (j - k) (r - (k - j) + 1) := by
  obtain ⟨j, r, hw⟩ := after_heights_of_isLayers hA hc hd hn
  obtain ⟨q₁, q₂, hq, h₁, h₂⟩ := split_heights (explore_reachable A T n) hc hd hk
  have hp := profile_at_peel hd hw
  have hkl := event_split_lt hk
  rw [Twigs.length_cons_after hd, hp.length] at hkl
  refine ⟨j, r, q₁, q₂, hq, hp, ?_, ?_⟩
  · rw [hw, List.append_assoc, ← List.replicate_succ', List.take_append, List.length_replicate,
      List.take_replicate, List.take_replicate, min_comm (k + 1) j,
      min_eq_left (by omega : k + 1 - j ≤ r + 1)] at h₁
    exact h₁
  · rw [Profile, h₂, hw, List.drop_append, List.length_replicate, List.drop_replicate,
      List.drop_replicate, List.replicate_succ', ← List.append_assoc]
    exact List.isRotated_concat _ _

/-- The number of vertices at the minimum of the current boundary. -/
noncomputable def lowCount {T : RootedMap} (c : List T.Dart) : ℕ :=
  (heights c).count (minOn T c).toNat

/-- The number of vertices one above the minimum of the current boundary. -/
noncomputable def highCount {T : RootedMap} (c : List T.Dart) : ℕ :=
  (heights c).count ((minOn T c).toNat + 1)

/-- The profile records the actual height counts whenever its low arc is nonempty. -/
theorem Profile.counts {T : RootedMap} {c : List T.Dart} {h j r : ℕ} (hc : Profile c h j r)
    (hr : 0 < r) : lowCount c = r ∧ highCount c = j := by
  rw [lowCount, highCount, hc.minOn hr, ENat.toNat_natCast]
  constructor
  · rw [← hc.perm.count_eq h]
    simp [List.count_replicate]
  · rw [← hc.perm.count_eq (h + 1)]
    simp [List.count_replicate]

private theorem Profile.ne_nil {T : RootedMap} {c : List T.Dart} {h j r : ℕ}
    (hc : Profile c h j r) (hp : 0 < j + r) : c ≠ [] :=
  List.length_pos_iff.mp (by simpa only [hc.length] using hp)

/-- A split with ordered parameter `k` has the exact mean change given by the ordered height
counts. The bound also covers ties and splits that finish a layer. -/
theorem split_mean_of_isLayers {A : PeelingAlgorithm} (hA : A.IsLayers) {n k : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hk : event d (after d c) = .split k)
    (hq : (newCycles d c)[0]? = some q) :
    meanHeight q - meanHeight c = splitIncrement c.length (highCount c) k ∧
      |meanHeight q - meanHeight c| ≤ ((min k (c.length - k - 1) : ℕ) : ℝ) / c.length := by
  obtain ⟨j, r, q₁, q₂, hh, hp, h₁, h₂⟩ := split_profiles_of_isLayers hA hc hd hn hk
  have hhj := (hp.counts (by omega)).2
  have hkl := event_split_lt hk
  rw [Twigs.length_cons_after hd] at hkl
  have hpLen := hp.length
  have hlen₁ : q₁.length = k + 1 := by rw [h₁.length]; omega
  have hlen₂ : q₂.length = c.length - k := by rw [h₂.length, hp.length]; omega
  have h₁ne : q₁ ≠ [] := List.length_pos_iff.mp (by omega)
  have h₂ne : q₂ ≠ [] := List.length_pos_iff.mp (by omega)
  have he : meanHeight q - meanHeight c = splitIncrement c.length (highCount c) k := by
    rw [newCycles, hh, List.mergeSort_pair, hlen₁, hlen₂] at hq
    unfold splitIncrement
    rw [hhj, hp.mean (List.ne_nil_of_mem hd)]
    by_cases h : c.length - k ≤ k + 1
    · simp [h] at hq
      subst q
      rw [ite_eq_left h, h₁.mean h₁ne, hlen₁]
      push_cast
      ring
    · simp [h] at hq
      subst q
      rw [ite_eq_right h, h₂.mean h₂ne, hlen₂]
      ring
  exact ⟨he, he ▸ abs_splitIncrement_le hkl (by rw [hhj, hp.length]; omega)⟩

/-- The minimum can rise only by one, and while it stays fixed the low count cannot increase.
The counts are taken relative to each boundary’s own minimum. -/
theorem split_minOn_lowCount {A : PeelingAlgorithm} (hA : A.IsLayers) {n k : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hk : event d (after d c) = .split k)
    (hq : q ∈ peelHole d (after d c)) :
    minOn T.toRootedMap c ≤ minOn T.toRootedMap q ∧
      minOn T.toRootedMap q ≤ minOn T.toRootedMap c + 1 ∧
      (minOn T.toRootedMap q = minOn T.toRootedMap c → lowCount q ≤ lowCount c) := by
  obtain ⟨j, r, q₁, q₂, hh, hp, h₁, h₂⟩ := split_profiles_of_isLayers hA hc hd hn hk
  have hk' := event_split_lt hk
  rw [Twigs.length_cons_after hd, hp.length] at hk'
  have hold := hp.minOn (by omega)
  have hcount := (hp.counts (by omega)).1
  have key {q : List T.Dart} {a b : ℕ}
      (hnew : Profile q (T.height (T.origin d)) a b) (hpos : 0 < a + b) (hle : b ≤ r + 1) :
      minOn T.toRootedMap c ≤ minOn T.toRootedMap q ∧
        minOn T.toRootedMap q ≤ minOn T.toRootedMap c + 1 ∧
        (minOn T.toRootedMap q = minOn T.toRootedMap c → lowCount q ≤ lowCount c) := by
    rw [hold, hcount]
    by_cases hb : b = 0
    · have hqmin : minOn T.toRootedMap q = (T.height (T.origin d) : ℕ∞) + 1 := by
        have hflat : ∀ e ∈ q, T.height (T.origin e) = T.height (T.origin d) + 1 := by
          intro e he
          have hm := hnew.mem_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
          simpa [hb, List.mem_replicate, Nat.ne_of_gt (show 0 < a by omega)] using hm
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hnew.ne_nil hpos)
        rw [minOn_eq_of_lowest he (fun z hz => by rw [hflat e he, hflat z hz]), hflat e he]
        norm_cast
      rw [hqmin]
      refine ⟨le_self_add, le_rfl, ?_⟩
      intro he
      have hh : ((T.height (T.origin d) + 1 : ℕ) : ℕ∞) =
          (T.height (T.origin d) : ℕ∞) := by exact_mod_cast he
      have hf : T.height (T.origin d) + 1 = T.height (T.origin d) := by exact_mod_cast hh
      omega
    · have hb' : 0 < b := Nat.pos_of_ne_zero hb
      rw [hnew.minOn hb', (hnew.counts hb').1]
      exact ⟨le_rfl, le_self_add, fun _ => hle⟩
  rw [hh] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact key h₁ (by omega) (by omega)
  · obtain rfl := List.mem_singleton.mp hq
    exact key h₂ (by omega) (by omega)

/-- The orientation retaining the arc of perimeter `m-1` starting after the peeled dart omits
one low vertex. Either the layer completes or its low count drops by exactly one. -/
theorem split_omit_one_low {A : PeelingAlgorithm} (hA : A.IsLayers) {n : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hm : 4 ≤ c.length)
    (hk : event d (after d c) = .split (c.length - 2))
    (hq : (newCycles d c)[0]? = some q) :
    minOn T.toRootedMap q = minOn T.toRootedMap c →
      lowCount q + 1 = lowCount c := by
  obtain ⟨j, r, q₁, q₂, hh, hp, h₁, h₂⟩ := split_profiles_of_isLayers hA hc hd hn hk
  have hcLen := hp.length
  have h₁len : q₁.length = c.length - 1 := by rw [h₁.length]; omega
  have h₂len : q₂.length = 2 := by rw [h₂.length]; omega
  rw [newCycles, hh, List.mergeSort_pair, h₁len, h₂len] at hq
  simp [show 2 ≤ c.length - 1 by omega] at hq
  subst q
  have h₁' : Profile q₁ (T.height (T.origin d)) j r := by
    simpa only [min_eq_left (by omega : j ≤ c.length - 2 + 1),
      show c.length - 2 + 1 - j = r by omega] using h₁
  intro he
  rw [hp.minOn (by omega)] at he
  have hr : 0 < r := by
    by_contra! hnr
    have hhj : 0 < j := by omega
    obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ (h₁'.ne_nil (by omega))
    have hflat : ∀ a ∈ q₁, T.height (T.origin a) = T.height (T.origin d) + 1 := by
      intro a ha
      have hm' := h₁'.mem_iff.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      simpa [show r = 0 by omega, List.mem_replicate, hhj.ne'] using hm'
    rw [minOn_eq_of_lowest hem (fun a ha => by rw [hflat e hem, hflat a ha]), hflat e hem] at he
    have hf : T.height (T.origin d) + 1 = T.height (T.origin d) := by exact_mod_cast he
    omega
  rw [(h₁'.counts hr).1, (hp.counts (by omega)).1]

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
