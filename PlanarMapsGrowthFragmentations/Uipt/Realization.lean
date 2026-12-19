/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.DartLimit

/-!
# Realization of consistent balls of triangulations
-/

@[expose] public section

open Set Filter

namespace PlanarMapsGrowthFragmentations.UIPT

open RootedMap

private abbrev faceDarts (T : RootedMap) (d : T.Dart) : Set T.Dart :=
  {e | T.leftFace e = T.leftFace d}

private theorem face_cycle {T : RootedMap} {d e : T.Dart} :
    e ∈ faceDarts T d ↔ T.face.SameCycle d e :=
  ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound h).symm⟩

private theorem face_isCycleOn (T : RootedMap) (d : T.Dart) :
    T.face.IsCycleOn (faceDarts T d) := by
  refine ⟨⟨?_, T.face.injective.injOn, ?_⟩, ?_⟩
  · intro e he
    exact face_cycle.mpr (face_cycle.mp he).apply_right
  · intro e he
    exact ⟨T.face.symm e, face_cycle.mpr (face_cycle.mp he).symm_apply_right,
      T.face.apply_symm_apply e⟩
  · intro e he a ha
    exact (face_cycle.mp he).symm.trans (face_cycle.mp ha)

private theorem face_steps_dist (T : RootedMap) (d : T.Dart) (n : ℕ) :
    T.graph.dist (origin T.root) (origin ((T.face ^ n) d)) ≤
      T.graph.dist (origin T.root) (origin d) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let a := (T.face ^ n) d
    have h : origin (T.face a) = origin (T.edge a) :=
      Quotient.sound ((Equiv.Perm.SameCycle.refl T.vertex (T.edge a)).apply_left)
    change T.graph.dist (origin T.root) (origin (T.face a)) ≤ _
    rw [h]
    change T.graph.dist (origin T.root) (origin a) ≤ _ at ih
    have hstep := graph_dist_edge T a
    have ht := (reachable_origin T a).dist_triangle_left (origin (T.edge a))
    omega

private theorem faceDarts_near {T : RootedMap} {d : T.Dart} {s k : ℕ}
    (h : d ∈ near T s) (hk : (faceDarts T d).ncard = k) (hkpos : 0 < k) :
    faceDarts T d ⊆ near T (s + k) := by
  classical
  have hf := finite_of_ncard_pos (hk ▸ hkpos : 0 < (faceDarts T d).ncard)
  let b := hf.toFinset
  have hcycle : T.face.IsCycleOn (b : Set T.Dart) := by
    simpa only [b, Finite.coe_toFinset] using face_isCycleOn T d
  intro e he
  obtain ⟨j, hj, rfl⟩ := hcycle.exists_pow_eq
    (show d ∈ b by simp [b, faceDarts]) (show e ∈ b by simpa [b] using he)
  have hc : b.card = k := (ncard_eq_toFinset_card _ hf).symm.trans hk
  exact (face_steps_dist T d j).trans (Nat.add_le_add h (hj.trans_eq hc).le)

private theorem face_image {T U : RootedMap} {r : ℕ} (f : BallIso r T U) {d : T.Dart}
    (hf : (faceDarts T d).Finite)
    (hn : ∀ a ∈ faceDarts T d, a ∈ near T r ∧ T.edge a ∈ near T r) :
    f.darts '' faceDarts T d = faceDarts U (f.darts d) := by
  let S := faceDarts T d
  have hc := face_isCycleOn T d
  have hm : ∀ a ∈ S, f.darts (T.face a) = U.face (f.darts a) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := hn a ha
    have he := (f.edge a h₁ (T.edge a) h₂).mp rfl
    change f.darts (T.vertex (T.edge a)) = U.vertex (U.edge (f.darts a))
    rw [f.vertex _ h₂, he]
  have hi : BijOn U.face (f.darts '' S) (f.darts '' S) := by
    refine ⟨?_, U.face.injective.injOn, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨T.face a, hc.1.mapsTo ha, hm a ha⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hc.1.surjOn ha
      exact ⟨f.darts b, ⟨b, hb, rfl⟩, (hm b hb).symm⟩
  have hd : d ∈ S := rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := hc.exists_pow_eq' hf hd ha
    have hpow (n : ℕ) : f.darts ((T.face ^ n) d) = (U.face ^ n) (f.darts d) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hm _ (hc.1.mapsTo.perm_pow _ hd), ih]
    exact face_cycle.mpr ⟨n, by rw [zpow_natCast, hpow]⟩
  · intro a ha
    obtain ⟨n, rfl⟩ := face_cycle.mp ha
    exact (hi.perm_zpow n).mapsTo ⟨d, hd, rfl⟩

private theorem face_image_of_card {T U : RootedMap} {s k r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (hd : d ∈ near T s) (hk : (faceDarts T d).ncard = k) (hkpos : 0 < k)
    (hr : s + k + 1 ≤ r) :
    f.darts '' faceDarts T d = faceDarts U (f.darts d) := by
  apply face_image f (finite_of_ncard_pos (hk ▸ hkpos : 0 < (faceDarts T d).ncard))
  intro e he
  have hh := faceDarts_near hd hk hkpos he
  exact ⟨near_mono (by omega : s + k ≤ r) hh, near_mono hr (edge_near_succ hh)⟩

private theorem boundary_near {T : Triangulation} {p : ℕ} (hp : T.perimeter = p) :
    faceDarts T.toRootedMap (T.edge T.root) ⊆ near T.toRootedMap (1 + p) :=
  faceDarts_near (edge_near_succ (root_near _ 0)) hp (hp ▸ T.perimeter_pos)

private theorem boundary_image {T : Triangulation} {U : RootedMap} {r p : ℕ}
    (f : BallIso r T.toRootedMap U) (hp : T.perimeter = p) (hr : p + 2 ≤ r) :
    f.darts '' faceDarts T.toRootedMap (T.edge T.root) = faceDarts U (U.edge U.root) := by
  have hroot : T.root ∈ near T.toRootedMap r := root_near _ _
  have hedge := edge_near_succ (root_near T.toRootedMap 0)
  have he : f.darts (T.edge T.root) = U.edge U.root := by
    rw [← f.root]
    exact ((f.edge _ hroot _ (near_mono (by omega : 0 + 1 ≤ r) hedge)).mp rfl).symm
  rw [← he]
  exact face_image_of_card f hedge hp (hp ▸ T.perimeter_pos) (by omega)

private theorem perimeter_eq {T : Triangulation} {U : RootedMap} {r p : ℕ}
    (f : BallIso r T.toRootedMap U) (hp : T.perimeter = p) (hr : p + 2 ≤ r) :
    U.perimeter = p := by
  change (faceDarts U (U.edge U.root)).ncard = p
  rw [← boundary_image f hp hr, (f.bij.injOn.mono
    ((boundary_near hp).trans (near_mono (by omega)))).ncard_image]
  exact hp

private theorem simple_transfer {T : Triangulation} {U : RootedMap} {r p : ℕ}
    (f : BallIso r T.toRootedMap U) (hp : T.perimeter = p) (hr : p + 2 ≤ r) :
    InjOn U.origin (faceDarts U (U.edge U.root)) := by
  rw [← boundary_image f hp hr]
  rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ h
  have hdn := near_mono (by omega : 1 + p ≤ r) (boundary_near hp hd)
  have hen := near_mono (by omega : 1 + p ≤ r) (boundary_near hp he)
  exact congrArg f.darts (T.simple hd he ((f.origin_eq_iff hdn hen).mp h))

private theorem triangle_transfer {T : Triangulation} {U : RootedMap} {s r p : ℕ}
    (f : BallIso r T.toRootedMap U) (hp : T.perimeter = p)
    (hr : p + 2 ≤ r) (hs : s + 4 ≤ r) {d : U.Dart} (hd : d ∈ near U s)
    (he : U.leftFace d ≠ U.externalFace) : (faceDarts U d).ncard = 3 := by
  have hds := f.symm.mapsTo_near (show s ≤ r by omega) hd
  have heq : f.darts (f.symm.darts d) = d := f.darts_symm_apply (near_mono (by omega : s ≤ r) hd)
  have hne : T.toRootedMap.leftFace (f.symm.darts d) ≠ T.toRootedMap.externalFace := by
    intro h
    apply he
    rw [← heq]
    exact (boundary_image f hp hr).subset ⟨_, h, rfl⟩
  have hcard := T.triangle _ hne
  change (faceDarts T.toRootedMap (f.symm.darts d)).ncard = 3 at hcard
  rw [← heq, ← face_image_of_card f hds hcard (by omega) (by omega)]
  exact ((f.bij.injOn.mono ((faceDarts_near hds hcard (by omega)).trans
    (near_mono (by omega)))).ncard_image).trans hcard

/-- Compatible balls of finite triangulations of a fixed polygon are realized by a locally
finite, planar triangulation of that polygon. The condition at stage `i` uses agreement at
radius `i + 1` so that both ends of each edge meeting the radius-`i` ball are available. -/
theorem exists_triangulation_of_agree {p : ℕ} (T : ℕ → Triangulation)
    (hp : ∀ i, (T i).perimeter = p) (hfin : ∀ i, Finite (T i).Dart)
    (hcompat : ∀ i, (T i).toRootedMap.AgreeUpTo (i + 1) (T (i + 1)).toRootedMap) :
    ∃ U : Triangulation, U.perimeter = p ∧ ∀ i, (T i).toRootedMap.AgreeUpTo i U.toRootedMap := by
  classical
  let f (i : ℕ) := Classical.choice (BallIso.nonempty_iff.mpr (hcompat i))
  let R := DartLimit.rootedMap f
  have hball (i : ℕ) : (T i).toRootedMap.AgreeUpTo i R := DartLimit.agree f i
  obtain ⟨b⟩ := BallIso.nonempty_iff.mpr (hball (p + 2))
  have hr := perimeter_eq b (hp _) le_rfl
  have hs := simple_transfer b (hp _) le_rfl
  have ht (d : R.Dart) (hd : R.leftFace d ≠ R.externalFace) : (faceDarts R d).ncard = 3 := by
    let s := R.graph.dist (origin R.root) (origin d)
    let r := max (s + 4) (p + 2)
    obtain ⟨g⟩ := BallIso.nonempty_iff.mpr (hball r)
    exact triangle_transfer g (hp r) (le_max_right _ _) (le_max_left _ _)
      (show d ∈ near R s from Nat.le_refl _) hd
  have hplan : R.IsPlanar := by
    intro r
    have := hfin r
    exact ⟨(T r).toRootedMap, Counting.finitePlanar_of_isPlanar (T r).planar,
      (agreeUpTo_equivalence r).symm (hball r)⟩
  have hpos : 0 < R.perimeter := hr.symm ▸ ((hp 0) ▸ (T 0).perimeter_pos)
  exact ⟨⟨R, hpos, hs, ht, hplan⟩, hr, hball⟩

/-- Realizing compatible balls from maps whose volumes diverge gives an infinite triangulation. -/
theorem exists_infinite_triangulation_of_agree {p : ℕ} (T : ℕ → Triangulation)
    (hp : ∀ i, (T i).perimeter = p) (hfin : ∀ i, Finite (T i).Dart)
    (hcompat : ∀ i, (T i).toRootedMap.AgreeUpTo (i + 1) (T (i + 1)).toRootedMap)
    (hvol : Tendsto (fun i => (T i).innerVertices) atTop atTop) :
    ∃ U : Triangulation, ¬ Finite U.Dart ∧ U.perimeter = p ∧
      ∀ i, (T i).toRootedMap.AgreeUpTo i U.toRootedMap := by
  obtain ⟨U, hUp, hU⟩ := exists_triangulation_of_agree T hp hfin hcompat
  refine ⟨U, ?_, hUp, hU⟩
  intro h
  have := h
  obtain ⟨r, hr⟩ := Counting.exists_full_radius U.toRootedMap
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hvol.eventually_gt_atTop U.innerVertices)
  let j := max i r
  have hfull (d : U.Dart) :
      U.toRootedMap.graph.dist (origin U.root) (origin d) ≤ j := (hr d).trans (le_max_right _ _)
  obtain ⟨e⟩ := Counting.mapIso_of_agreeUpTo hfull ((agreeUpTo_equivalence j).symm (hU j))
  exact (hi j (le_max_left _ _)).ne e.innerVertices


end PlanarMapsGrowthFragmentations.UIPT
