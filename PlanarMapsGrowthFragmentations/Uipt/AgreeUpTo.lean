/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.MapIso

/-!
# Local agreement of rooted dart maps
-/

@[expose] public section

open Function Set

namespace PlanarMapsGrowthFragmentations
namespace UIPT

open RootedMap

/-- Darts whose origins lie within the given radius of the root origin. -/
abbrev near (T : RootedMap) (r : ℕ) : Set T.Dart :=
  {d | T.graph.dist (origin T.root) (origin d) ≤ r}

/-- The dart sets of the balls increase with the radius. -/
theorem near_mono {T : RootedMap} {r s : ℕ} (hrs : r ≤ s) : near T r ⊆ near T s :=
  fun _ hd => Nat.le_trans hd hrs

private theorem origin_vertex {T : RootedMap} (d : T.Dart) :
    origin (T.vertex d) = origin d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl T.vertex d).apply_left)

/-- The inverse rotation preserves the origin of a dart. -/
theorem origin_vertex_symm {T : RootedMap} (d : T.Dart) :
    origin (T.vertex.symm d) = origin d := by
  simpa using (origin_vertex (T.vertex.symm d)).symm

/-- The whole vertex rotation stays inside the ball. -/
theorem vertex_near {T : RootedMap} {r : ℕ} {d : T.Dart} (h : d ∈ near T r) :
    T.vertex d ∈ near T r := by
  simpa only [near, mem_ofPred_eq, origin_vertex] using h

/-- The root dart is present at every radius. -/
theorem root_near (T : RootedMap) (r : ℕ) : T.root ∈ near T r := by
  simp [near]

private theorem reachable_edge (T : RootedMap) (d : T.Dart) :
    T.graph.Reachable (origin d) (origin (T.edge d)) := by
  by_cases h : origin d = origin (T.edge d)
  · rw [← h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨h, Or.inl ⟨d, rfl, rfl⟩⟩)

/-- The root origin reaches the origin of each dart by a graph walk. -/
theorem reachable_origin (T : RootedMap) (d : T.Dart) :
    T.graph.Reachable (origin T.root) (origin d) := by
  have aux (g : Equiv.Perm T.Dart) (hg : g ∈ Subgroup.closure {T.edge, T.vertex}) :
      ∀ a, T.graph.Reachable (origin a) (origin (g a)) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases (show g = T.edge ∨ g = T.vertex by simpa using hg) with rfl | rfl
      · exact reachable_edge T
      · intro a
        rw [origin_vertex]
    | one => intro a; exact SimpleGraph.Reachable.refl _
    | mul x y _ _ hx hy => exact fun a => (hy a).trans (hx (y a))
    | inv x _ hx => intro a; simpa using (hx (x.symm a)).symm
  obtain ⟨g, hg, rfl⟩ := T.connected d
  exact aux g hg T.root

/-- The other dart of an edge lies at most one radius farther from the root. -/
theorem edge_near_succ {T : RootedMap} {r : ℕ} {d : T.Dart} (hd : d ∈ near T r) :
    T.edge d ∈ near T (r + 1) := by
  by_cases h : origin d = origin (T.edge d)
  · simpa only [near, mem_ofPred_eq, ← h] using le_trans hd (Nat.le_succ r)
  · have ha : T.graph.Adj (origin d) (origin (T.edge d)) :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl ⟨d, rfl, rfl⟩⟩
    have hh := (reachable_origin T d).dist_triangle_left (origin (T.edge d))
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at hh
    exact hh.trans (Nat.add_le_add_right hd 1)

/-- Crossing an edge moves its origin by graph distance at most one. -/
theorem graph_dist_edge (T : RootedMap) (d : T.Dart) :
    T.graph.dist (origin d) (origin (T.edge d)) ≤ 1 := by
  by_cases h : origin d = origin (T.edge d)
  · simp [← h]
  · have hh : T.graph.Adj (origin d) (origin (T.edge d)) :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl ⟨d, rfl, rfl⟩⟩
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr hh).le

/-- A witness to local agreement, retaining the dart map for restriction to smaller balls. -/
structure BallIso (r : ℕ) (T U : RootedMap) where
  darts : T.Dart → U.Dart
  bij : BijOn darts (near T r) (near U r)
  root : darts T.root = U.root
  vertex : ∀ d ∈ near T r, darts (T.vertex d) = U.vertex (darts d)
  edge : ∀ d ∈ near T r, ∀ e ∈ near T r, T.edge d = e ↔ U.edge (darts d) = darts e

namespace BallIso

variable {T U V : RootedMap} {r : ℕ}

/-- The witnesses to agreement can be extracted from the frozen existential definition. -/
theorem nonempty_iff : Nonempty (BallIso r T U) ↔ T.AgreeUpTo r U :=
  ⟨fun ⟨f⟩ => ⟨f.darts, f.bij, f.root, f.vertex, f.edge⟩,
    fun ⟨f, hb, hr, hv, he⟩ => ⟨⟨f, hb, hr, hv, he⟩⟩⟩

/-- Reverse a rooted ball isomorphism by inverting its restriction to the ball. -/
noncomputable def symm (f : BallIso r T U) : BallIso r U T := by
  letI : Nonempty T.Dart := ⟨T.root⟩
  let g := invFunOn f.darts (near T r)
  have hg := f.bij.surjOn.mapsTo_invFunOn
  have hleft := f.bij.injOn.leftInvOn_invFunOn
  have hright := f.bij.surjOn.rightInvOn_invFunOn
  refine ⟨g, ⟨hg, hright.injOn, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    exact ⟨f.darts d, f.bij.mapsTo hd, hleft hd⟩
  · rw [← f.root]
    exact hleft (root_near T r)
  · intro d hd
    apply f.bij.injOn (hg (vertex_near hd)) (vertex_near (hg hd))
    rw [hright (vertex_near hd), f.vertex _ (hg hd), hright hd]
  · intro d hd e he
    simpa only [hright hd, hright he] using (f.edge _ (hg hd) _ (hg he)).symm

/-- Compose two rooted ball isomorphisms at the same radius. -/
def trans (f : BallIso r T U) (g : BallIso r U V) : BallIso r T V where
  darts := g.darts ∘ f.darts
  bij := g.bij.comp f.bij
  root := by simp [f.root, g.root]
  vertex d hd := by simp only [Function.comp_apply, f.vertex d hd, g.vertex _ (f.bij.mapsTo hd)]
  edge d hd e he := (f.edge d hd e he).trans (g.edge _ (f.bij.mapsTo hd) _ (f.bij.mapsTo he))

private theorem vertex_symm (f : BallIso r T U) {d : T.Dart} (hd : d ∈ near T r) :
    f.darts (T.vertex.symm d) = U.vertex.symm (f.darts d) := by
  apply U.vertex.injective
  have h : T.vertex.symm d ∈ near T r := by
    simpa only [near, mem_ofPred_eq, origin_vertex_symm] using hd
  rw [← f.vertex _ h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Local dart maps preserve equality of origins. -/
theorem origin_eq (f : BallIso r T U) {d e : T.Dart} (hd : d ∈ near T r)
    (h : origin d = origin e) : origin (f.darts d) = origin (f.darts e) := by
  have hp (n : ℕ) :
      f.darts ((T.vertex ^ n) d) = (U.vertex ^ n) (f.darts d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.vertex, ih]
      have heq : origin ((T.vertex ^ n) d) = origin d :=
        Quotient.sound ((Equiv.Perm.SameCycle.refl T.vertex d).pow_left)
      simpa only [near, mem_ofPred_eq, heq] using hd
  have hn (n : ℕ) :
      f.darts ((T.vertex.symm ^ n) d) = (U.vertex.symm ^ n) (f.darts d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.vertex_symm, ih]
      have heq : origin ((T.vertex.symm ^ n) d) = origin d := by
        apply Quotient.sound
        change T.vertex.SameCycle (((T.vertex⁻¹) ^ n) d) d
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        exact (Equiv.Perm.SameCycle.refl T.vertex d).zpow_left
      simpa only [near, mem_ofPred_eq, heq] using hd
  obtain ⟨i, rfl⟩ := (Quotient.exact h : T.vertex.SameCycle d e)
  apply Quotient.sound
  refine ⟨i, ?_⟩
  cases i with
  | ofNat n => exact (hp n).symm
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact (hn (n + 1)).symm

/-- An adjacency has a representative dart in the specified direction. -/
theorem adj_darts {x y : T.Vertex} (h : T.graph.Adj x y) :
    ∃ d : T.Dart, origin d = x ∧ origin (T.edge d) = y := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
  · exact h
  · obtain ⟨d, hd, he⟩ := h
    exact ⟨T.edge d, he, by rw [T.edge_edge, hd]⟩

private theorem dist_le_length (f : BallIso r T U) {x y : T.Vertex}
    (w : T.graph.Walk x y) (hx : x = origin T.root) (hw : w.length ≤ r)
    {d : T.Dart} (hd : origin d = y) :
    U.graph.dist (origin U.root) (origin (f.darts d)) ≤ w.length := by
  induction w using SimpleGraph.Walk.concatRec generalizing d with
  | Hnil =>
    have h := f.origin_eq (root_near T r) (hx.symm.trans hd.symm)
    rw [f.root] at h
    simp [← h]
  | Hconcat w h ih =>
    rw [SimpleGraph.Walk.length_concat] at hw ⊢
    obtain ⟨a, ha, hb⟩ := adj_darts h
    have hnear : a ∈ near T r := by
      rw [mem_ofPred_eq, ha, ← hx]
      exact (SimpleGraph.dist_le w).trans (by omega)
    have hnear' : T.edge a ∈ near T r := by
      rw [mem_ofPred_eq, hb, ← hx]
      exact (SimpleGraph.dist_le (w.concat h)).trans
        (by rwa [SimpleGraph.Walk.length_concat])
    have he := (f.edge a hnear (T.edge a) hnear').mp rfl
    have ho := f.origin_eq hnear' (hb.trans hd.symm)
    rw [← ho, ← he]
    have hstep : U.graph.dist (origin (f.darts a)) (origin (U.edge (f.darts a))) ≤ 1 := by
      by_cases hEq : origin (f.darts a) = origin (U.edge (f.darts a))
      · simp [← hEq]
      · have ha' : U.graph.Adj (origin (f.darts a)) (origin (U.edge (f.darts a))) :=
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hEq, Or.inl ⟨f.darts a, rfl, rfl⟩⟩
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr ha').le
    have hdist := (reachable_origin U (f.darts a)).dist_triangle_left
      (origin (U.edge (f.darts a)))
    have hprev := ih hx (by omega) ha
    omega

/-- A ball isomorphism maps darts at a smaller radius into that radius. -/
theorem mapsTo_near (f : BallIso r T U) {s : ℕ} (hs : s ≤ r) :
    MapsTo f.darts (near T s) (near U s) := by
  intro d hd
  obtain ⟨w, hw⟩ := (reachable_origin T d).exists_walk_length_eq_dist
  have hws : w.length ≤ s := hw.trans_le hd
  exact (f.dist_le_length w rfl (hws.trans hs) rfl).trans hws

/-- The inverse sends images of darts in the ball back to those darts. -/
theorem symm_darts_apply (f : BallIso r T U) {d : T.Dart} (hd : d ∈ near T r) :
    f.symm.darts (f.darts d) = d := by
  have : Nonempty T.Dart := ⟨T.root⟩
  exact f.bij.injOn.leftInvOn_invFunOn hd

/-- The forward map sends inverse images of darts in the target ball back to those darts. -/
theorem darts_symm_apply (f : BallIso r T U) {d : U.Dart} (hd : d ∈ near U r) :
    f.darts (f.symm.darts d) = d := by
  have : Nonempty T.Dart := ⟨T.root⟩
  exact f.bij.surjOn.rightInvOn_invFunOn hd

/-- Inside a ball, the local dart map also reflects equality of origins. -/
theorem origin_eq_iff (f : BallIso r T U) {d e : T.Dart} (hd : d ∈ near T r)
    (he : e ∈ near T r) : origin (f.darts d) = origin (f.darts e) ↔ origin d = origin e :=
  ⟨fun h => by
    simpa only [f.symm_darts_apply hd, f.symm_darts_apply he] using
      f.symm.origin_eq (f.bij.mapsTo hd) h, f.origin_eq hd⟩

/-- A ball isomorphism preserves the distance to the root origin. -/
theorem dist_eq (f : BallIso r T U) {d : T.Dart} (hd : d ∈ near T r) :
    U.graph.dist (origin U.root) (origin (f.darts d)) =
      T.graph.dist (origin T.root) (origin d) := by
  have h₁ : d ∈ near T (T.graph.dist (origin T.root) (origin d)) := Nat.le_refl _
  have h₂ : f.darts d ∈ near U (U.graph.dist (origin U.root) (origin (f.darts d))) :=
    Nat.le_refl _
  apply le_antisymm (f.mapsTo_near hd h₁)
  have h := f.symm.mapsTo_near (f.bij.mapsTo hd) h₂
  change T.graph.dist (origin T.root) (origin (f.symm.darts (f.darts d))) ≤
    U.graph.dist (origin U.root) (origin (f.darts d)) at h
  simpa only [f.symm_darts_apply hd] using h

/-- A rooted ball isomorphism restricts to any smaller radius. -/
noncomputable def restrict (f : BallIso r T U) {s : ℕ} (hs : s ≤ r) : BallIso s T U := by
  letI : Nonempty T.Dart := ⟨T.root⟩
  have hT : near T s ⊆ near T r := fun _ h => le_trans h hs
  have hU : near U s ⊆ near U r := fun _ h => le_trans h hs
  refine ⟨f.darts, ⟨mapsTo_near f hs, f.bij.injOn.mono hT, ?_⟩, f.root, ?_, ?_⟩
  · intro d hd
    exact ⟨f.symm.darts d, mapsTo_near f.symm hs hd,
      f.bij.surjOn.rightInvOn_invFunOn (hU hd)⟩
  · exact fun d hd => f.vertex d (hT hd)
  · exact fun d hd e he => f.edge d (hT hd) e (hT he)

end BallIso

/-- A property propagates throughout a ball if it holds at the root and is closed under
rotation and under crossing the edges with both ends in the ball. -/
theorem near_induction {T : RootedMap} {r : ℕ} {P : T.Dart → Prop}
    (hroot : P T.root)
    (hvertex : ∀ {d e}, d ∈ near T r → T.vertex.SameCycle d e → P d → P e)
    (hedge : ∀ {d}, d ∈ near T r → T.edge d ∈ near T r → P d → P (T.edge d))
    {d : T.Dart} (hd : d ∈ near T r) : P d := by
  obtain ⟨w, hw⟩ := (reachable_origin T d).exists_walk_length_eq_dist
  have aux {x y : T.Vertex} (w : T.graph.Walk x y) (hx : x = origin T.root)
      (hw : w.length ≤ r) {a : T.Dart} (ha : origin a = y) : P a := by
    induction w using SimpleGraph.Walk.concatRec generalizing a with
    | Hnil => exact hvertex (root_near T r) (Quotient.exact (hx.symm.trans ha.symm)) hroot
    | Hconcat w h ih =>
      rw [SimpleGraph.Walk.length_concat] at hw
      obtain ⟨b, hb, hb'⟩ := BallIso.adj_darts h
      have hnear : b ∈ near T r := by
        rw [mem_ofPred_eq, hb, ← hx]
        exact (SimpleGraph.dist_le w).trans (by omega)
      have hnear' : T.edge b ∈ near T r := by
        rw [mem_ofPred_eq, hb', ← hx]
        exact (SimpleGraph.dist_le (w.concat h)).trans
          (by rwa [SimpleGraph.Walk.length_concat])
      exact hvertex hnear' (Quotient.exact (hb'.trans ha.symm))
        (hedge hnear hnear' (ih hx (by omega) hb))
  exact aux w rfl (hw.trans_le hd) rfl

/-- Local agreement at a fixed radius is an equivalence relation. -/
theorem agreeUpTo_equivalence (r : ℕ) :
    Equivalence (fun T U : RootedMap => T.AgreeUpTo r U) where
  refl T := Counting.agreeUpTo_self T r
  symm h := by
    obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
    exact BallIso.nonempty_iff.mp ⟨f.symm⟩
  trans h₁ h₂ := by
    obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h₁
    obtain ⟨g⟩ := BallIso.nonempty_iff.mpr h₂
    exact BallIso.nonempty_iff.mp ⟨f.trans g⟩

/-- Agreement at a larger radius implies agreement at a smaller radius. -/
theorem agreeUpTo_mono {T U : RootedMap} {r s : ℕ} (hs : s ≤ r)
    (h : T.AgreeUpTo r U) : T.AgreeUpTo s U := by
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
  exact BallIso.nonempty_iff.mp ⟨f.restrict hs⟩

end UIPT
end PlanarMapsGrowthFragmentations
