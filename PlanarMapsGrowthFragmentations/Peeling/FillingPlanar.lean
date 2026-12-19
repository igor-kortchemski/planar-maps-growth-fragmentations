/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingExists
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo

/-!
# Planarity of infinite submaps and existence of the fillings

A submap of a planar map, finite or infinite, is planar (`IsSubmap.isPlanar`): a ball of the submap
is carried by a ball of the map, which is also a ball of a finite planar map `T'`, and the submap of
`T'` with the corresponding edges is a finite planar map. Hence every hole of a reachable state has
a filling (`IsRegions.exists_filling`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles UIPT PercolationLooptrees.Proofs.SubmapPlanar

/-! ## Balls -/

/-- A dart at distance `0` starts at the origin of the root. -/
private theorem origin_eq_of_near_zero {W : RootedMap} {x : W.Dart} (hx : x ∈ near W 0) :
    W.origin W.root = W.origin x :=
  (reachable_origin W x).dist_eq_zero_iff.mp (Nat.le_zero.mp hx)

/-- A dart at distance at most `k + 1` starts at an end of an edge which starts at distance at most
`k`. -/
private theorem exists_near_of_near_succ {W : RootedMap} {k : ℕ} {x : W.Dart}
    (hx : x ∈ near W (k + 1)) :
    ∃ y ∈ near W k, W.origin y = W.origin x ∨ W.origin (W.edge y) = W.origin x := by
  obtain ⟨w, hw⟩ := (reachable_origin W x).exists_walk_length_eq_dist
  have aux {a b : W.Vertex} (w : W.graph.Walk a b) (ha : a = W.origin W.root)
      (hl : w.length ≤ k + 1) (hb : b = W.origin x) :
      ∃ y ∈ near W k, W.origin y = W.origin x ∨ W.origin (W.edge y) = W.origin x := by
    induction w using SimpleGraph.Walk.concatRec with
    | Hnil => exact ⟨W.root, root_near W k, Or.inl (ha.symm.trans hb)⟩
    | Hconcat w h _ =>
      rw [SimpleGraph.Walk.length_concat] at hl
      obtain ⟨y, hy, hy'⟩ := BallIso.adj_darts h
      refine ⟨y, ?_, Or.inr (hy'.trans hb)⟩
      change W.graph.dist (W.origin W.root) (W.origin y) ≤ k
      rw [hy, ← ha]
      exact (SimpleGraph.dist_le w).trans (by omega)
  exact aux w rfl (hw.trans_le hx) rfl

private theorem near_of_origin_eq {W : RootedMap} {k : ℕ} {x y : W.Dart} (hx : x ∈ near W k)
    (h : W.origin x = W.origin y) : y ∈ near W k := by
  change W.graph.dist (W.origin W.root) (W.origin y) ≤ k
  rw [← h]
  exact hx

/-- The distances in a submap are at least those in the map. -/
private theorem IsSubmap.near_of_near {U T : RootedMap} {i : U.Dart → T.Dart}
    (hi : IsSubmap U T i) (k : ℕ) : ∀ x ∈ near U k,
      i x ∈ near T (T.graph.dist (T.origin T.root) (T.origin (i U.root)) + k) := by
  induction k with
  | zero =>
    intro x hx
    exact near_of_origin_eq (Nat.le_refl _ : i U.root ∈ near T _)
      (hi.origin_eq_iff.mp (origin_eq_of_near_zero hx))
  | succ k ih =>
    intro x hx
    obtain ⟨y, hy, h | h⟩ := exists_near_of_near_succ hx
    · exact near_of_origin_eq (near_mono (Nat.le_succ _) (ih y hy)) (hi.origin_eq_iff.mp h)
    · have hh := edge_near_succ (ih y hy)
      rw [← hi.edge] at hh
      exact near_of_origin_eq hh (hi.origin_eq_iff.mp h)

/-! ## Planarity of a submap -/

/-- **A submap of a planar map, finite or infinite, is planar.** -/
theorem IsSubmap.isPlanar {U T : RootedMap} {i : U.Dart → T.Dart} (hi : IsSubmap U T i)
    (hT : T.IsPlanar) : U.IsPlanar := by
  intro r
  let R := T.graph.dist (T.origin T.root) (T.origin (i U.root)) + (r + 1)
  obtain ⟨T', hT', hag⟩ := hT R
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr hag
  have : Finite T'.Dart := hT'.1
  -- The edges of `U` with an end in the ball.
  let M : Set U.Dart := {x | x ∈ near U r ∨ U.edge x ∈ near U r}
  have hNM {x : U.Dart} (hx : x ∈ near U r) : x ∈ M := Or.inl hx
  have hME {x : U.Dart} (hx : x ∈ M) : U.edge x ∈ M :=
    hx.elim (fun h => Or.inr (by rwa [U.edge_edge])) Or.inl
  have hMr {x : U.Dart} (hx : x ∈ M) : x ∈ near U (r + 1) := by
    rcases hx with hx | hx
    · exact near_mono (Nat.le_succ r) hx
    · simpa only [U.edge_edge] using edge_near_succ hx
  have hMT {x : U.Dart} (hx : x ∈ M) : i x ∈ near T R := hi.near_of_near _ x (hMr hx)
  let j (x : U.Dart) : T'.Dart := f.darts (i x)
  have hjinj {x y : U.Dart} (hx : x ∈ M) (hy : y ∈ M) (h : j x = j y) : x = y :=
    hi.injective (f.bij.injOn (hMT hx) (hMT hy) h)
  have hjedge {x : U.Dart} (hx : x ∈ M) : j (U.edge x) = T'.edge (j x) := by
    refine ((f.edge _ (hMT hx) _ (hMT (hME hx))).mp ?_).symm
    exact (hi.edge x).symm
  have hjorigin {x y : U.Dart} (hx : x ∈ M) (hy : y ∈ M) :
      T'.origin (j x) = T'.origin (j y) ↔ U.origin x = U.origin y :=
    (f.origin_eq_iff (hMT hx) (hMT hy)).trans hi.origin_eq_iff.symm
  let S : Set T'.Dart := j '' M
  have hS : ∀ x ∈ S, T'.edge x ∈ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨U.edge x, hME hx, hjedge hx⟩
  have hroot : U.root ∈ M := hNM (root_near U r)
  let φ (x : U.Dart) : S :=
    if hx : x ∈ M then ⟨j x, x, hx, rfl⟩ else ⟨j U.root, U.root, hroot, rfl⟩
  have hφ {x : U.Dart} (hx : x ∈ M) : (φ x : T'.Dart) = j x :=
    congrArg Subtype.val (dite_eq_left hx)
  have hφs (s : S) : ∃ x ∈ M, φ x = s := by
    obtain ⟨_, x, hx, rfl⟩ := s
    exact ⟨x, hx, Subtype.ext (hφ hx)⟩
  let α := restrictPerm T'.edge S T'.edge_edge hS
  let σ := frPerm T'.vertex S
  have hφedge {x : U.Dart} (hx : x ∈ M) : φ (U.edge x) = α (φ x) := by
    apply Subtype.ext
    change (φ (U.edge x) : T'.Dart) = T'.edge (φ x)
    rw [hφ (hME hx), hφ hx, hjedge hx]
  have hσ {x y : U.Dart} (hx : x ∈ M) (hy : y ∈ M) :
      σ.SameCycle (φ x) (φ y) ↔ U.origin x = U.origin y := by
    rw [sameCycle_frPerm_iff, hφ hx, hφ hy, ← hjorigin hx hy]
    exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  -- The first return of the rotation of `T'` is the rotation of `U` in the ball.
  have hφvertex {x : U.Dart} (hx : x ∈ near U r) : φ (U.vertex x) = σ (φ x) := by
    have hxv : U.vertex x ∈ M := hNM (vertex_near hx)
    obtain ⟨k, hk, hkx, hmin⟩ := hi.vertex x
    have hit (m : ℕ) : T.vertex^[m] (i x) ∈ near T R ∧
        f.darts (T.vertex^[m] (i x)) = T'.vertex^[m] (j x) := by
      induction m with
      | zero => exact ⟨hMT (hNM hx), rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨vertex_near ih.1, by rw [f.vertex _ ih.1, ih.2]⟩
    have hk' : T'.vertex^[k] (j x) = j (U.vertex x) := by rw [← (hit k).2, hkx]
    apply Subtype.ext
    change (φ (U.vertex x) : T'.Dart) =
      PercolationLooptrees.firstReturn T'.vertex S (φ x)
    rw [hφ hxv, hφ (hNM hx), firstReturn_eq_iterate hk (hk' ▸ ⟨_, hxv, rfl⟩) ?_, hk']
    rintro m hm hmk ⟨z, hz, he⟩
    refine hmin m hm hmk ⟨z, f.bij.injOn (hMT hz) (hit m).1 ?_⟩
    rw [(hit m).2]
    exact he
  have hconn (s : S) : ∃ g ∈ Subgroup.closure {α, σ}, g (φ U.root) = s := by
    let K := Subgroup.closure {α, σ}
    have hαK : α ∈ K := Subgroup.subset_closure (by simp)
    have hσK : σ ∈ K := Subgroup.subset_closure (by simp)
    have hnear {x : U.Dart} (hx : x ∈ near U r) : ∃ g ∈ K, g (φ U.root) = φ x := by
      refine near_induction (P := fun x => ∃ g ∈ K, g (φ U.root) = φ x) ⟨1, K.one_mem, rfl⟩
        ?_ ?_ hx
      · rintro a b ha hab ⟨g, hg, he⟩
        have ho : U.origin a = U.origin b := Quotient.sound hab
        obtain ⟨n, hn⟩ := (hσ (hNM ha) (hNM (near_of_origin_eq ha ho))).mpr ho
        exact ⟨σ ^ n * g, K.mul_mem (K.zpow_mem hσK n) hg, by rw [Equiv.Perm.mul_apply, he, hn]⟩
      · rintro a ha _ ⟨g, hg, he⟩
        exact ⟨α * g, K.mul_mem hαK hg, by rw [Equiv.Perm.mul_apply, he, hφedge (hNM ha)]⟩
    obtain ⟨x, hx, rfl⟩ := hφs s
    rcases hx with hx | hx
    · exact hnear hx
    · obtain ⟨g, hg, he⟩ := hnear hx
      refine ⟨α * g, K.mul_mem hαK hg, ?_⟩
      rw [Equiv.Perm.mul_apply, he, ← hφedge (hNM hx), U.edge_edge]
  let V : RootedMap :=
    { Dart := S
      edge := α
      vertex := σ
      root := φ U.root
      edge_edge := fun x => Subtype.ext (T'.edge_edge x)
      edge_ne := fun x h => T'.edge_ne x (congrArg Subtype.val h)
      connected := hconn
      locallyFinite := fun _ => Set.toFinite _ }
  have hV : IsSubmap V T' (Subtype.val : S → T'.Dart) := by
    refine ⟨Subtype.val_injective, fun _ => rfl, fun x => ?_⟩
    obtain ⟨k, hk, -, hmin, he⟩ := firstReturn_spec (exists_iterate_succ_mem T'.vertex x.2)
    refine ⟨k, hk, he.symm, fun m hm hmk => ?_⟩
    rw [Subtype.range_coe]
    exact hmin m hm hmk
  have hVo {x y : U.Dart} (hx : x ∈ M) (hy : y ∈ M) :
      V.origin (φ x) = V.origin (φ y) ↔ U.origin x = U.origin y := by
    rw [← hσ hx hy]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have hnear (k : ℕ) : k ≤ r → ∀ x ∈ near U k, φ x ∈ near V k := by
    induction k with
    | zero =>
      intro _ x hx
      exact near_of_origin_eq (root_near V 0)
        ((hVo hroot (hNM (near_mono (Nat.zero_le _) hx))).mpr (origin_eq_of_near_zero hx))
    | succ k ih =>
      intro hk x hx
      have hxM := hNM (near_mono hk hx)
      obtain ⟨y, hy, h | h⟩ := exists_near_of_near_succ hx
      · have hyM := hNM (near_mono (by omega) hy)
        exact near_of_origin_eq (near_mono (Nat.le_succ _) (ih (by omega) y hy))
          ((hVo hyM hxM).mpr h)
      · have hyM := hNM (near_mono (by omega) hy)
        have hh : V.edge (φ y) ∈ near V (k + 1) := edge_near_succ (ih (by omega) y hy)
        have he : φ (U.edge y) = V.edge (φ y) := hφedge hyM
        rw [← he] at hh
        exact near_of_origin_eq hh ((hVo (hME hyM) hxM).mpr h)
  have hnear' (k : ℕ) : ∀ x ∈ M, φ x ∈ near V k → x ∈ near U k := by
    induction k with
    | zero =>
      intro x hx hs
      exact near_of_origin_eq (root_near U 0)
        ((hVo hroot hx).mp (origin_eq_of_near_zero (W := V) hs))
    | succ k ih =>
      intro x hx hs
      obtain ⟨y', hy', h⟩ := exists_near_of_near_succ (W := V) hs
      obtain ⟨y, hy, rfl⟩ := hφs y'
      have hyk := ih y hy hy'
      rcases h with h | h
      · exact near_of_origin_eq (near_mono (Nat.le_succ _) hyk) ((hVo hy hx).mp h)
      · have he : φ (U.edge y) = V.edge (φ y) := hφedge hy
        rw [← he] at h
        exact near_of_origin_eq (edge_near_succ hyk) ((hVo (hME hy) hx).mp h)
  have hφinj {x y : U.Dart} (hx : x ∈ M) (hy : y ∈ M) (h : φ x = φ y) : x = y :=
    hjinj hx hy (by rw [← hφ hx, ← hφ hy, h])
  refine ⟨V, hV.isFinitePlanar hT', φ, ⟨fun x hx => hnear r le_rfl x hx,
    fun x hx y hy h => hφinj (hNM hx) (hNM hy) h, ?_⟩, rfl, fun x hx => hφvertex hx, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := hφs s
    exact ⟨x, hnear' r x hx hs, rfl⟩
  · intro x hx y hy
    have he : φ (U.edge x) = V.edge (φ x) := hφedge (hNM hx)
    rw [← he]
    exact ⟨fun h => by rw [h], fun h => hφinj (hME (hNM hx)) (hNM hy) h⟩

/-! ## Existence of the fillings -/

/-- **Existence of the filling** of an enclosing cycle, in a finite or infinite triangulation. -/
theorem Encloses.exists_filling {T : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) :
    ∃ t : Triangulation, T.IsFilling c t ∧ t.perimeter = c.length ∧
      (Finite T.Dart → Finite t.Dart) := by
  obtain ⟨t, ht, hfill⟩ := hc.exists_filling_of_isPlanar (hc.isSubmap.isPlanar T.planar)
  refine ⟨t, hfill, isFilling_perimeter hfill, fun _ => ?_⟩
  rw [ht]
  exact Finite.of_injective _ hc.incl_injective

/-- **Existence of the filling** of each hole of a state with regions. -/
theorem IsRegions.exists_filling {T : Triangulation} {h : WithHoles T.toRootedMap}
    {R : List T.Dart → Set T.Face} (hr : IsRegions h R) (hv : Valid h) {c : List T.Dart}
    (hc : c ∈ h.holes) :
    ∃ t : Triangulation, T.IsFilling c t ∧ t.perimeter = c.length ∧
      (Finite T.Dart → Finite t.Dart) :=
  (hr.encloses hv.external hc).exists_filling

/-- The holes of a reachable state have fillings, in the order of the holes. -/
theorem exists_fillings (hR : ReachableRegions) {T : Triangulation}
    {h : WithHoles T.toRootedMap} (hh : h.Reachable) :
    ∃ ts : List Triangulation, List.Forall₂ T.IsFilling h.holes ts := by
  obtain ⟨R, hr⟩ := hR T h hh
  have hE : ∀ c ∈ h.holes, ∃ t, T.IsFilling c t := fun c hc =>
    (hr.exists_filling (valid_of_reachable hh) hc).imp fun _ ht => ht.1
  generalize h.holes = l at hE
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons c l ih =>
    obtain ⟨t, ht⟩ := hE c List.mem_cons_self
    obtain ⟨ts, hts⟩ := ih fun c hc => hE c (List.mem_cons_of_mem _ hc)
    exact ⟨t :: ts, .cons ht hts⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
