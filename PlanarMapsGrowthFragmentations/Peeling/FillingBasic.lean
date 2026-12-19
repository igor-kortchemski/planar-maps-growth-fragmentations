/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.MapIso
public import PlanarMapsGrowthFragmentations.Peeling.RigidityCore

/-!
# Fillings of a hole: normal form and uniqueness

A filling of a list `c` of darts is given by a map from the darts of a triangulation `t`. It can be
chosen to commute with the reversal of all the darts (`FillingMap`, `isFilling_iff`). Two fillings
of the same list are isomorphic (`isFilling_unique`), and a triangulation isomorphic to a filling is
a filling (`isFilling_of_iso`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap}

/-! ## Induction on the darts and isomorphisms given by a relation -/

/-- A property which holds for one dart and is preserved by `edge` and `face` holds for all. -/
theorem dart_induction {P : T.Dart → Prop} {a : T.Dart} (ha : P a)
    (he : ∀ d, P d → P (T.edge d)) (hf : ∀ d, P d → P (T.face d)) (d : T.Dart) : P d := by
  have hv (x : T.Dart) (h : P x) : P (T.vertex x) := by
    rw [vertex_eq_face_edge]
    exact hf _ (he _ h)
  have hv' (x : T.Dart) (h : P x) : P (T.vertex.symm x) := by
    let s := {z | T.vertex.SameCycle x z}
    have hs : T.vertex.IsCycleOn s :=
      ⟨T.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
        fun a ha b hb => ha.symm.trans hb⟩
    obtain ⟨n, hn⟩ := hs.exists_pow_eq' (T.locallyFinite x)
      (Equiv.Perm.SameCycle.refl _ _)
      (show T.vertex.symm x ∈ s from
        Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
    rw [← hn]
    clear hn
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hv _ ih
  have main (g : Equiv.Perm T.Dart) (hg : g ∈ Subgroup.closure {T.edge, T.vertex}) :
      ∀ x, P x ↔ P (g x) := by
    induction hg using Subgroup.closure_induction with
    | mem g hm =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact fun x => ⟨he x, fun h => by simpa only [T.edge_edge] using he _ h⟩
      · exact fun x => ⟨hv x, fun h => by simpa only [Equiv.symm_apply_apply] using hv' _ h⟩
    | one => exact fun _ => Iff.rfl
    | mul f g _ _ hf hg => exact fun x => (hg x).trans (hf (g x))
    | inv f _ hf =>
      intro x
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hf (f.symm x)).symm
  obtain ⟨g, hg, rfl⟩ := T.connected d
  obtain ⟨g', hg', rfl⟩ := T.connected a
  exact (main g hg _).mp ((main g' hg' _).mpr ha)

/-- A one-to-one relation between the darts, compatible with the roots, the edges and the faces,
gives an isomorphism. -/
theorem iso_of_rel {t t' : Triangulation} (Q : t.Dart → t'.Dart → Prop)
    (hr : Q t.root t'.root) (he : ∀ d d', Q d d' → Q (t.edge d) (t'.edge d'))
    (hf : ∀ d d', Q d d' → Q (t.face d) (t'.face d'))
    (hl : ∀ d d₁ d₂, Q d d₁ → Q d d₂ → d₁ = d₂)
    (hl' : ∀ d₁ d₂ d', Q d₁ d' → Q d₂ d' → d₁ = d₂) : t.Iso t' := by
  have h₁ : ∀ d, ∃ d', Q d d' := dart_induction (T := t.toRootedMap) ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, he _ _ h⟩) (fun _ ⟨_, h⟩ => ⟨_, hf _ _ h⟩)
  have h₂ : ∀ d', ∃ d, Q d d' := dart_induction (T := t'.toRootedMap) ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, he _ _ h⟩) (fun _ ⟨_, h⟩ => ⟨_, hf _ _ h⟩)
  choose F hF using h₁
  choose G hG using h₂
  refine ⟨⟨F, G, fun d => hl' _ _ _ (hG _) (hF d), fun d => hl _ _ _ (hF _) (hG d)⟩,
    hl _ _ _ (hF _) hr, fun d => ⟨hl _ _ _ (hF _) (he _ _ (hF d)), ?_⟩⟩
  have h := hf _ _ (he _ _ (hF d))
  rw [← vertex_eq_face_edge, ← vertex_eq_face_edge] at h
  exact hl _ _ _ (hF _) h

/-! ## The contour -/

/-- The darts of the boundary, followed periodically from the root. -/
def contour (T : RootedMap) (k : ℕ) : T.Dart := (fun d => T.vertex.symm (T.edge d))^[k] T.root

/-- The external face follows the contour backwards. -/
theorem face_edge_contour (k : ℕ) :
    T.face (T.edge (contour T (k + 1))) = T.edge (contour T k) := by
  rw [contour, Function.iterate_succ_apply']
  change T.vertex (T.edge (T.edge (T.vertex.symm (T.edge (contour T k))))) = _
  rw [T.edge_edge, Equiv.apply_symm_apply]

theorem contour_add_perimeter (hp : 0 < T.perimeter) (k : ℕ) :
    contour T (k + T.perimeter) = contour T k := by
  rw [contour, Function.iterate_add_apply, boundary_return hp]
  rfl

theorem contour_mod (hp : 0 < T.perimeter) (k : ℕ) :
    contour T (k % T.perimeter) = contour T k := by
  have h (j m : ℕ) : contour T (j + T.perimeter * m) = contour T j := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, contour_add_perimeter hp, ih]
  conv_rhs => rw [← Nat.mod_add_div k T.perimeter, h]

theorem length_boundary (T : RootedMap) : T.boundary.length = T.perimeter := by
  simp [RootedMap.boundary]

theorem mod_lt_length_boundary (hp : 0 < T.perimeter) (k : ℕ) :
    k % T.perimeter < T.boundary.length := by
  rw [length_boundary]
  exact Nat.mod_lt _ hp

/-- The external face follows the contour backwards, also from the root. -/
theorem face_edge_contour_eq (hp : 0 < T.perimeter) (k : ℕ) :
    T.face (T.edge (contour T k)) = T.edge (contour T (k + T.perimeter - 1)) := by
  have hk : k + T.perimeter - 1 + 1 = k + T.perimeter := Nat.sub_add_cancel (by omega)
  rw [← face_edge_contour (k + T.perimeter - 1), hk, contour_add_perimeter hp]

theorem getElem_boundary {k : ℕ} (hk : k < T.boundary.length) :
    T.boundary[k] = contour T k := by
  simp [RootedMap.boundary, contour]

/-- The contour visits a dart once in each period. -/
theorem contour_eq_iff (hp : 0 < T.perimeter) {i j : ℕ} :
    contour T i = contour T j ↔ i % T.perimeter = j % T.perimeter := by
  constructor
  · intro h
    rw [← contour_mod hp i, ← contour_mod hp j] at h
    have hi := mod_lt_length_boundary hp i
    have hj := mod_lt_length_boundary hp j
    rw [← getElem_boundary hi, ← getElem_boundary hj] at h
    exact ((boundary_nodup hp).getElem_inj_iff).mp h
  · intro h
    rw [← contour_mod hp i, ← contour_mod hp j, h]

theorem mem_boundary_iff (hp : 0 < T.perimeter) {d : T.Dart} :
    d ∈ T.boundary ↔ ∃ k, d = contour T k := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨k, getElem_boundary hk⟩
  · rintro ⟨k, rfl⟩
    have hk := mod_lt_length_boundary hp k
    rw [← contour_mod hp, ← getElem_boundary hk]
    exact List.getElem_mem hk

/-- The external darts are the opposites of the darts of the contour. -/
theorem external_iff_contour (hp : 0 < T.perimeter) {d : T.Dart} :
    T.leftFace d = T.externalFace ↔ ∃ k, d = T.edge (contour T k) := by
  have h := (boundary_mem hp (T.edge d)).symm.trans (mem_boundary_iff hp)
  rw [T.edge_edge] at h
  rw [h]
  refine exists_congr fun k => ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [← hh, T.edge_edge]
  · rw [hh, T.edge_edge]

theorem external_edge_contour (hp : 0 < T.perimeter) (k : ℕ) :
    T.leftFace (T.edge (contour T k)) = T.externalFace :=
  (external_iff_contour hp).mpr ⟨k, rfl⟩

/-- Two lists of the same boundary length with equal images along the boundary have equal images
along the whole contour. -/
theorem contour_map_eq {D : Type} {U : RootedMap} (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {g : T.Dart → D} {g' : U.Dart → D} (h : T.boundary.map g = U.boundary.map g') (k : ℕ) :
    g (contour T k) = g' (contour U k) := by
  have hn : T.perimeter = U.perimeter := by
    simpa only [List.length_map, length_boundary] using congrArg List.length h
  have hk := mod_lt_length_boundary hp k
  have hk' : k % T.perimeter < U.boundary.length := by
    rw [length_boundary, ← hn]
    exact Nat.mod_lt _ hp
  have he := List.getElem_of_eq h (i := k % T.perimeter) (by simpa using hk)
  rw [List.getElem_map, List.getElem_map, getElem_boundary hk, getElem_boundary hk',
    contour_mod hp, hn, contour_mod hp'] at he
  exact he

/-! ## The trivial triangulation -/

/-- If both sides of an edge are external, the triangulation has no other edge. -/
theorem eq_or_eq_edge_of_external {t : Triangulation} {d : t.Dart}
    (h₁ : t.leftFace d = t.externalFace) (h₂ : t.leftFace (t.edge d) = t.externalFace)
    (x : t.Dart) : x = d ∨ x = t.edge d := by
  have key (y : t.Dart) (hy : t.leftFace y = t.externalFace)
      (hy' : t.leftFace (t.edge y) = t.externalFace) : t.face y = t.edge y :=
    t.simple ((leftFace_face y).trans hy) hy' (origin_face_eq_target y)
  refine dart_induction (T := t.toRootedMap) (P := fun x => x = d ∨ x = t.edge d)
    (Or.inl rfl) ?_ ?_ x
  · rintro y (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (t.edge_edge _)
  · rintro y (rfl | rfl)
    · exact Or.inr (key _ h₁ h₂)
    · left
      rw [key _ h₂ (by rw [t.edge_edge]; exact h₁), t.edge_edge]

theorem all_external {t : Triangulation} {d : t.Dart}
    (h₁ : t.leftFace d = t.externalFace) (h₂ : t.leftFace (t.edge d) = t.externalFace)
    (x : t.Dart) : t.leftFace x = t.externalFace := by
  rcases eq_or_eq_edge_of_external h₁ h₂ x with rfl | rfl
  · exact h₁
  · exact h₂

/-- In a triangulation with an inner face, the opposite of an external dart is inner. -/
theorem inner_edge_of_external {t : Triangulation} {x d : t.Dart}
    (hx : t.leftFace x ≠ t.externalFace) (hd : t.leftFace d = t.externalFace) :
    t.leftFace (t.edge d) ≠ t.externalFace :=
  fun h => hx (all_external hd h x)

/-- In a triangulation with an inner face, the darts of the contour are inner. -/
theorem inner_contour {t : Triangulation} {x : t.Dart} (hx : t.leftFace x ≠ t.externalFace)
    (k : ℕ) : t.leftFace (contour t.toRootedMap k) ≠ t.externalFace := by
  simpa only [t.edge_edge] using
    inner_edge_of_external hx (external_edge_contour t.perimeter_pos k)

private theorem face_of_all_external {t : Triangulation}
    (h : ∀ x : t.Dart, t.leftFace x = t.externalFace) (x : t.Dart) : t.face x = t.edge x :=
  t.simple (h _) (h _) (origin_face_eq_target x)

private theorem vertex_of_all_external {t : Triangulation}
    (h : ∀ x : t.Dart, t.leftFace x = t.externalFace) (x : t.Dart) : t.vertex x = x := by
  rw [vertex_eq_face_edge, face_of_all_external h, t.edge_edge]

theorem contour_succ_of_all_external {t : Triangulation}
    (h : ∀ x : t.Dart, t.leftFace x = t.externalFace) (k : ℕ) :
    contour t.toRootedMap (k + 1) = t.edge (contour t.toRootedMap k) := by
  rw [contour, Function.iterate_succ_apply']
  exact (Equiv.symm_apply_eq _).mpr (vertex_of_all_external h _).symm

theorem boundary_of_all_external {t : Triangulation}
    (h : ∀ x : t.Dart, t.leftFace x = t.externalFace) :
    t.boundary = [t.root, t.edge t.root] := by
  have hp : t.perimeter = 2 := by
    have hs : {d : t.Dart | t.leftFace d = t.externalFace} = {t.root, t.edge t.root} := by
      ext x
      exact ⟨fun _ => eq_or_eq_edge_of_external (h _) (h _) x, fun _ => h x⟩
    rw [RootedMap.perimeter, hs, Set.ncard_pair (t.edge_ne _).symm]
  rw [RootedMap.boundary, hp]
  change [t.root, t.vertex.symm (t.edge t.root)] = _
  rw [(Equiv.symm_apply_eq _).mpr (vertex_of_all_external h _).symm]

/-! ## Normal form of a filling -/

/-- `G` is a filling map from `t` to the hole bounded by `c` which commutes with the reversal of
all the darts, also along the boundary. -/
structure FillingMap (c : List T.Dart) (t : Triangulation) (G : t.Dart → T.Dart) : Prop where
  boundary : t.boundary.map G = c
  bijOn : BijOn G {d | t.leftFace d ≠ t.externalFace} {d | T.leftFace d ∈ T.inside c}
  face : ∀ d, t.leftFace d ≠ t.externalFace → G (t.face d) = T.face (G d)
  edge : ∀ d, G (t.edge d) = T.edge (G d)

/-- There is nothing inside a hole filled by the trivial triangulation. -/
theorem inside_eq_empty_of_all_external {c : List T.Dart} {t : Triangulation} {g : t.Dart → T.Dart}
    (hb : SurjOn g {d | t.leftFace d ≠ t.externalFace} {d | T.leftFace d ∈ T.inside c})
    (h : ∀ x : t.Dart, t.leftFace x = t.externalFace) : T.inside c = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨y⟩ hy
  obtain ⟨x, hx, -⟩ := hb (show y ∈ {d | T.leftFace d ∈ T.inside c} from hy)
  exact hx (h x)

/-- A filling map can be chosen to commute with the reversal of all the darts. -/
theorem isFilling_iff {c : List T.Dart} {t : Triangulation} :
    T.IsFilling c t ↔ ∃ G, FillingMap c t G := by
  constructor
  · rintro ⟨g, hb, hbij, hg⟩
    by_cases ht : ∃ d : t.Dart, t.leftFace d = t.externalFace ∧
        t.leftFace (t.edge d) = t.externalFace
    · obtain ⟨d, h₁, h₂⟩ := ht
      have hall := all_external h₁ h₂
      have hin : T.inside c = ∅ := inside_eq_empty_of_all_external hbij.surjOn hall
      have hbd := boundary_of_all_external hall
      have hc : c = [g t.root, g (t.edge t.root)] := by rw [← hb, hbd]; rfl
      have he : g (t.edge t.root) = T.edge (g t.root) := by
        by_contra hne
        have hm : T.leftFace (g t.root) ∈ T.inside c :=
          ⟨g t.root, by simp [hc], by simp [hc, T.edge_ne, Ne.symm hne], .refl⟩
        simp [hin] at hm
      have hne := t.edge_ne t.root
      refine ⟨fun x => if x = t.root then g t.root else T.edge (g t.root), ?_, ?_, ?_, ?_⟩
      · rw [hbd, hc, he]
        simp [hne]
      · rw [hin]
        refine ⟨fun x hx => (hx (hall x)).elim, fun x hx => (hx (hall x)).elim, fun y hy => ?_⟩
        exact hy.elim
      · exact fun x hx => (hx (hall x)).elim
      · intro x
        rcases eq_or_eq_edge_of_external (hall t.root) (hall _) x with rfl | rfl
        · simp [hne]
        · simp [hne, t.edge_edge, T.edge_edge]
    · have ht' (d : t.Dart) (hd : t.leftFace d = t.externalFace) :
          t.leftFace (t.edge d) ≠ t.externalFace := fun h => ht ⟨d, hd, h⟩
      let G (x : t.Dart) : T.Dart :=
        if t.leftFace x = t.externalFace then T.edge (g (t.edge x)) else g x
      have hi (x : t.Dart) (hx : t.leftFace x ≠ t.externalFace) : G x = g x := ite_eq_right hx
      have ho (x : t.Dart) (hx : t.leftFace x = t.externalFace) : G x = T.edge (g (t.edge x)) :=
        ite_eq_left hx
      refine ⟨G, ?_, hbij.congr (fun x hx => (hi x hx).symm), ?_, ?_⟩
      · rw [← hb]
        apply List.map_congr_left
        intro x hx
        apply hi
        intro hh
        exact ht' x hh ((boundary_mem t.perimeter_pos x).mp hx)
      · intro x hx
        rw [hi x hx, hi _ (by rwa [leftFace_face]), (hg x hx).1]
      · intro x
        by_cases hx : t.leftFace x = t.externalFace
        · rw [ho x hx, hi _ (ht' x hx), T.edge_edge]
        · by_cases hx' : t.leftFace (t.edge x) = t.externalFace
          · rw [ho _ hx', hi x hx, t.edge_edge]
          · rw [hi _ hx', hi x hx, (hg x hx).2 hx']
  · rintro ⟨G, hG⟩
    exact ⟨G, hG.boundary, hG.bijOn, fun d hd => ⟨hG.face d hd, fun _ => hG.edge d⟩⟩

namespace FillingMap

variable {c : List T.Dart} {t t' : Triangulation} {G : t.Dart → T.Dart} {G' : t'.Dart → T.Dart}

theorem isFilling (h : FillingMap c t G) : T.IsFilling c t := isFilling_iff.mpr ⟨G, h⟩

theorem length (h : FillingMap c t G) : c.length = t.perimeter := by
  rw [← h.boundary, List.length_map, length_boundary]

/-- The contour of the filling is sent to the darts of the hole, in order. -/
theorem contour_apply (h : FillingMap c t G) {k : ℕ} (hk : k < c.length) :
    G (contour t.toRootedMap k) = c[k] := by
  have hk' : k < t.boundary.length := by rwa [length_boundary, ← h.length]
  rw [← getElem_boundary hk', List.getElem_of_eq h.boundary.symm hk, List.getElem_map]

theorem contour_mem (h : FillingMap c t G) (k : ℕ) : G (contour t.toRootedMap k) ∈ c := by
  rw [← h.boundary]
  exact List.mem_map_of_mem ((mem_boundary_iff t.perimeter_pos).mpr ⟨k, rfl⟩)

theorem mem_iff (h : FillingMap c t G) {d : T.Dart} :
    d ∈ c ↔ ∃ k, G (contour t.toRootedMap k) = d := by
  refine ⟨fun hd => ?_, fun ⟨k, hk⟩ => hk ▸ h.contour_mem k⟩
  rw [← h.boundary] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  obtain ⟨k, rfl⟩ := (mem_boundary_iff t.perimeter_pos).mp hx
  exact ⟨k, rfl⟩

theorem inside_eq_empty_iff (h : FillingMap c t G) :
    T.inside c = ∅ ↔ ∀ x : t.Dart, t.leftFace x = t.externalFace := by
  refine ⟨fun he x => ?_, inside_eq_empty_of_all_external h.bijOn.surjOn⟩
  by_contra hx
  have hm : T.leftFace (G x) ∈ T.inside c := h.bijOn.mapsTo hx
  simp [he] at hm

/-- Transport of a filling map by an isomorphism. -/
theorem of_iso (h : FillingMap c t G) (e : Counting.MapIso t.toRootedMap t'.toRootedMap) :
    FillingMap c t' (G ∘ e.darts.symm) := by
  have hs (x : t'.Dart) : ∃ y, e.darts y = x := e.darts.surjective x
  have hc (k : ℕ) : e.darts (contour t.toRootedMap k) = contour t'.toRootedMap k := by
    induction k with
    | zero => exact e.root
    | succ k ih =>
      rw [contour, contour, Function.iterate_succ_apply', Function.iterate_succ_apply']
      change e.darts (t.vertex.symm (t.edge (contour t.toRootedMap k))) =
        t'.vertex.symm (t'.edge (contour t'.toRootedMap k))
      rw [← ih, Equiv.eq_symm_apply, ← e.vertex, Equiv.apply_symm_apply, e.edge]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h.boundary]
    apply List.ext_getElem
    · simp only [List.length_map, length_boundary, e.perimeter]
    · intro k hk hk'
      rw [List.getElem_map, List.getElem_map, getElem_boundary, getElem_boundary, ← hc]
      simp
  · refine h.bijOn.comp ⟨?_, e.darts.symm.injective.injOn, ?_⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := hs x
      simpa only [mem_ofPred_eq, Equiv.symm_apply_apply, ne_eq, e.external_iff] using hx
    · intro y hy
      exact ⟨e.darts y, fun hh => hy ((e.external_iff y).mpr hh), e.darts.symm_apply_apply y⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hs x
    have hy : t.leftFace y ≠ t.externalFace := fun hh => hx ((e.external_iff y).mp hh)
    simp only [Function.comp_apply, ← e.face, Equiv.symm_apply_apply, h.face y hy]
  · intro x
    obtain ⟨y, rfl⟩ := hs x
    simp only [Function.comp_apply, ← e.edge, Equiv.symm_apply_apply, h.edge y]

/-- Two filling maps of the same hole have isomorphic sources. -/
theorem iso (h : FillingMap c t G) (h' : FillingMap c t' G') : t.Iso t' := by
  have hp := t.perimeter_pos
  have hp' := t'.perimeter_pos
  have hn : t.perimeter = t'.perimeter := h.length.symm.trans h'.length
  have hcon := contour_map_eq hp hp' (h.boundary.trans h'.boundary.symm)
  have hall : (∀ x : t.Dart, t.leftFace x = t.externalFace) ↔
      ∀ x : t'.Dart, t'.leftFace x = t'.externalFace :=
    h.inside_eq_empty_iff.symm.trans h'.inside_eq_empty_iff
  let Q (d : t.Dart) (d' : t'.Dart) : Prop :=
    (t.leftFace d ≠ t.externalFace ∧ t'.leftFace d' ≠ t'.externalFace ∧ G d = G' d') ∨
      ∃ k, d = t.edge (contour t.toRootedMap k) ∧ d' = t'.edge (contour t'.toRootedMap k)
  have hcc (k : ℕ) : Q (contour t.toRootedMap k) (contour t'.toRootedMap k) := by
    by_cases hx : ∀ x : t.Dart, t.leftFace x = t.externalFace
    · right
      refine ⟨k + 1, ?_, ?_⟩
      · rw [contour_succ_of_all_external hx, t.edge_edge]
      · rw [contour_succ_of_all_external (hall.mp hx), t'.edge_edge]
    · have hx' := fun hh => hx (hall.mpr hh)
      obtain ⟨x, hx⟩ := not_forall.mp hx
      obtain ⟨x', hx'⟩ := not_forall.mp hx'
      exact Or.inl ⟨inner_contour hx k, inner_contour hx' k, hcon k⟩
  apply iso_of_rel Q
  · exact hcc 0
  · rintro d d' (⟨hd, hd', he⟩ | ⟨k, rfl, rfl⟩)
    · by_cases hx : t.leftFace (t.edge d) = t.externalFace
      · obtain ⟨k, hk⟩ := (external_iff_contour hp).mp hx
        have hdk : d = contour t.toRootedMap k := t.edge.injective hk
        refine Or.inr ⟨k, hk, congrArg t'.edge ?_⟩
        apply h'.bijOn.injOn hd' (inner_contour hd' k)
        rw [← he, hdk, hcon]
      · by_cases hx' : t'.leftFace (t'.edge d') = t'.externalFace
        · obtain ⟨k, hk⟩ := (external_iff_contour hp').mp hx'
          have hdk : d' = contour t'.toRootedMap k := t'.edge.injective hk
          refine Or.inr ⟨k, congrArg t.edge ?_, hk⟩
          apply h.bijOn.injOn hd (inner_contour hd k)
          rw [he, hdk, hcon]
        · exact Or.inl ⟨hx, hx', by rw [h.edge, h'.edge, he]⟩
    · rw [t.edge_edge, t'.edge_edge]
      exact hcc k
  · rintro d d' (⟨hd, hd', he⟩ | ⟨k, rfl, rfl⟩)
    · exact Or.inl ⟨by rwa [leftFace_face], by rwa [leftFace_face],
        by rw [h.face d hd, h'.face d' hd', he]⟩
    · exact Or.inr ⟨k + t.perimeter - 1, face_edge_contour_eq hp k,
        hn ▸ face_edge_contour_eq hp' k⟩
  · rintro d d₁ d₂ (⟨hd, h₁, he₁⟩ | ⟨k, hk, hk'⟩) (⟨hd', h₂, he₂⟩ | ⟨j, hj, hj'⟩)
    · exact h'.bijOn.injOn h₁ h₂ (he₁.symm.trans he₂)
    · exact (hd (hj ▸ external_edge_contour hp j)).elim
    · exact (hd' (hk ▸ external_edge_contour hp k)).elim
    · have hh := (contour_eq_iff hp).mp (t.edge.injective (hk.symm.trans hj))
      rw [hk', hj', (contour_eq_iff hp').mpr (hn ▸ hh)]
  · rintro d₁ d₂ d' (⟨h₁, hd, he₁⟩ | ⟨k, hk, hk'⟩) (⟨h₂, hd', he₂⟩ | ⟨j, hj, hj'⟩)
    · exact h.bijOn.injOn h₁ h₂ (he₁.trans he₂.symm)
    · exact (hd (hj' ▸ external_edge_contour hp' j)).elim
    · exact (hd' (hk' ▸ external_edge_contour hp' k)).elim
    · have hh := (contour_eq_iff hp').mp (t'.edge.injective (hk'.symm.trans hj'))
      rw [hk, hj, (contour_eq_iff hp).mpr (hn.symm ▸ hh)]

end FillingMap

/-! ## Uniqueness -/

/-- **Uniqueness of the filling.** Two triangulations which fill the same hole are isomorphic. -/
theorem isFilling_unique {c : List T.Dart} {t t' : Triangulation} (h : T.IsFilling c t)
    (h' : T.IsFilling c t') : t.Iso t' := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp h
  obtain ⟨G', hG'⟩ := isFilling_iff.mp h'
  exact hG.iso hG'

/-- A triangulation isomorphic to a filling is a filling. -/
theorem isFilling_of_iso {c : List T.Dart} {t t' : Triangulation} (h : T.IsFilling c t)
    (hi : t.Iso t') : T.IsFilling c t' := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp h
  obtain ⟨e⟩ := Counting.iso_mapIso hi
  exact (hG.of_iso e).isFilling

/-- The triangulations which fill a hole form at most one isomorphism class. -/
theorem isFilling_iff_iso {c : List T.Dart} {t t' : Triangulation} (h : T.IsFilling c t) :
    T.IsFilling c t' ↔ t.Iso t' :=
  ⟨isFilling_unique h, isFilling_of_iso h⟩

/-- The perimeter of a filling is the length of the hole. -/
theorem isFilling_perimeter {c : List T.Dart} {t : Triangulation} (h : T.IsFilling c t) :
    t.perimeter = c.length := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp h
  exact hG.length.symm

end PeelingD2
end PlanarMapsGrowthFragmentations
