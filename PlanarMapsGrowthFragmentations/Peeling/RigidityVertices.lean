/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RigidityCore

/-!
# Vertex incidence of a peeling state

A rotation at a revealed vertex can cross a glued edge or follow two consecutive darts of a
hole. The regions invariant accounts for the portions of the rotation inside unrevealed faces.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U W : RootedMap} {h : WithHoles T} {j : WithHoles U} {k : WithHoles W}

/-- The opposite revealed side represents the target of a hole dart. -/
theorem target_across_eq {f : T.Dart → U.Dart} (d : T.Dart) :
    U.target (across f d) = U.origin (f (T.edge d)) :=
  congrArg U.origin (U.edge_edge _)

/-- The origin of a hole dart is represented by the next side of its revealed right face. -/
theorem origin_across_eq {f : T.Dart → U.Dart} (hf : IsIso f h j)
    {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    U.origin (across f d) = U.origin (f (T.vertex d)) := by
  rw [vertex_eq_face_edge, hf.face _ hd]
  exact (origin_face_eq_target (f (T.edge d))).symm

/-- Composition of the given dart maps is an isomorphism of their peeling states. -/
theorem isIso_comp {f : T.Dart → U.Dart} {g : U.Dart → W.Dart} (hv : Valid h)
    (hf : IsIso f h j) (hg : IsIso g j k) : IsIso (g ∘ f) h k := by
  refine ⟨hg.bijOn.comp hf.bijOn, (congrArg g hf.root).trans hg.root, ?_, ?_, ?_⟩
  · intro d hd
    exact (congrArg g (hf.face d hd)).trans (hg.face _ (hf.bijOn.mapsTo hd))
  · intro d hd hn
    have hh : ¬ OnHole j (U.edge (f d)) := by
      have ha : across f (T.edge d) = U.edge (f d) := by simp [across, T.edge_edge]
      rw [← ha, onHole_across_iff hf hv (by simpa only [T.edge_edge] using hd)]
      exact fun ⟨c, hc, he⟩ => hn c hc he
    exact (congrArg g (hf.edge d hd hn)).trans
      (hg.edge _ (hf.bijOn.mapsTo hd) (fun c hc he => hh ⟨c, hc, he⟩))
  · have he : across (g ∘ f) = across g ∘ across f := by
      funext d
      simp [across, U.edge_edge]
    rw [hg.holes, hf.holes, he, List.map_map]
    simp [Function.comp_def, List.map_map]

private theorem walk_nil_eq {x y : T.Vertex} (hw : Walk x [] y) : x = y := by
  cases hw
  rfl

private theorem corner_across {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h)
    {c : List T.Dart} (hc : c ∈ h.holes) (hs : SimpleCycle c)
    (hs' : SimpleCycle (c.map (across f))) {a b : T.Dart} (ha : a ∈ c) (hb : b ∈ c)
    (hab : T.target a = T.origin b) : U.target (across f a) = U.origin (across f b) := by
  have hw := hs.walk_after ha
  have hw' := hs'.walk_after (List.mem_map_of_mem (f := across f) ha)
  rw [after_map_across hf hv hc ha] at hw'
  cases hl : after a c with
  | nil =>
    rw [hl] at hw
    have he : T.target a = T.origin a := walk_nil_eq hw
    have hba := hs.origin_injOn hb ha (hab.symm.trans he)
    subst b
    rw [hl, List.map_nil] at hw'
    exact walk_nil_eq hw'
  | cons e l =>
    rw [hl] at hw
    have hbe : b = e := hs.origin_injOn hb
      ((mem_cons_after_iff ha).mp (by simp [hl])) (hab.symm.trans (walk_cons_parts hw).1)
    subst b
    rw [hl, List.map_cons] at hw'
    exact (walk_cons_parts hw').1

private theorem origin_preserved {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    {x y : T.Dart} (hx : x ∈ h.sides) (hy : y ∈ h.sides)
    (he : T.origin x = T.origin y) : U.origin (f x) = U.origin (f y) := by
  let v := U.origin (f x)
  let P (z : T.Dart) : Prop :=
    (z ∈ h.sides ∧ U.origin (f z) = v) ∨
      ∃ c ∈ h.holes, ∃ a ∈ c, T.leftFace z ∈ R c ∧
        T.target a = T.origin z ∧ U.target (across f a) = v
  have exit (c : List T.Dart) (hc : c ∈ h.holes) (a z : T.Dart) (ha : a ∈ c) (hz : z ∈ c)
      (he : T.target a = T.origin z) (hu : U.target (across f a) = v) :
      P (T.vertex z) := by
    have hs : c.map (across f) ∈ j.holes := hf.holes ▸ List.mem_map_of_mem hc
    exact Or.inl ⟨vertex_eq_face_edge z ▸ face_mem_sides.mpr (hv.right_side _ hc _ hz),
      (origin_across_eq hf (hv.right_side _ hc _ hz)).symm.trans
        ((corner_across hf hv hc (hr.simple _ hc) (hr'.simple _ hs) ha hz he).symm.trans hu)⟩
  have step (z : T.Dart) (hz : P z) : P (T.vertex z) := by
    have hleft : T.leftFace (T.vertex z) = T.leftFace (T.edge z) := by
      rw [vertex_eq_face_edge, leftFace_face]
    rcases hz with ⟨hz, hfz⟩ | ⟨c, hc, a, ha, hz, he, hu⟩
    · by_cases hh : OnHole h (T.edge z)
      · obtain ⟨c, hc, hcz⟩ := hh
        have htar : T.target (T.edge z) = T.origin z := congrArg T.origin (T.edge_edge z)
        have htar' : U.target (across f (T.edge z)) = v := by
          rw [target_across_eq, T.edge_edge, hfz]
        by_cases hzc : z ∈ c
        · exact exit c hc (T.edge z) z hcz hzc htar htar'
        · have hb := ((hr.bound c hc (T.edge z)).mpr
              ⟨hcz, by simpa only [T.edge_edge] using hzc⟩).1
          exact Or.inr ⟨c, hc, T.edge z, hcz, hleft.symm ▸ hb,
            htar.trans (origin_vertex_step z).symm, htar'⟩
      · have hn : ∀ c ∈ h.holes, T.edge z ∉ c := fun c hc he => hh ⟨c, hc, he⟩
        have hs := hv.edge_mem_of_no_hole hz hn
        apply Or.inl
        rw [vertex_eq_face_edge, hf.face _ hs, hf.edge _ hz hn]
        exact ⟨face_mem_sides.mpr hs, by
          rw [← vertex_eq_face_edge, origin_vertex_step, hfz]⟩
    · by_cases hm : T.leftFace (T.vertex z) ∈ R c
      · exact Or.inr ⟨c, hc, a, ha, hm, he.trans (origin_vertex_step z).symm, hu⟩
      · have hz' := ((hr.bound c hc z).mp ⟨hz, fun hh => hm (hleft.symm ▸ hh)⟩).1
        exact exit c hc a z ha hz' he hu
  let s := {z | T.vertex.SameCycle x z}
  have hs : T.vertex.IsCycleOn s := by
    refine ⟨T.vertex.bijOn (fun a => ?_), fun a ha b hb => ha.symm.trans hb⟩
    exact Equiv.Perm.sameCycle_apply_right
  obtain ⟨n, rfl⟩ := hs.exists_pow_eq' (T.locallyFinite x)
    (Equiv.Perm.SameCycle.refl _ _) (show y ∈ s from Quotient.eq.mp he)
  have hp (m : ℕ) : P ((T.vertex ^ m) x) := by
    induction m with
    | zero => exact Or.inl ⟨hx, rfl⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact step _ ih
  rcases hp n with ⟨_, hh⟩ | ⟨c, hc, a, ha, hh, _, _⟩
  · exact hh.symm
  · exact False.elim (((hr.cover _).mpr ⟨c, hc, hh⟩) hy)

/-- A reverse isomorphism inverts the given isomorphism on revealed sides. -/
theorem exists_inverse_iso {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) (hj : Valid j) {R} (hr : IsRegions h R) :
    ∃ g, IsIso g j h ∧ Set.LeftInvOn g f h.sides := by
  obtain ⟨g, hg⟩ := same_symm hv hj ⟨f, hf⟩
  have hid : IsIso id h h := by
    refine ⟨Set.bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have hd : across (id : T.Dart → T.Dart) = id := funext T.edge_edge
    simp [hd]
  exact ⟨g, hg, isIso_eqOn_of_connected hv hr.connected (isIso_comp hv hf hg) hid⟩

/-- An isomorphism preserves and reflects equality of origins of revealed sides. -/
theorem isIso_origin_eq_iff {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    {x y : T.Dart} (hx : x ∈ h.sides) (hy : y ∈ h.sides) :
    T.origin x = T.origin y ↔ U.origin (f x) = U.origin (f y) := by
  refine ⟨origin_preserved hf hv hr hr' hx hy, fun he => ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_inverse_iso hf hv hj hr
  have he' := origin_preserved hg hj hr' hr (hf.bijOn.mapsTo hx) (hf.bijOn.mapsTo hy) he
  rwa [hgf hx, hgf hy] at he'

/-- An isomorphism preserves and reflects equality of targets of revealed sides. -/
theorem isIso_target_eq_iff {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    {x y : T.Dart} (hx : x ∈ h.sides) (hy : y ∈ h.sides) :
    T.target x = T.target y ↔ U.target (f x) = U.target (f y) := by
  simpa only [origin_face_eq_target, hf.face x hx, hf.face y hy] using
    isIso_origin_eq_iff hf hv hj hr hr' (face_mem_sides.mpr hx) (face_mem_sides.mpr hy)

/-- For darts with revealed opposite sides, `across` preserves their origin and target equalities.
This applies to hole darts and to the darts of the external boundary. -/
theorem isIso_across_incidence {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    {x y : T.Dart} (hx : T.edge x ∈ h.sides) (hy : T.edge y ∈ h.sides) :
    (T.origin x = T.origin y ↔ U.origin (across f x) = U.origin (across f y)) ∧
      (T.target x = T.target y ↔ U.target (across f x) = U.target (across f y)) := by
  constructor
  · rw [origin_across_eq hf hx, origin_across_eq hf hy,
      ← origin_vertex_step x, ← origin_vertex_step y]
    exact isIso_origin_eq_iff hf hv hj hr hr'
      (vertex_eq_face_edge x ▸ face_mem_sides.mpr hx)
      (vertex_eq_face_edge y ▸ face_mem_sides.mpr hy)
  · rw [target_across_eq, target_across_eq]
    exact isIso_origin_eq_iff hf hv hj hr hr' hx hy

private theorem external_preserved (hp : 0 < T.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h)
    {x : T.Dart} (hx : T.leftFace x = T.externalFace) :
    U.leftFace (f x) = U.externalFace := by
  let s : Set T.Dart := {d | T.leftFace d = T.externalFace}
  have hs : s.Finite := Set.finite_of_ncard_ne_zero hp.ne'
  have hc : T.face.IsCycleOn s := by
    refine ⟨T.face.bijOn (fun a => ?_), fun a ha b hb => ?_⟩
    · change T.leftFace (T.face a) = T.externalFace ↔ T.leftFace a = T.externalFace
      rw [leftFace_face]
    · exact Quotient.eq.mp (ha.trans hb.symm)
  obtain ⟨n, rfl⟩ := hc.exists_pow_eq' hs (show T.edge T.root ∈ s from rfl) hx
  have hpow (m : ℕ) :
      (T.face ^ m) (T.edge T.root) ∈ h.sides ∧
        U.leftFace (f ((T.face ^ m) (T.edge T.root))) = U.externalFace := by
    induction m with
    | zero => exact ⟨hv.root_side, congrArg U.leftFace hf.root⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hf.face _ ih.1, leftFace_face]
      exact ⟨face_mem_sides.mpr ih.1, ih.2⟩
  exact (hpow n).2

/-- An isomorphism carries the external face onto the external face. -/
theorem isIso_external_iff (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h) (hj : Valid j)
    {R} (hr : IsRegions h R) {x : T.Dart} (hx : x ∈ h.sides) :
    T.leftFace x = T.externalFace ↔ U.leftFace (f x) = U.externalFace := by
  refine ⟨external_preserved hp hf hv, fun he => ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_inverse_iso hf hv hj hr
  simpa only [hgf hx] using external_preserved hp' hg hj he

/-- Boundary darts correspond under the map across the revealed sides. -/
theorem isIso_boundary_mem_iff (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h) (hj : Valid j)
    {R} (hr : IsRegions h R) {x : T.Dart} (hx : T.edge x ∈ h.sides) :
    x ∈ T.boundary ↔ across f x ∈ U.boundary := by
  rw [boundary_mem hp, boundary_mem hp']
  simpa only [across, U.edge_edge] using isIso_external_iff hp hp' hf hv hj hr hx

/-- A revealed origin belongs to the boundary exactly when its image does. -/
theorem isIso_boundaryVertex_iff (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h) (hj : Valid j)
    {R R'} (hr : IsRegions h R) (hr' : IsRegions j R') {x : T.Dart} (hx : x ∈ h.sides) :
    T.origin x ∈ T.boundaryVertices ↔ U.origin (f x) ∈ U.boundaryVertices := by
  constructor
  · intro ⟨b, he, hb⟩
    have hs : b ∈ h.sides := by
      change T.leftFace b ∈ h.faces
      rw [hb]
      exact hv.external
    exact ⟨f b, (isIso_origin_eq_iff hf hv hj hr hr' hs hx).mp he,
      (isIso_external_iff hp hp' hf hv hj hr hs).mp hb⟩
  · intro ⟨b, he, hb⟩
    have hs : b ∈ j.sides := by
      change U.leftFace b ∈ j.faces
      rw [hb]
      exact hj.external
    obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hs
    exact ⟨a, (isIso_origin_eq_iff hf hv hj hr hr' ha hx).mpr he,
      (isIso_external_iff hp hp' hf hv hj hr ha).mpr hb⟩

/-- Isomorphic reachable states have the same number of exposed inner vertices. -/
theorem same_innerVertices (hR : ReachableRegions) {T₀ U₀ : Triangulation}
    {H : WithHoles T₀.toRootedMap} {J : WithHoles U₀.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable) (hs : H.Same J) :
    H.innerVertices = J.innerVertices := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨R, hr⟩ := hR T₀ H hH
  obtain ⟨R', hr'⟩ := hR U₀ J hJ
  have hv := valid_of_reachable hH
  have hj := valid_of_reachable hJ
  let s := H.vertices \ T₀.boundaryVertices
  let t := J.vertices \ U₀.boundaryVertices
  have repr (x : T₀.Vertex) (hx : x ∈ s) : ∃ d ∈ H.sides, T₀.origin d = x := hx.1
  let pick (x : T₀.Vertex) (hx : x ∈ s) := (repr x hx).choose
  have spec (x : T₀.Vertex) (hx : x ∈ s) :
      pick x hx ∈ H.sides ∧ T₀.origin (pick x hx) = x := (repr x hx).choose_spec
  change s.ncard = t.ncard
  apply Set.ncard_congr (fun x hx => U₀.origin (f (pick x hx)))
  · intro x hx
    obtain ⟨hd, he⟩ := spec x hx
    refine ⟨⟨_, hf.bijOn.mapsTo hd, rfl⟩, fun hb => hx.2 ?_⟩
    exact he ▸ (isIso_boundaryVertex_iff T₀.perimeter_pos U₀.perimeter_pos
      hf hv hj hr hr' hd).mpr hb
  · intro x y hx hy he
    obtain ⟨hd, hdx⟩ := spec x hx
    obtain ⟨he', hey⟩ := spec y hy
    exact hdx.symm.trans (((isIso_origin_eq_iff hf hv hj hr hr' hd he').mpr he).trans hey)
  · intro y hy
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ J.sides, U₀.origin b = y := hy.1
    obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hb
    have hm : T₀.origin a ∈ s := ⟨⟨a, ha, rfl⟩, fun he => hy.2
      ((isIso_boundaryVertex_iff T₀.perimeter_pos U₀.perimeter_pos hf hv hj hr hr' ha).mp he)⟩
    have hh := spec _ hm
    exact ⟨_, hm, (isIso_origin_eq_iff hf hv hj hr hr' hh.1 ha).mp hh.2⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
