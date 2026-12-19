/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Regions
public import PlanarMapsGrowthFragmentations.Peeling.Events

/-!
# Glued edges of a peeling state

Revealed faces and glued edges persist. Peeling glues the selected edge, including when both
sides of that edge already belong to revealed faces.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}

/-- The regions hypothesis for reachable states of triangulations. -/
def ReachableRegions : Prop :=
  ∀ (T : Triangulation) (h : WithHoles T.toRootedMap), h.Reachable → ∃ R, IsRegions h R

/-- A dart occurs on the contour of a hole. -/
def OnHole (h : WithHoles T) (d : T.Dart) : Prop := ∃ c ∈ h.holes, d ∈ c

/-- Both sides of the edge are revealed and its sides have been glued. -/
def Glued (h : WithHoles T) (d : T.Dart) : Prop :=
  d ∈ h.sides ∧ T.edge d ∈ h.sides ∧ ¬ OnHole h d ∧ ¬ OnHole h (T.edge d)

/-- The sides after a peel are the old sides together with the peeled face. -/
theorem mem_sides_peel {d e : T.Dart} :
    e ∈ (h.peel d).sides ↔ T.leftFace e = T.leftFace d ∨ e ∈ h.sides :=
  Set.mem_insert_iff

/-- Peeling increases the set of revealed sides. -/
theorem sides_subset_peel (h : WithHoles T) (d : T.Dart) : h.sides ⊆ (h.peel d).sides :=
  fun _ he => mem_sides_peel.mpr (Or.inr he)

/-- An isomorphism carries hole darts to hole darts via the opposite revealed side. -/
theorem onHole_across_iff {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    OnHole j (across f d) ↔ OnHole h d := by
  unfold OnHole
  rw [hf.holes]
  constructor
  · intro ⟨_, hc, hd'⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hd'
    have hde : e = d := T.edge.injective
      (hf.bijOn.injOn (hv.right_side _ hcm _ he) hd (U.edge.injective heq))
    exact ⟨c, hcm, hde ▸ he⟩
  · intro ⟨c, hc, he⟩
    exact ⟨_, List.mem_map_of_mem hc, List.mem_map_of_mem he⟩

/-- A hole dart has a revealed left face exactly when its opposite is in the same hole. -/
theorem IsRegions.side_iff_opposite_mem {R} (hr : IsRegions h R) (hv : Valid h)
    {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c) :
    d ∈ h.sides ↔ T.edge d ∈ c := by
  constructor
  · intro hs
    by_contra he
    have hm := ((hr.bound c hc d).mpr ⟨hd, he⟩).1
    exact ((hr.cover _).mpr ⟨c, hc, hm⟩) hs
  · intro he
    simpa only [T.edge_edge] using hv.right_side _ hc _ he

/-- A rotated hole lists the same darts as the original hole. -/
theorem mem_cons_after_iff {c : List T.Dart} {d e : T.Dart} (hd : d ∈ c) :
    e ∈ d :: after d c ↔ e ∈ c := by
  rw [cons_after hd, List.mem_rotate]

/-- Origins distinguish darts of a simple cycle. -/
theorem SimpleCycle.origin_injOn {c : List T.Dart} (hs : SimpleCycle c) :
    Set.InjOn T.origin {d | d ∈ c} :=
  fun _ hx _ hy he => List.inj_on_of_nodup_map hs.distinct_origins hx hy he

/-- The vertex rotation crosses an edge and then follows its face. -/
theorem vertex_eq_face_edge (d : T.Dart) : T.vertex d = T.face (T.edge d) := by
  change T.vertex d = T.vertex (T.edge (T.edge d))
  rw [T.edge_edge]

/-- Rotating a dart around its vertex preserves the origin. -/
theorem origin_vertex_step (d : T.Dart) : T.origin (T.vertex d) = T.origin d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- Following a face exchanges the origin for the target of the current dart. -/
theorem origin_face_eq_target (d : T.Dart) : T.origin (T.face d) = T.target d :=
  origin_vertex_step (T.edge d)

theorem walk_cons_parts {d : T.Dart} {l : List T.Dart} {x y : T.Vertex}
    (hw : Walk x (d :: l) y) : x = T.origin d ∧ Walk (T.target d) l y := by
  cases hw with
  | cons _ hw => exact ⟨rfl, hw⟩

/-- After a chosen dart the remaining arc runs from its target back to its origin. -/
theorem SimpleCycle.walk_after {c : List T.Dart} (hs : SimpleCycle c) {d : T.Dart}
    (hd : d ∈ c) : Walk (T.target d) (after d c) (T.origin d) := by
  obtain ⟨x, hw⟩ := (hs.rotate_at hd).closed
  obtain ⟨rfl, hw⟩ := walk_cons_parts hw
  exact hw

/-- When both darts are in a simple hole, the rotated hole consists of just those darts. -/
theorem SimpleCycle.after_eq_opposite {c : List T.Dart} (hs : SimpleCycle c) {d : T.Dart}
    (hd : d ∈ c) (he : T.edge d ∈ c) : after d c = [T.edge d] := by
  have hw := hs.walk_after hd
  have hm := (mem_cons_after_iff hd (e := T.edge d)).mpr he
  cases hl : after d c with
  | nil =>
    rw [hl] at hm
    exact False.elim (T.edge_ne d (by simpa using hm))
  | cons a l =>
    rw [hl] at hw
    obtain ⟨ha, hw⟩ := walk_cons_parts hw
    have hae : a = T.edge d := hs.origin_injOn
      ((mem_cons_after_iff hd).mp (by simp [hl])) he ha.symm
    subst a
    cases l with
    | nil => rfl
    | cons b l =>
      have hb := (walk_cons_parts hw).1
      have hbd : b = d := hs.origin_injOn
        ((mem_cons_after_iff hd).mp (by simp [hl])) hd
        (hb.symm.trans (congrArg T.origin (T.edge_edge d)))
      subst b
      have hn := (hs.rotate_at hd).nodup
      simp [hl] at hn

/-- Closing a hole is exactly the case where the peeled side was already revealed. -/
theorem IsRegions.close_iff_side {R} (hr : IsRegions h R) (hv : Valid h)
    {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c) :
    after d c = [T.edge d] ↔ d ∈ h.sides := by
  rw [hr.side_iff_opposite_mem hv hc hd]
  exact ⟨fun he => (mem_cons_after_iff hd).mp (by simp [he]),
    (hr.simple c hc).after_eq_opposite hd⟩

/-- The non-closing replacement contours retain the unpeeled arc and add two darts. -/
theorem mem_flatten_peelHole {d e : T.Dart} {l : List T.Dart} (hne : l ≠ [T.edge d]) :
    e ∈ (peelHole d l).flatten ↔
      e = T.edge (T.face d) ∨ e = T.edge (T.face (T.face d)) ∨ e ∈ l := by
  let P : T.Dart → Bool := fun x => decide (T.origin x ≠ T.origin (T.face (T.face d)))
  have hp := congrArg (e ∈ ·) (List.takeWhile_append_dropWhile (p := P) (l := l))
  simp only [List.mem_append] at hp
  unfold peelHole
  rw [ite_eq_right hne]
  split <;> simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
    List.mem_cons]
  · change (e = T.edge (T.face d) ∨ e ∈ l.takeWhile P) ∨
      (e = T.edge (T.face (T.face d)) ∨ e ∈ l.dropWhile P) ↔ _
    rw [← hp]
    tauto
  · tauto

/-- A glued edge stays glued when a hole dart is peeled. -/
theorem Glued.peel {R} (hr : IsRegions h R) (hv : Valid h)
    {d e : T.Dart} (he : Glued h e) : Glued (h.peel d) e := by
  have keep (a : T.Dart) (ha : ¬ OnHole h a) (ha' : T.edge a ∈ h.sides) :
      ¬ OnHole (h.peel d) a := by
    rintro ⟨q, hq, haq⟩
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc] at hq
      have hne : after d c ≠ [T.edge d] := by
        intro hclose
        simp [peelHole, hclose] at hq
      have hdn := fun hs => hne ((hr.close_iff_side hv hc hdc).mpr hs)
      have hm := (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hq, haq⟩)
      rcases hm with rfl | rfl | hm
      · exact hdn (face_mem_sides.mp (by simpa only [T.edge_edge] using ha'))
      · exact hdn (face_mem_sides.mp
          (face_mem_sides.mp (by simpa only [T.edge_edge] using ha')))
      · exact ha ⟨c, hc, (mem_cons_after_iff hdc).mp (List.mem_cons_of_mem _ hm)⟩
    · rw [ite_eq_right hdc, List.mem_singleton] at hq
      exact ha ⟨c, hc, hq ▸ haq⟩
  exact ⟨sides_subset_peel h d he.1, sides_subset_peel h d he.2.1,
    keep e he.2.2.1 he.2.1, keep (T.edge e) he.2.2.2 (by simpa only [T.edge_edge] using he.1)⟩

private theorem cycle_unique {l : List (List T.Dart)} (hl : l.Pairwise List.Disjoint)
    {c q : List T.Dart} (hc : c ∈ l) (hq : q ∈ l) {d : T.Dart} (hd : d ∈ c)
    (he : d ∈ q) : c = q := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    obtain ⟨hl₁, hl₂⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hc with hca | hc <;> rcases List.mem_cons.mp hq with hqa | hq
    · exact hca.trans hqa.symm
    · exact False.elim (List.disjoint_left.mp (hl₁ _ hq) (hca ▸ hd) he)
    · exact False.elim (List.disjoint_left.mp (hl₁ _ hc) (hqa ▸ he) hd)
    · exact ih hl₂ hc hq

/-- A dart belongs to at most one hole. -/
theorem IsRegions.hole_unique {R} (hr : IsRegions h R)
    {c q : List T.Dart} (hc : c ∈ h.holes) (hq : q ∈ h.holes) {d : T.Dart}
    (hd : d ∈ c) (he : d ∈ q) : c = q :=
  cycle_unique hr.darts_disjoint hc hq hd he

/-- The three successive darts of an internal triangular face are distinct. -/
theorem triangle_darts_ne (T₀ : Triangulation) {d : T₀.Dart}
    (hd : T₀.leftFace d ≠ T₀.externalFace) :
    T₀.face d ≠ d ∧ T₀.face (T₀.face d) ≠ d ∧
      T₀.face (T₀.face d) ≠ T₀.face d := by
  have ha : T₀.face d ≠ d := by
    intro he
    have hs : {e | T₀.leftFace e = T₀.leftFace d} = ({d} : Set T₀.Dart) := by
      ext e
      exact ⟨fun hm => by simpa [he] using face_triangle T₀ d e hd hm,
        fun hm => by simpa using congrArg T₀.leftFace (Set.mem_singleton_iff.mp hm)⟩
    have hcard := T₀.triangle d hd
    rw [hs, Set.ncard_singleton] at hcard
    omega
  refine ⟨ha, fun hb => ha ?_, fun hb => ha (T₀.face.injective hb)⟩
  have hr := triangle_return T₀ hd
  rwa [hb] at hr

/-- Peeling a hole dart glues its edge, including in the case of a trivial closure. -/
theorem glued_peeled {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap} {R}
    (hr : IsRegions H R) (hv : Valid H) {c : List T₀.Dart} (hc : c ∈ H.holes)
    {d : T₀.Dart} (hd : d ∈ c) : Glued (H.peel d) d := by
  have hright := hv.right_side _ hc _ hd
  have noOld (q : List T₀.Dart) (hq : q ∈ H.holes) (hn : d ∉ q) :
      T₀.edge d ∉ q := by
    intro he
    have hs : d ∈ H.sides := by simpa only [T₀.edge_edge] using hv.right_side _ hq _ he
    exact hn ((hr.hole_unique hc hq ((hr.side_iff_opposite_mem hv hc hd).mp hs) he) ▸ hd)
  have noNew (q : List T₀.Dart) (hq : q ∈ (H.peel d).holes) :
      d ∉ q ∧ T₀.edge d ∉ q := by
    obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
    by_cases hda : d ∈ a
    · rw [ite_eq_left hda] at hq
      by_cases hclose : after d a = [T₀.edge d]
      · simp [peelHole, hclose] at hq
      · have hnot := fun hs => hclose ((hr.close_iff_side hv ha hda).mpr hs)
        have hface : T₀.leftFace d ≠ T₀.externalFace := by
          intro he
          apply hnot
          change T₀.leftFace d ∈ H.faces
          rw [he]
          exact hv.external
        have htri := triangle_darts_ne T₀ hface
        constructor
        · intro hm
          rcases (mem_flatten_peelHole hclose).mp
              (List.mem_flatten.mpr ⟨q, hq, hm⟩) with he | he | he
          · have hh : T₀.face d = T₀.edge d :=
              T₀.edge.injective (he.symm.trans (T₀.edge_edge _).symm)
            exact hnot (face_mem_sides.mp (hh.symm ▸ hright))
          · have hh : T₀.face (T₀.face d) = T₀.edge d :=
              T₀.edge.injective (he.symm.trans (T₀.edge_edge _).symm)
            exact hnot (face_mem_sides.mp (face_mem_sides.mp (hh.symm ▸ hright)))
          · exact (List.nodup_cons.mp ((hr.simple _ ha).rotate_at hda).nodup).1 he
        · intro hm
          rcases (mem_flatten_peelHole hclose).mp
              (List.mem_flatten.mpr ⟨q, hq, hm⟩) with he | he | he
          · exact htri.1 (T₀.edge.injective he.symm)
          · exact htri.2.1 (T₀.edge.injective he.symm)
          · exact hnot ((hr.side_iff_opposite_mem hv ha hda).mpr
              ((mem_cons_after_iff hda).mp (List.mem_cons_of_mem _ he)))
    · rw [ite_eq_right hda, List.mem_singleton] at hq
      subst q
      exact ⟨hda, noOld _ ha hda⟩
  exact ⟨mem_sides_peel.mpr (Or.inl rfl), sides_subset_peel H d hright,
    fun ⟨q, hq, he⟩ => (noNew q hq).1 he, fun ⟨q, hq, he⟩ => (noNew q hq).2 he⟩

private theorem idxOf_map_eq {α β : Type*} (g : α → β) (d : α) (c : List α)
    (hg : ∀ a ∈ c, g a = g d ↔ a = d) : (c.map g).idxOf (g d) = c.idxOf d := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    by_cases h : a = d
    · subst a
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun he => h ((hg a (by simp)).mp he)),
        List.idxOf_cons_ne _ h, ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))]

/-- Rotating a hole to a selected dart commutes with the map on hole darts. -/
theorem after_map_across {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h)
    {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c) :
    after (across f d) (c.map (across f)) = (after d c).map (across f) := by
  unfold after
  rw [idxOf_map_eq (across f) d c, ← List.map_rotate, ← List.map_tail]
  intro a ha
  exact ⟨fun he => T.edge.injective
    (hf.bijOn.injOn (hv.right_side _ hc _ ha) (hv.right_side _ hc _ hd) (U.edge.injective he)),
    fun he => congrArg (across f) he⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
