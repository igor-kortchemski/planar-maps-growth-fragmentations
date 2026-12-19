/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.Iterate
public import PlanarMapsGrowthFragmentations.Defs.Peeling

/-!
# Incidence invariants for peeling

The incidence invariant tracks the side supporting each hole dart and accounts for every exposed
side opposite an unrevealed face. An edge can retain a hole entry even after both adjacent faces
have been revealed, because the two sides are only glued when its trivial filling is peeled.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations

namespace PeelingD2

variable {T : RootedMap}

/-- Incidence data preserved by peeling, including the rooted external face. -/
structure Valid (h : WithHoles T) : Prop where
  external : T.externalFace ∈ h.faces
  nonempty : ∀ c ∈ h.holes, c ≠ []
  right_side : ∀ c ∈ h.holes, ∀ d ∈ c, T.edge d ∈ h.sides
  frontier : ∀ d, T.edge d ∈ h.sides → d ∉ h.sides → ∃ c ∈ h.holes, d ∈ c

private theorem leftFace_eq_iff {d e : T.Dart} :
    T.leftFace d = T.leftFace e ↔ T.face.SameCycle d e :=
  Quotient.eq

/-- Advancing by one face step preserves the face. -/
theorem leftFace_face (d : T.Dart) : T.leftFace (T.face d) = T.leftFace d :=
  leftFace_eq_iff.mpr ((Equiv.Perm.SameCycle.refl _ _).apply_left)

private theorem face_cycle (d : T.Dart) :
    T.face.IsCycleOn {e | T.leftFace e = T.leftFace d} := by
  apply And.intro
  · exact T.face.bijOn (fun e => by simp only [mem_ofPred_eq, leftFace_face])
  · intro a ha b hb
    exact leftFace_eq_iff.mp (ha.trans hb.symm)

private theorem boundary_step (d : T.Dart) :
    T.edge (T.vertex.symm (T.edge d)) = T.face.symm (T.edge d) := by
  simp [RootedMap.face, ← Equiv.symm_apply_eq, T.edge_edge]

private theorem boundary_iterate (n : ℕ) (d : T.Dart) :
    T.edge ((fun e => T.vertex.symm (T.edge e))^[n] d) =
      (T.face⁻¹ ^ n) (T.edge d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, Equiv.Perm.mul_apply, ih, boundary_step]
    rfl

/-- The initial cycle consists of the opposites of the external face darts. -/
theorem boundary_mem (hp : 0 < T.perimeter) (d : T.Dart) :
    d ∈ T.boundary ↔ T.leftFace (T.edge d) = T.externalFace := by
  let s : Set T.Dart := {e | T.leftFace e = T.externalFace}
  have hs : s.Finite := Set.finite_of_ncard_ne_zero hp.ne'
  have hc : (T.face⁻¹).IsCycleOn s := (face_cycle (T.edge T.root)).inv
  let t := hs.toFinset
  have ht : (↑t : Set T.Dart) = s := hs.coe_toFinset
  have hcard : t.card = T.perimeter := (s.ncard_eq_toFinset_card hs).symm
  have hr : T.edge T.root ∈ t := by rw [← Finset.mem_coe, ht]; rfl
  have hct : (T.face⁻¹).IsCycleOn (↑t : Set T.Dart) := ht ▸ hc
  change d ∈ T.boundary ↔ T.edge d ∈ s
  rw [← ht]
  simp only [RootedMap.boundary, List.mem_iterate, ← hcard]
  constructor
  · rintro ⟨n, -, hn⟩
    rw [hn, boundary_iterate]
    exact hct.1.mapsTo.perm_pow n hr
  · intro hd
    obtain ⟨n, hn, he⟩ := hct.exists_pow_eq hr hd
    exact ⟨n, hn, T.edge.injective (he.symm.trans (boundary_iterate n T.root).symm)⟩

/-- Following the initial contour for its perimeter returns to the root. -/
theorem boundary_return (hp : 0 < T.perimeter) :
    (fun d => T.vertex.symm (T.edge d))^[T.perimeter] T.root = T.root := by
  let s : Set T.Dart := {d | T.leftFace d = T.externalFace}
  have hs : s.Finite := Set.finite_of_ncard_ne_zero hp.ne'
  have ht : (↑hs.toFinset : Set T.Dart) = s := hs.coe_toFinset
  have hc : (T.face⁻¹).IsCycleOn (↑hs.toFinset : Set T.Dart) := by
    rw [ht]
    exact (face_cycle (T.edge T.root)).inv
  have hr : T.edge T.root ∈ hs.toFinset := by rw [← Finset.mem_coe, ht]; rfl
  have hn := hc.pow_card_apply hr
  rw [← s.ncard_eq_toFinset_card hs] at hn
  apply T.edge.injective
  rw [boundary_iterate]
  exact hn

/-- An internal triangle returns to its first dart after three face steps. -/
theorem triangle_return (T₀ : Triangulation) {d : T₀.Dart}
    (hd : T₀.leftFace d ≠ T₀.externalFace) :
    T₀.face (T₀.face (T₀.face d)) = d := by
  let s : Set T₀.Dart := {e | T₀.leftFace e = T₀.leftFace d}
  have hcard : s.ncard = 3 := T₀.triangle d hd
  have hs : s.Finite := Set.finite_of_ncard_ne_zero (by simp [hcard])
  have ht : (↑hs.toFinset : Set T₀.Dart) = s := hs.coe_toFinset
  have hc : T₀.face.IsCycleOn (↑hs.toFinset : Set T₀.Dart) := by
    rw [ht]
    exact face_cycle d
  have hr : d ∈ hs.toFinset := by rw [← Finset.mem_coe, ht]; rfl
  have hn := hc.pow_card_apply hr
  rw [← s.ncard_eq_toFinset_card hs, hcard] at hn
  simpa [pow_succ, Equiv.Perm.mul_apply] using hn

/-- The initial contour lists every boundary dart exactly once. -/
theorem boundary_nodup (hp : 0 < T.perimeter) : T.boundary.Nodup := by
  let s : Set T.Dart := {d | T.leftFace d = T.externalFace}
  have hs : s.Finite := Set.finite_of_ncard_ne_zero hp.ne'
  have ht : (↑hs.toFinset : Set T.Dart) = s := hs.coe_toFinset
  have hc : (T.face⁻¹).IsCycleOn (↑hs.toFinset : Set T.Dart) := by
    rw [ht]
    exact (face_cycle (T.edge T.root)).inv
  have hr : T.edge T.root ∈ hs.toFinset := by rw [← Finset.mem_coe, ht]; rfl
  have he := hc.injOn_pow_apply hr
  rw [← s.ncard_eq_toFinset_card hs] at he
  apply List.nodup_iff_injective_getElem.mpr
  intro i j hij
  have hi : i.val < T.perimeter := by simpa [RootedMap.boundary] using i.isLt
  have hj : j.val < T.perimeter := by simpa [RootedMap.boundary] using j.isLt
  apply Fin.ext (he hi hj ?_)
  simp only [RootedMap.boundary, List.getElem_iterate] at hij
  simpa only [boundary_iterate] using congrArg T.edge hij

/-- At the start every external side supports a dart of the initial hole. -/
theorem Valid.start (hp : 0 < T.perimeter) : Valid (WithHoles.start T) := by
  constructor
  · exact Set.mem_singleton _
  · intro c hc
    obtain rfl : c = T.boundary := List.mem_singleton.mp hc
    intro he
    have := (boundary_mem hp T.root).mpr rfl
    simp [he] at this
  · intro c hc d hd
    obtain rfl : c = T.boundary := List.mem_singleton.mp hc
    exact Set.mem_singleton_iff.mpr ((boundary_mem hp d).mp hd)
  · intro d hd _
    exact ⟨T.boundary, by simp [WithHoles.start], (boundary_mem hp d).mpr hd⟩

private theorem mem_peel_sides (h : WithHoles T) (d e : T.Dart) :
    d ∈ (h.peel e).sides ↔ T.leftFace d = T.leftFace e ∨ d ∈ h.sides :=
  Set.mem_insert_iff

/-- Rotating a hole to one of its darts recovers that dart followed by its remaining arc. -/
theorem cons_after {c : List T.Dart} {d : T.Dart} (hd : d ∈ c) :
    d :: WithHoles.after d c = c.rotate (c.idxOf d) := by
  have hlt : c.idxOf d < c.length := List.idxOf_lt_length_iff.mpr hd
  have hhead : (c.rotate (c.idxOf d))[0]? = some d := by
    rw [List.getElem?_eq_getElem (by simpa using Nat.zero_lt_of_lt hlt)]
    simp [List.getElem_rotate, Nat.mod_eq_of_lt hlt, List.getElem_idxOf hlt]
  cases hr : c.rotate (c.idxOf d) with
  | nil => simp [hr] at hhead
  | cons a l =>
    simp [hr] at hhead
    simp [WithHoles.after, hr, hhead]

private theorem mem_after {c : List T.Dart} {d e : T.Dart} (hd : d ∈ c) :
    e ∈ d :: WithHoles.after d c ↔ e ∈ c := by
  rw [cons_after hd, List.mem_rotate]

/-- Every dart of an internal triangular face occurs among its three successive darts. -/
theorem face_triangle (T₀ : Triangulation) (e d : T₀.Dart)
    (he : T₀.leftFace e ≠ T₀.externalFace) (hd : T₀.leftFace d = T₀.leftFace e) :
    d = e ∨ d = T₀.face e ∨ d = T₀.face (T₀.face e) := by
  let s : Set T₀.Dart := {a | T₀.leftFace a = T₀.leftFace e}
  have hcard : s.ncard = 3 := T₀.triangle e he
  have hs : s.Finite := Set.finite_of_ncard_ne_zero (by simp [hcard])
  let t := hs.toFinset
  have ht : (↑t : Set T₀.Dart) = s := hs.coe_toFinset
  have htc : t.card = 3 := (s.ncard_eq_toFinset_card hs).symm.trans hcard
  have hc : T₀.face.IsCycleOn (↑t : Set T₀.Dart) := ht ▸ face_cycle e
  have ht₁ : e ∈ t := by rw [← Finset.mem_coe, ht]; rfl
  have ht₂ : d ∈ t := by rw [← Finset.mem_coe, ht]; exact hd
  obtain ⟨n, hn, rfl⟩ := hc.exists_pow_eq ht₁ ht₂
  rw [htc] at hn
  interval_cases n <;> simp [pow_succ, Equiv.Perm.mul_apply]

private theorem mem_peelHole_iff {d e : T.Dart} {l : List T.Dart}
    (hne : l ≠ [T.edge d]) :
    e ∈ (WithHoles.peelHole d l).flatten ↔
      e = T.edge (T.face d) ∨ e = T.edge (T.face (T.face d)) ∨ e ∈ l := by
  let P : T.Dart → Bool := fun x => decide (T.origin x ≠ T.origin (T.face (T.face d)))
  have hp := congrArg (e ∈ ·) (List.takeWhile_append_dropWhile (p := P) (l := l))
  simp only [List.mem_append] at hp
  unfold WithHoles.peelHole
  rw [ite_eq_right hne]
  split <;> simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
    List.mem_cons]
  · change (e = T.edge (T.face d) ∨ e ∈ l.takeWhile P) ∨
      (e = T.edge (T.face (T.face d)) ∨ e ∈ l.dropWhile P) ↔ _
    rw [← hp]
    tauto
  · tauto

private theorem peelHole_nonempty {d : T.Dart} {l c : List T.Dart}
    (hc : c ∈ WithHoles.peelHole d l) : c ≠ [] := by
  unfold WithHoles.peelHole at hc
  split at hc
  · simp at hc
  · dsimp only at hc
    split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp
    · rw [List.mem_singleton] at hc
      simp [hc]

private theorem peelHole_mem_peel {h : WithHoles T} {c q : List T.Dart} {d : T.Dart}
    (hc : c ∈ h.holes) (hd : d ∈ c) (hq : q ∈ WithHoles.peelHole d (WithHoles.after d c)) :
    q ∈ (h.peel d).holes := by
  exact List.mem_flatMap.mpr ⟨c, hc, by simpa [hd] using hq⟩

/-- Revealing a triangle or closing a trivial hole preserves the incidence invariant. -/
theorem Valid.peel {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap} (hv : Valid h)
    {d : T₀.Dart} (hd : ∃ c ∈ h.holes, d ∈ c) : Valid (h.peel d) := by
  have hold {e : T₀.Dart} (he : e ∈ h.sides) : e ∈ (h.peel d).sides :=
    (mem_peel_sides h e d).mpr (Or.inr he)
  have hopen {e : T₀.Dart} (he : T₀.leftFace e = T₀.leftFace d) :
      e ∈ (h.peel d).sides := (mem_peel_sides h e d).mpr (Or.inl he)
  have hnew (c : List T₀.Dart) (hc : c ∈ h.holes)
      (hdc : d ∈ c) (hne : WithHoles.after d c ≠ [T₀.edge d]) {e : T₀.Dart}
      (he : e = T₀.edge (T₀.face d) ∨ e = T₀.edge (T₀.face (T₀.face d)) ∨
        e ∈ WithHoles.after d c) : ∃ q ∈ (h.peel d).holes, e ∈ q := by
    obtain ⟨q, hq, heq⟩ := List.mem_flatten.mp ((mem_peelHole_iff hne).mpr he)
    exact ⟨q, peelHole_mem_peel hc hdc hq, heq⟩
  constructor
  · exact Or.inr hv.external
  · intro q hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc] at hq
      exact peelHole_nonempty hq
    · rw [ite_eq_right hdc, List.mem_singleton] at hq
      exact hq ▸ hv.nonempty _ hc
  · intro q hq e he
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc] at hq
      by_cases hclose : WithHoles.after d c = [T₀.edge d]
      · simp [WithHoles.peelHole, hclose] at hq
      · have hm := List.mem_flatten.mpr ⟨q, hq, he⟩
        rcases (mem_peelHole_iff hclose).mp hm with rfl | rfl | ht
        · rw [T₀.edge_edge]
          exact hopen (leftFace_face _)
        · rw [T₀.edge_edge]
          exact hopen ((leftFace_face _).trans (leftFace_face _))
        · exact hold (hv.right_side _ hc _ ((mem_after hdc).mp (List.mem_cons_of_mem _ ht)))
    · rw [ite_eq_right hdc, List.mem_singleton] at hq
      exact hold (hv.right_side _ hc _ (hq ▸ he))
  · intro e he hm
    have hed : e ≠ d := fun h => hm (h ▸ hopen rfl)
    by_cases heold : T₀.edge e ∈ h.sides
    · obtain ⟨c, hc, hce⟩ := hv.frontier _ heold (hm ∘ hold)
      by_cases hdc : d ∈ c
      · have ht : e ∈ WithHoles.after d c :=
          (List.mem_cons.mp ((mem_after hdc).mpr hce)).resolve_left hed
        have hne : WithHoles.after d c ≠ [T₀.edge d] := by
          intro hclose
          rw [hclose, List.mem_singleton] at ht
          exact hm (ht.symm ▸ hold (hv.right_side _ hc _ hdc))
        exact hnew _ hc hdc hne (Or.inr (Or.inr ht))
      · exact ⟨c, List.mem_flatMap.mpr ⟨c, hc, by simp [hdc]⟩, hce⟩
    · have he := ((mem_peel_sides h _ _).mp he).resolve_right heold
      obtain ⟨c, hc, hd⟩ := hd
      have hd' : T₀.edge d ∈ h.sides := hv.right_side _ hc _ hd
      have hf : d ∉ h.sides := by
        intro hfd
        apply heold
        change T₀.leftFace (T₀.edge e) ∈ h.faces
        rwa [he]
      have hne : WithHoles.after d c ≠ [T₀.edge d] := by
        intro hclose
        have hmem : T₀.edge d ∈ c := (mem_after hd).mp (by simp [hclose])
        exact hf (by simpa only [T₀.edge_edge] using hv.right_side _ hc _ hmem)
      have hface : T₀.leftFace d ≠ T₀.externalFace := by
        intro hh
        apply hf
        change T₀.leftFace d ∈ h.faces
        rw [hh]
        exact hv.external
      rcases face_triangle T₀ _ _ hface he with h₀ | h₁ | h₂
      · have : e = T₀.edge d := T₀.edge.injective (h₀.trans (T₀.edge_edge _).symm)
        exact False.elim (hm (hold (this.symm ▸ hd')))
      · exact hnew _ hc hd hne (Or.inl (T₀.edge.injective (h₁.trans (T₀.edge_edge _).symm)))
      · exact hnew _ hc hd hne
          (Or.inr (Or.inl (T₀.edge.injective (h₂.trans (T₀.edge_edge _).symm))))

/-- Every reachable state of a triangulation satisfies the incidence invariant. -/
theorem valid_of_reachable {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap}
    (hh : h.Reachable) : Valid h := by
  induction hh with
  | start => exact Valid.start T₀.perimeter_pos
  | peel _ _ _ hd ih => exact ih.peel hd

/-- The root side is present throughout the exploration. -/
theorem Valid.root_side {h : WithHoles T} (hv : Valid h) :
    T.edge T.root ∈ h.sides :=
  hv.external

/-- Revealed sides contain the entire left face of each of their darts. -/
theorem face_mem_sides {h : WithHoles T} {d : T.Dart} :
    T.face d ∈ h.sides ↔ d ∈ h.sides := by
  change T.leftFace (T.face d) ∈ h.faces ↔ T.leftFace d ∈ h.faces
  rw [leftFace_face]

/-- A side with no hole entry across it has its opposite side in the explored map. -/
theorem Valid.edge_mem_of_no_hole {h : WithHoles T} (hv : Valid h)
    {d : T.Dart} (hd : d ∈ h.sides) (hn : ∀ c ∈ h.holes, T.edge d ∉ c) :
    T.edge d ∈ h.sides := by
  by_contra he
  obtain ⟨c, hc, hem⟩ := hv.frontier (T.edge d) (by rwa [T.edge_edge]) he
  exact hn c hc hem

/-- A state without holes has revealed every face. -/
theorem Valid.faces_eq_univ_of_no_holes {h : WithHoles T} (hv : Valid h)
    (hn : h.holes = []) : h.faces = Set.univ := by
  have he (d : T.Dart) : T.edge d ∈ h.sides ↔ d ∈ h.sides := by
    refine ⟨fun hd => ?_, fun hd => hv.edge_mem_of_no_hole hd (by simp [hn])⟩
    simpa only [T.edge_edge] using hv.edge_mem_of_no_hole hd (by simp [hn])
  have hvx (d : T.Dart) : T.vertex d ∈ h.sides ↔ d ∈ h.sides := by
    have hh : T.face (T.edge d) = T.vertex d := by
      change T.vertex (T.edge (T.edge d)) = T.vertex d
      rw [T.edge_edge]
    rw [← hh, face_mem_sides, he]
  have hg (g : Equiv.Perm T.Dart) (hg : g ∈ Subgroup.closure {T.edge, T.vertex}) :
      ∀ d, g d ∈ h.sides ↔ d ∈ h.sides := by
    induction hg using Subgroup.closure_induction with
    | mem g hm =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact he
      · exact hvx
    | one => exact fun _ => Iff.rfl
    | mul f g _ _ hf hg =>
      exact fun d => (hf (g d)).trans (hg d)
    | inv f _ hf =>
      intro d
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hf (f.symm d)).symm
  apply Set.eq_univ_of_forall
  intro F
  obtain ⟨d⟩ := F
  change d ∈ h.sides
  obtain ⟨g, hgc, rfl⟩ := T.connected d
  exact (hg g hgc _).mpr ((he _).mp hv.root_side)

/-- Every deterministic exploration takes reachable values. -/
theorem explore_reachable (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ) :
    (A.explore T₀ n).Reachable := by
  induction n with
  | zero => exact WithHoles.Reachable.start
  | succ n ih =>
    rw [PeelingAlgorithm.explore]
    split
    · exact WithHoles.Reachable.peel _ _ ih (A.mem_hole _ _ _ (by assumption))
    · exact ih

end PeelingD2

end PlanarMapsGrowthFragmentations
