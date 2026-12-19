/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaF
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingTranscript

/-!
# Exposed path certificates depend only on the explored map
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles PeelingD2

/-- Map a revealed vertex by any exposed side representing it. -/
noncomputable def exposedOriginMap {T U : RootedMap} (H : WithHoles T)
    (f : T.Dart → U.Dart) (x : T.Vertex) : U.Vertex :=
  if hx : x ∈ H.vertices then U.origin (f (Classical.choose hx)) else U.origin U.root

section Transport

variable {T U : Triangulation} {H : WithHoles T.toRootedMap} {J : WithHoles U.toRootedMap}
  {f : T.Dart → U.Dart} (hf : IsIso f H J) (hH : H.Reachable) (hJ : J.Reachable)

include hf hH hJ

/-- The vertex map agrees with the dart map at every exposed side. -/
theorem exposedOriginMap_origin {a : T.Dart} (ha : a ∈ H.sides) :
    exposedOriginMap H f (T.origin a) = U.origin (f a) := by
  have hx : T.origin a ∈ H.vertices := ⟨a, ha, rfl⟩
  rw [exposedOriginMap, dite_eq_left hx]
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  obtain ⟨S, hS⟩ := reachableRegions U J hJ
  exact (isIso_origin_eq_iff hf (valid_of_reachable hH) (valid_of_reachable hJ) hR hS
    (Classical.choose_spec hx).1 ha).mp (Classical.choose_spec hx).2

/-- The vertex map is injective on the vertices of the explored map. -/
theorem exposedOriginMap_injOn : Set.InjOn (exposedOriginMap H f) H.vertices := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
  rw [exposedOriginMap_origin hf hH hJ ha, exposedOriginMap_origin hf hH hJ hb] at he
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  obtain ⟨S, hS⟩ := reachableRegions U J hJ
  exact (isIso_origin_eq_iff hf (valid_of_reachable hH) (valid_of_reachable hJ) hR hS ha hb).mpr he

private theorem exposedOriginMap_target {a : T.Dart} (ha : a ∈ H.sides) :
    exposedOriginMap H f (T.target a) = U.target (f a) := by
  rw [← origin_face_eq_target a,
    exposedOriginMap_origin hf hH hJ (face_mem_sides.mpr ha), hf.face a ha,
    origin_face_eq_target]

/-- Every exposed path is transported with its length preserved. -/
theorem RevealedPath.transport {x y : T.Vertex} {n : ℕ} (h : RevealedPath H x n y) :
    RevealedPath J (exposedOriginMap H f x) n (exposedOriginMap H f y) := by
  induction h with
  | start => exact .start
  | @step n d _ hs ih =>
    rcases hs with hs | hs
    · rw [exposedOriginMap_target hf hH hJ hs]
      rw [exposedOriginMap_origin hf hH hJ hs] at ih
      exact .step ih (Or.inl (hf.bijOn.mapsTo hs))
    · have h₁ : T.target (T.edge d) = T.origin d := congrArg T.origin (T.edge_edge d)
      have h₂ : U.target (U.edge (f (T.edge d))) = U.origin (f (T.edge d)) :=
        congrArg U.origin (U.edge_edge _)
      rw [show T.target d = T.origin (T.edge d) by rfl, exposedOriginMap_origin hf hH hJ hs,
        ← h₂]
      rw [← h₁, exposedOriginMap_target hf hH hJ hs] at ih
      exact .step ih (Or.inr (by rw [U.edge_edge]; exact hf.bijOn.mapsTo hs))

/-- A volume certificate at a center transfers to the image of that center in
an isomorphic explored map. -/
theorem exposedBall_ncard_le [Finite U.Dart] (x : T.Vertex) (r : ℕ) :
    {v ∈ H.vertices | ∃ n ≤ r, RevealedPath H x n v}.ncard ≤
      {v ∈ J.vertices | ∃ n ≤ r, RevealedPath J (exposedOriginMap H f x) n v}.ncard := by
  let F := exposedOriginMap H f
  let E := {v ∈ H.vertices | ∃ n ≤ r, RevealedPath H x n v}
  have hi : Set.InjOn F E := (exposedOriginMap_injOn hf hH hJ).mono (fun _ h => h.1)
  change E.ncard ≤ _
  rw [← hi.ncard_image]
  let _ : Finite U.Vertex := Quotient.finite _
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨v, ⟨⟨d, hd, rfl⟩, n, hn, hpath⟩, rfl⟩
  refine ⟨?_, n, hn, hpath.transport hf hH hJ⟩
  change exposedOriginMap H f (T.origin d) ∈ J.vertices
  rw [exposedOriginMap_origin hf hH hJ hd]
  exact ⟨f d, hf.bijOn.mapsTo hd, rfl⟩

omit hJ in
/-- The isomorphism carries the rooted boundary index to the same index
in the other triangulation. -/
theorem boundary_contour_across (i : ℕ) :
    across f (contour T.toRootedMap i) = contour U.toRootedMap i := by
  induction i with
  | zero =>
    change U.edge (f (T.edge T.root)) = U.root
    rw [hf.root, U.edge_edge]
  | succ i ih =>
    have hT := face_edge_contour (T := T.toRootedMap) i
    have hU := face_edge_contour (T := U.toRootedMap) i
    have hEdge : f (T.edge (contour T.toRootedMap i)) =
        U.edge (contour U.toRootedMap i) := by
      change U.edge (f (T.edge (contour T.toRootedMap i))) = _ at ih
      rw [← ih, U.edge_edge]
    apply U.edge.injective
    change U.edge (U.edge (f (T.edge (contour T.toRootedMap (i + 1))))) = _
    rw [U.edge_edge]
    apply U.face.injective
    have hs : T.edge (contour T.toRootedMap (i + 1)) ∈ H.sides := by
      change T.leftFace (T.edge (contour T.toRootedMap (i + 1))) ∈ H.faces
      rw [(external_iff_contour T.perimeter_pos).mpr ⟨i + 1, rfl⟩]
      exact (valid_of_reachable hH).external
    rw [← hf.face _ hs, hT, hEdge, hU]

/-- At a prescribed original boundary index, path counts are preserved from below
by an isomorphism between the explored states. -/
theorem exposedBall_boundary_ncard_le [Finite U.Dart] {i r : ℕ}
    {d : T.Dart} {e : U.Dart} (hd : T.boundary[i]? = some d) (he : U.boundary[i]? = some e) :
    {v ∈ H.vertices | ∃ n ≤ r, RevealedPath H (T.origin d) n v}.ncard ≤
      {v ∈ J.vertices | ∃ n ≤ r, RevealedPath J (U.origin e) n v}.ncard := by
  have hd' : d = contour T.toRootedMap i := by
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp hd
    exact h.symm.trans (getElem_boundary hi)
  have he' : e = contour U.toRootedMap i := by
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp he
    exact h.symm.trans (getElem_boundary hi)
  have hde : across f d = e := by rw [hd', he', boundary_contour_across hf hH]
  have hs : T.edge d ∈ H.sides := by
    change T.leftFace (T.edge d) ∈ H.faces
    rw [(boundary_mem T.perimeter_pos d).mp (List.mem_iff_getElem?.mpr ⟨_, hd⟩)]
    exact (valid_of_reachable hH).external
  have hv : T.vertex d ∈ H.sides := vertex_eq_face_edge d ▸ face_mem_sides.mpr hs
  have hx : exposedOriginMap H f (T.origin d) = U.origin e := by
    rw [← origin_vertex_step d, exposedOriginMap_origin hf hH hJ hv,
      ← origin_across_eq hf hs, hde]
  simpa only [hx] using exposedBall_ncard_le hf hH hJ (T.origin d) r

end Transport

open StatefulPeeling

/-- An exposed-volume certificate encoded by an uninterrupted finite transcript.
The transcript can be used as policy memory independently of the realizing map. -/
def transcriptCertifies {σ : Type*} (P : Policy σ) (L i R s : ℕ) (word : List Event) : Prop :=
  ∃ (T : Triangulation) (d : T.Dart),
    Finite T.Dart ∧ T.perimeter = L ∧ T.boundary[i]? = some d ∧
    (∀ k < word.length, (P.selected (P.run T k).1 (P.run T k).2).isSome) ∧
    P.transcript T word.length = word ∧
    s ^ 4 < {v ∈ (P.run T word.length).1.vertices |
      ∃ n ≤ R, RevealedPath (P.run T word.length).1 (T.origin d) n v}.ncard

/-- A transcript certificate yields exposed paths in every finite realization of
the same word and initial perimeter. -/
theorem transcriptCertifies.sound {σ : Type*} {P : Policy σ} {L i R s : ℕ}
    {word : List Event} (h : transcriptCertifies P L i R s word)
    {U : Triangulation} [Finite U.Dart] {d : U.Dart} (hU : U.perimeter = L)
    (hd : U.boundary[i]? = some d) (hword : P.transcript U word.length = word) :
    s ^ 4 < {v ∈ (P.run U word.length).1.vertices |
      ∃ n ≤ R, RevealedPath (P.run U word.length).1 (U.origin d) n v}.ncard := by
  obtain ⟨T, a, hFinite, hT, ha, hsteps, hTword, hcount⟩ := h
  let := hFinite
  have hh := P.sameHistory_of_transcript (hT.trans hU.symm) hsteps (hTword.trans hword.symm)
  obtain ⟨_, hf⟩ := hh _ le_rfl
  exact hcount.trans_le (exposedBall_boundary_ncard_le hf
    (P.run_reachable T _) (P.run_reachable U _) ha hd)

end LemmaF
end PlanarMapsGrowthFragmentations
