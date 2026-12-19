/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# Certifying the vertices of a fully exposed side filling

All distances in the certificate use the edges exposed by the exploration.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open PeelingD2 WithHoles

/-- Concatenation adds the lengths of exposed paths. -/
theorem RevealedPath.trans {T : RootedMap} {H : WithHoles T}
    {x y z : T.Vertex} {m n : ℕ} (hm : RevealedPath H x m y)
    (hn : RevealedPath H y n z) : RevealedPath H x (m + n) z := by
  induction hn with
  | start => exact hm
  | step _ hs ih => exact .step ih hs

private theorem RevealedPath.of_mapped_walk {T U : RootedMap} {H : WithHoles T}
    (F : U.Vertex → T.Vertex) (G : U.Dart → T.Dart)
    (ho : ∀ d, F (U.origin d) = T.origin (G d))
    (ht : ∀ d, F (U.target d) = T.target (G d))
    (hs : ∀ d, G d ∈ H.sides ∨ T.edge (G d) ∈ H.sides)
    {x y : U.Vertex} (p : U.graph.Walk x y) :
    RevealedPath H (F x) p.length (F y) := by
  induction p with
  | nil => exact .start
  | @cons v w z ha p ih =>
    have hadj := (SimpleGraph.fromRel_adj _ _ _).mp ha
    obtain ⟨d, hv, hw⟩ : ∃ d : U.Dart, U.origin d = v ∧ U.target d = w := by
      rcases hadj.2 with ⟨d, hv, hw⟩ | ⟨d, hw, hv⟩
      · exact ⟨d, hv, hw⟩
      · exact ⟨U.edge d, hv, by simpa only [RootedMap.target, U.edge_edge] using hw⟩
    have h₁ : RevealedPath H (F v) 1 (F w) := by
      rw [← hv, ← hw, ho, ht]
      exact .step .start (hs d)
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm] using h₁.trans ih

/-- Once a side filling has been exposed, its internal vertices admit certificates from
the trial center. A common bound on the contour certificates and the filling height
adds to give the radius of every certificate. -/
theorem full_filling_certificate {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} {c : List T.Dart} {t : Triangulation} {x : T.Vertex}
    (hc : Encloses T.toRootedMap c) (hf : T.IsFilling c t)
    (hfaces : T.inside c ⊆ H.faces)
    (hsides : ∀ d ∈ c, d ∈ H.sides ∨ T.edge d ∈ H.sides)
    {r h : ℕ}
    (hboundary : ∀ d ∈ c, ∃ n ≤ r, RevealedPath H x n (T.origin d))
    (hheight : ∀ v, t.height v ≤ h) :
    t.innerVertices ≤ {v ∈ H.vertices | ∃ n ≤ r + h, RevealedPath H x n v}.ncard := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp hf
  let F : t.Vertex → T.Vertex := Quotient.lift (fun d => T.origin (G d))
    (fun _ _ h => (hG.origin_eq_iff hc).mp (Quotient.sound h))
  have ho (d : t.Dart) : F (t.origin d) = T.origin (G d) := rfl
  have ht (d : t.Dart) : F (t.target d) = T.target (G d) := by
    change T.origin (G (t.edge d)) = T.origin (T.edge (G d))
    rw [hG.edge]
  have hinj : Function.Injective F := by
    rintro ⟨d⟩ ⟨e⟩ he
    exact (hG.origin_eq_iff hc).mpr he
  have hvis (d : t.Dart) : G d ∈ H.sides ∨ T.edge (G d) ∈ H.sides := by
    by_cases hd : t.leftFace d = t.externalFace
    · obtain ⟨k, rfl⟩ := (external_iff_contour t.perimeter_pos).mp hd
      rw [hG.edge, T.edge_edge]
      exact (hsides _ (hG.contour_mem k)).symm
    · exact Or.inl (hfaces (hG.bijOn.mapsTo hd))
  have hf_inj : (F '' t.boundaryVerticesᶜ).ncard = t.innerVertices := by
    rw [Set.ncard_image_of_injective _ hinj, RootedMap.innerVertices]
  rw [← hf_inj]
  let _ : Finite T.Vertex := Quotient.finite _
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro v ⟨y, hy, rfl⟩
  have hvisible : F y ∈ H.vertices := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep y
    have hd : t.leftFace d ≠ t.externalFace := fun he => hy ⟨d, rfl, he⟩
    exact ⟨G d, hfaces (hG.bijOn.mapsTo hd), rfl⟩
  obtain ⟨b, hb, hdist⟩ := exists_height_eq y
  rw [boundaryVertices_eq t.perimeter_pos] at hb
  obtain ⟨k, hk⟩ := hb
  obtain ⟨n, hn, hpath⟩ := hboundary _ (hG.contour_mem k)
  have he : T.origin (G (contour t.toRootedMap k)) = F b :=
    (ho _).symm.trans (congrArg F hk)
  rw [he] at hpath
  obtain ⟨p, hp⟩ := (graph_reachable b y).exists_walk_length_eq_dist
  have hb' : p.length ≤ h := by rw [hp, SimpleGraph.dist_comm, ← hdist]; exact hheight y
  exact ⟨hvisible, n + p.length, Nat.add_le_add hn hb',
    hpath.trans (RevealedPath.of_mapped_walk F G ho ht hvis p)⟩

end LemmaF
end PlanarMapsGrowthFragmentations
