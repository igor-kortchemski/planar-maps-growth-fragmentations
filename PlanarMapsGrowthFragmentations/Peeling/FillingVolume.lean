/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel
public import PlanarMapsGrowthFragmentations.Peeling.Vertices

/-!
# The number of inner vertices of the fillings

The volume inside a hole is the number of inner vertices of its filling (`volumeInside_eq`), and
the inner vertices of a finite triangulation are those of a state and those of the fillings
(`innerVertices_eq_add_sum`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T : RootedMap} {c : List T.Dart}

/-- The external vertices are the origins of the darts of the contour. -/
theorem boundaryVertices_eq (hp : 0 < T.perimeter) :
    T.boundaryVertices = {x | ∃ k, T.origin (contour T k) = x} := by
  have ho (k : ℕ) : T.origin (T.edge (contour T k)) = T.origin (contour T (k + 1)) := by
    rw [← face_edge_contour k, ← vertex_eq_face_edge, origin_vertex_step]
  ext x
  constructor
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨k, rfl⟩ := (external_iff_contour hp).mp hd
    exact ⟨k + 1, (ho k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨T.edge (contour T (k + T.perimeter - 1)), ?_, external_edge_contour hp _⟩
    rw [ho, Nat.sub_add_cancel (by omega), contour_add_perimeter hp]

/-- The volume inside a hole is the number of inner vertices of the triangulation which fills
it. -/
theorem FillingMap.volumeInside_eq {t : Triangulation} {G : t.Dart → T.Dart}
    (hG : FillingMap c t G) (hc : Encloses T c) : T.volumeInside c = t.innerVertices := by
  let Φ : t.Vertex → T.Vertex := Quotient.lift (fun x => T.origin (G x))
    (fun x y h => (hG.origin_eq_iff hc).mp (Quotient.sound h))
  have hΦ (x : t.Dart) : Φ (t.origin x) = T.origin (G x) := rfl
  have hinj : Function.Injective Φ := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact (hG.origin_eq_iff hc).mpr h
  have hbd (x : t.Dart) :
      t.origin x ∈ t.boundaryVertices ↔ ∃ d ∈ c, T.origin d = T.origin (G x) := by
    rw [boundaryVertices_eq t.perimeter_pos]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨_, hG.contour_mem k, (hG.origin_eq_iff hc).mp hk⟩
    · rintro ⟨d, hd, he⟩
      obtain ⟨k, rfl⟩ := hG.mem_iff.mp hd
      exact ⟨k, (hG.origin_eq_iff hc).mpr he⟩
  rw [RootedMap.innerVertices, ← Set.ncard_image_of_injective _ hinj, RootedMap.volumeInside]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hy⟩
    obtain ⟨x, -, rfl⟩ := hG.bijOn.surjOn hd
    exact ⟨t.origin x, fun hx => hy ((hbd x).mp hx), rfl⟩
  · rintro ⟨⟨x⟩, hx, rfl⟩
    refine ⟨⟨G x, hG.bijOn.mapsTo fun he => hx ⟨x, rfl, he⟩, rfl⟩, fun hy => hx ((hbd x).mpr hy)⟩

theorem volumeInside_eq (hc : Encloses T c) {t : Triangulation} (ht : T.IsFilling c t) :
    T.volumeInside c = t.innerVertices := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp ht
  exact hG.volumeInside_eq hc

/-- The vertices of the faces inside the cycle `c` which are not on `c`. -/
def insideVertices (T : RootedMap) (c : List T.Dart) : Set T.Vertex :=
  {x | ∃ d, T.leftFace d ∈ T.inside c ∧ T.origin d = x} \ {x | ∃ d ∈ c, T.origin d = x}

/-- All the faces around a vertex strictly inside a cycle are inside. -/
theorem Encloses.leftFace_mem_of_insideVertices (hc : Encloses T c) {e : T.Dart}
    (he : T.origin e ∈ insideVertices T c) : T.leftFace e ∈ T.inside c := by
  obtain ⟨⟨d, hd, hde⟩, hn⟩ := he
  refine (sameCycle_induction (f := T.vertex)
    (P := fun z => T.origin z = T.origin e ∧ T.leftFace z ∈ T.inside c) ?_ ?_
    (Quotient.exact hde) ⟨hde, hd⟩).2
  · rintro z ⟨hz, hi⟩
    refine ⟨(origin_vertex_step z).trans hz, ?_⟩
    rw [vertex_eq_face_edge, leftFace_face]
    exact (hc.edge_inside_or_mem hi).resolve_right fun hm => hn ⟨z, hm, hz⟩
  · intro z ⟨hz, hi⟩
    obtain ⟨y, rfl⟩ := T.vertex.surjective z
    rw [Equiv.symm_apply_apply]
    rw [origin_vertex_step] at hz
    rw [vertex_eq_face_edge, leftFace_face] at hi
    refine ⟨hz, ?_⟩
    have h := hc.edge_inside_or_mem hi
    rw [T.edge_edge] at h
    refine h.resolve_right fun hm => hn ⟨c.formPerm (T.edge y), ?_, ?_⟩
    · exact List.formPerm_apply_mem_of_mem hm
    · rw [hc.simple.origin_formPerm hm, ← hz]
      exact congrArg T.origin (T.edge_edge y)

private theorem ncard_biUnion_list {α β : Type*} [Finite β] (W : α → Set β) (l : List α)
    (hl : l.Pairwise fun a b => Disjoint (W a) (W b)) :
    {x | ∃ a ∈ l, x ∈ W a}.ncard = (l.map fun a => (W a).ncard).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hl
    have hs : {x | ∃ b ∈ a :: l, x ∈ W b} = W a ∪ {x | ∃ b ∈ l, x ∈ W b} := by
      ext x
      simp
    rw [hs, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), ih h₂, List.map_cons,
      List.sum_cons]
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, hxb⟩
    exact Set.disjoint_left.mp (h₁ b hb) hx hxb

/-- **The inner vertices of a finite triangulation** are those of a state and those inside its
holes. -/
theorem innerVertices_eq_add_sum {T : Triangulation} [Finite T.Dart] {h : WithHoles T.toRootedMap}
    {R : List T.Dart → Set T.Face} (hr : IsRegions h R) (hv : Valid h) :
    T.innerVertices = h.innerVertices + (h.holes.map fun c => T.volumeInside c).sum := by
  have : Finite T.Vertex := Finite.of_surjective T.origin (by
    rintro ⟨d⟩
    exact ⟨d, rfl⟩)
  let W := insideVertices T.toRootedMap
  have hE {c : List T.Dart} (hc : c ∈ h.holes) := hr.encloses hv.external hc
  have hin {c : List T.Dart} (hc : c ∈ h.holes) := hr.inside_eq hv.external hc
  have hdis : h.holes.Pairwise fun a b => Disjoint (W a) (W b) := by
    refine hr.darts_disjoint.imp_of_mem fun {a b} ha hb hab => Set.disjoint_left.mpr ?_
    rintro ⟨d⟩ hda hdb
    have hne : a ≠ b := by
      rintro rfl
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (hv.nonempty a ha)
      exact hab hx hx
    have h₁ := (hE ha).leftFace_mem_of_insideVertices (e := d) hda
    have h₂ := (hE hb).leftFace_mem_of_insideVertices (e := d) hdb
    rw [hin ha] at h₁
    rw [hin hb] at h₂
    exact Set.disjoint_left.mp (hr.disjoint a ha b hb hne) h₁ h₂
  have hout {d : T.Dart} (hd : ∃ c ∈ h.holes, T.origin d ∈ W c) : T.origin d ∉ h.vertices := by
    obtain ⟨c, hc, hd⟩ := hd
    rintro ⟨e, he, hed⟩
    have h₁ := (hE hc).leftFace_mem_of_insideVertices (e := e) (by rw [hed]; exact hd)
    rw [hin hc] at h₁
    exact (hr.cover _).mpr ⟨c, hc, h₁⟩ he
  have hcov : T.boundaryVerticesᶜ =
      (h.vertices \ T.boundaryVertices) ∪ {x | ∃ c ∈ h.holes, x ∈ W c} := by
    ext x
    obtain ⟨d⟩ := x
    change T.origin d ∈ _ ↔ T.origin d ∈ _
    constructor
    · intro hd
      by_cases hx : T.origin d ∈ h.vertices
      · exact Or.inl ⟨hx, hd⟩
      · right
        obtain ⟨c, hc, hm⟩ := (hr.cover (T.leftFace d)).mp fun hm => hx ⟨d, hm, rfl⟩
        refine ⟨c, hc, ⟨d, by rwa [hin hc], rfl⟩, ?_⟩
        rintro ⟨e, he, hed⟩
        exact hx (hed ▸ hv.origin_mem_vertices hc he)
    · rintro (hd | hd)
      · exact hd.2
      · exact fun hb => hout hd (hv.boundaryVertices_subset hb)
  rw [RootedMap.innerVertices, hcov, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    ncard_biUnion_list W _ hdis]
  · rfl
  · rw [Set.disjoint_left]
    rintro ⟨d⟩ hd hd'
    exact hout (d := d) hd' hd.1

/-- The inner vertices of a finite triangulation, in terms of the list of the fillings. -/
theorem innerVertices_eq_add_sum_fillings {T : Triangulation} [Finite T.Dart]
    {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face} (hr : IsRegions h R)
    (hv : Valid h) {ts : List Triangulation} (hts : List.Forall₂ T.IsFilling h.holes ts) :
    T.innerVertices = h.innerVertices + (ts.map fun t => t.innerVertices).sum := by
  rw [innerVertices_eq_add_sum hr hv]
  congr 2
  have hE : ∀ c ∈ h.holes, Encloses T.toRootedMap c := fun c hc => hr.encloses hv.external hc
  generalize h.holes = l at hts hE ⊢
  induction hts with
  | nil => rfl
  | cons hct _ ih =>
    rw [List.map_cons, List.map_cons, volumeInside_eq (hE _ List.mem_cons_self) hct,
      ih fun c hc => hE c (List.mem_cons_of_mem _ hc)]

end PeelingD2
end PlanarMapsGrowthFragmentations
