/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeGeometry
public import PlanarMapsGrowthFragmentations.StageB.AnnulusCounting

/-!
# Recovering an annulus from a marked coned disk

The apex mark singles out all added spokes and recovers the old outer root.
Among the old darts the vertex rotation skips the inserted spokes.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone
open PercolationLooptrees.Proofs.Cap (sumCongr_sameCycle_inr)

variable (A : Annulus)

/-- All darts pointing from the apex have the origin of the mark. -/
theorem cone_centre_origin (d : Rim A.coneBase) :
    A.coneDisk.origin (centre A.coneBase d) = A.coneDisk.origin A.coneMark := by
  apply Quotient.sound
  change (Perm.sumCongr (coneVertexLeft A.coneBase) (rimFace A.coneBase).symm).SameCycle
    (.inr d) (.inr ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩)
  apply (sumCongr_sameCycle_inr _ _ _ _).mpr
  refine ⟨_, rfl, sameCycle_inv.mpr ?_⟩
  apply sameCycle_subtypePerm.mpr
  exact d.property.symm

private theorem cone_old_iff (d : A.coneDisk.Dart) :
    d ∈ Set.range (old A.coneBase) ↔
      A.coneDisk.origin d ≠ A.coneDisk.origin A.coneMark ∧
        A.coneDisk.target d ≠ A.coneDisk.origin A.coneMark := by
  rcases (show A.ConeDart from d) with (x | x) | x
  · have h (e : A.Dart) :
        A.coneDisk.origin (old A.coneBase e) ≠ A.coneDisk.origin A.coneMark := by
      rw [← A.coneVertex_origin]
      exact fun he => A.cone_centre_not_mem_range _ ⟨A.origin e, he⟩
    exact ⟨fun _ => ⟨h x, h (A.edge x)⟩, fun _ => ⟨x, rfl⟩⟩
  · have h : A.coneDisk.target (spoke A.coneBase x) = A.coneDisk.origin A.coneMark :=
      A.cone_centre_origin x
    exact ⟨fun ⟨y, hy⟩ => False.elim (Sum.inl_ne_inr (Sum.inl_injective hy)),
      fun hn => False.elim (hn.2 h)⟩
  · exact ⟨fun ⟨y, hy⟩ => False.elim (Sum.inl_ne_inr hy),
      fun hn => False.elim (hn.1 (A.cone_centre_origin x))⟩

private theorem cone_vertex_skip (d : A.Dart) :
    (if A.coneDisk.vertex (old A.coneBase d) ∈ Set.range (old A.coneBase) then
      A.coneDisk.vertex (old A.coneBase d) else
      A.coneDisk.vertex (A.coneDisk.vertex (old A.coneBase d))) =
      old A.coneBase (A.vertex d) := by
  change (if (cone A.coneBase).vertex (old A.coneBase d) ∈ Set.range (old A.coneBase)
    then (cone A.coneBase).vertex (old A.coneBase d)
    else (cone A.coneBase).vertex ((cone A.coneBase).vertex (old A.coneBase d))) = _
  by_cases h : Hole A.coneBase (A.coneBase.vertex d)
  · have hn : spoke A.coneBase ⟨A.coneBase.vertex d, h⟩ ∉ Set.range (old A.coneBase) := by
      rintro ⟨x, hx⟩
      exact Sum.inl_ne_inr (Sum.inl_injective hx)
    rw [cone_vertex_old, dite_eq_left h, ite_eq_right hn, cone_vertex_spoke]
    rfl
  · rw [cone_vertex_old, dite_eq_right h, ite_eq_left ⟨_, rfl⟩]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of cone disks carrying the marked dart preserves both
roots and both dart permutations of the original annuli. -/
theorem iso_of_coneMark_iso {B : Annulus}
    (e : Counting.MapIso A.coneDisk.toRootedMap B.coneDisk.toRootedMap)
    (he : e.darts A.coneMark = B.coneMark) :
    A.Iso B := by
  have hold (d : A.coneDisk.Dart) :
      e.darts d ∈ Set.range (old B.coneBase) ↔ d ∈ Set.range (old A.coneBase) := by
    rw [B.cone_old_iff, A.cone_old_iff, ← he, ← e.vertices_origin, ← e.vertices_origin]
    unfold RootedMap.target
    simp only [← e.edge, ← e.vertices_origin]
    exact and_congr (not_congr e.vertices.apply_eq_iff_eq)
      (not_congr e.vertices.apply_eq_iff_eq)
  let f (d : A.Dart) : B.Dart :=
    ((hold (old A.coneBase d)).mpr ⟨d, rfl⟩).choose
  have hf (d : A.Dart) : old B.coneBase (f d) = e.darts (old A.coneBase d) :=
    ((hold (old A.coneBase d)).mpr ⟨d, rfl⟩).choose_spec
  have hA : Function.Injective (old A.coneBase) :=
    fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
  have hB : Function.Injective (old B.coneBase) :=
    fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
  have hvertex (d : A.coneDisk.Dart) :
      e.darts (A.coneDisk.vertex d) = B.coneDisk.vertex (e.darts d) := e.vertex d
  let F := Equiv.ofBijective f ⟨fun x y hh =>
    hA (e.darts.injective (by rw [← hf x, ← hf y, hh])), ?_⟩
  · change ∃ j : Counting.MapIso A.toRootedMap B.toRootedMap, j.darts A.innerRoot = B.innerRoot
    refine ⟨⟨F, ?_, ?_, ?_⟩, ?_⟩
    · have h := e.face A.coneMark
      rw [he] at h
      change e.darts (old A.coneBase (A.edge A.root)) =
        old B.coneBase (B.edge B.root) at h
      have hh := e.edge (old A.coneBase (A.edge A.root))
      rw [h] at hh
      change e.darts (old A.coneBase (A.edge (A.edge A.root))) =
        old B.coneBase (B.edge (B.edge B.root)) at hh
      rw [A.edge_edge, B.edge_edge, ← hf] at hh
      exact hB hh
    · intro d
      apply hB
      exact (hf (A.edge d)).trans ((e.edge (old A.coneBase d)).trans
        (congrArg B.coneDisk.edge (hf d).symm))
    · intro d
      apply hB
      change old B.coneBase (f (A.vertex d)) = old B.coneBase (B.vertex (f d))
      rw [hf, ← A.cone_vertex_skip, ← B.cone_vertex_skip]
      have h := hold (A.coneDisk.vertex (old A.coneBase d))
      rw [hvertex (old A.coneBase d), ← hf] at h
      by_cases ha : A.coneDisk.vertex (old A.coneBase d) ∈ Set.range (old A.coneBase)
      · rw [ite_eq_left ha, ite_eq_left (h.mpr ha), hvertex (old A.coneBase d), ← hf]
      · rw [ite_eq_right ha, ite_eq_right (fun h' => ha (h.mp h')),
          hvertex (A.coneDisk.vertex (old A.coneBase d)), hvertex (old A.coneBase d), ← hf]
    · apply hB
      exact (hf A.innerRoot).trans e.root
  · intro y
    obtain ⟨x, hx⟩ := e.darts.surjective (old B.coneBase y)
    obtain ⟨d, hd⟩ := (hold x).mp ⟨y, hx.symm⟩
    exact ⟨d, hB ((hf d).trans ((congrArg e.darts hd).trans hx))⟩

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
