/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusSplitChildren

/-!
# Recovering an annulus from its two ordered children

The split fixes the root of each child. Reassembly transports the old
outer root from the child that carries it.
-/

@[expose] public section

open Set Equiv Equiv.Perm PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus
namespace SplitPiece

variable {A B : Annulus} {g : A.Remaining} {g' : B.Remaining}

/-- The carrier rooted on the new contour, as a rooted map. -/
def rootedMap (P : SplitPiece A g) : RootedMap :=
  RootStep.realizeMap P.carrier P.valid

private theorem glue_commutes {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] {T₁ : AMap D₁} {T₂ : AMap D₂}
    {U₁ : AMap E₁} {U₂ : AMap E₂} (e₁ : D₁ ≃ E₁) (e₂ : D₂ ≃ E₂)
    (he₁ : ∀ d, e₁ (T₁.edge d) = U₁.edge (e₁ d))
    (he₂ : ∀ d, e₂ (T₂.edge d) = U₂.edge (e₂ d))
    (hv₁ : ∀ d, e₁ (T₁.vertex d) = U₁.vertex (e₁ d))
    (hv₂ : ∀ d, e₂ (T₂.vertex d) = U₂.vertex (e₂ d))
    (hr₁ : e₁ T₁.root = U₁.root) (hr₂ : e₂ T₂.root = U₂.root) :
    let E := Equiv.sumCongr e₁ e₂
    (∀ d, E ((glue T₁ T₂).edge d) = (glue U₁ U₂).edge (E d)) ∧
      (∀ d, E ((glue T₁ T₂).vertex d) = (glue U₁ U₂).vertex (E d)) ∧
      E (glue T₁ T₂).root = (glue U₁ U₂).root := by
  let e' : D₁ ⊕ D₂ ≃ E₁ ⊕ E₂ := Equiv.sumCongr e₁ e₂
  have hG1 : e' (Sum.inl T₁.t2) = Sum.inl U₁.t2 := congrArg Sum.inl (iso_t2 he₁ hr₁)
  have hG2 : e' (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    rw [glueG2_def, glueG2_def]
    change Sum.inr (e₂ (T₂.face T₂.t2)) = _
    rw [iso_face he₂ hv₂, iso_t2 he₂ hr₂]
  refine ⟨?_, ?_, congrArg Sum.inl hr₁⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (he₁ x)
    · exact congrArg Sum.inr (he₂ x)
  · intro y
    change e' ((glue T₁ T₂).vertex y) = (glue U₁ U₂).vertex (e' y)
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2]
    congr 1
    rcases y with x | x
    · exact congrArg Sum.inl (hv₁ x)
    · exact congrArg Sum.inr (hv₂ x)

variable {h : AnnularSplit.SplitData A.deleted g} {h' : AnnularSplit.SplitData B.deleted g'}
variable (e₁ : Counting.MapIso (first h).rootedMap (first h').rootedMap)
  (e₂ : Counting.MapIso (second h).rootedMap (second h').rootedMap)

/-- Combine the equivalences on the disjoint child dart sets. -/
noncomputable def gluedEquiv : A.Remaining ≃ B.Remaining :=
  (Equiv.sumCompl (sP A.deleted g)).symm.trans
    ((Equiv.sumCongr e₁.darts e₂.darts).trans (Equiv.sumCompl (sP B.deleted g')))

theorem gluedEquiv_first (x : {x // (first h).support x}) :
    gluedEquiv e₁ e₂ x.val = (e₁.darts x).val := by
  change gluedEquiv e₁ e₂ ((Equiv.sumCompl (sP A.deleted g)) (Sum.inl x)) = _
  change (Equiv.sumCompl (sP B.deleted g'))
    ((Equiv.sumCongr e₁.darts e₂.darts)
      ((Equiv.sumCompl (sP A.deleted g)).symm ((Equiv.sumCompl (sP A.deleted g)) (Sum.inl x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem gluedEquiv_second (x : {x // (second h).support x}) :
    gluedEquiv e₁ e₂ x.val = (e₂.darts x).val := by
  change gluedEquiv e₁ e₂ ((Equiv.sumCompl (sP A.deleted g)) (Sum.inr x)) = _
  change (Equiv.sumCompl (sP B.deleted g'))
    ((Equiv.sumCongr e₁.darts e₂.darts)
      ((Equiv.sumCompl (sP A.deleted g)).symm ((Equiv.sumCompl (sP A.deleted g)) (Sum.inr x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Two ordered children, with the old outer root preserved in its component,
determine their parent up to two-rooted isomorphism. -/
theorem split_recover (ho : gluedEquiv e₁ e₂ A.remainingOuterRoot = B.remainingOuterRoot) :
    A.Iso B := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let : Fintype B.Dart := Fintype.ofFinite _
  let E := Equiv.sumCompl (sP A.deleted g)
  let F := Equiv.sumCompl (sP B.deleted g')
  let G : ({x // sP A.deleted g x} ⊕ {x // ¬ sP A.deleted g x}) ≃
      ({x // sP B.deleted g' x} ⊕ {x // ¬ sP B.deleted g' x}) :=
    Equiv.sumCongr e₁.darts e₂.darts
  let f := gluedEquiv e₁ e₂
  have hf (x : _) : f (E x) = F (G x) := by
    change F (G (E.symm (E x))) = _
    rw [Equiv.symm_apply_apply]
  have hA := AnnularSplit.split_glue_commutes h
  have hB := AnnularSplit.split_glue_commutes h'
  have hG := glue_commutes (T₁ := sT₁ A.deleted g) (T₂ := AnnularSplit.component₂ h)
    (U₁ := sT₁ B.deleted g') (U₂ := AnnularSplit.component₂ h')
    e₁.darts e₂.darts e₁.edge e₂.edge e₁.vertex e₂.vertex e₁.root e₂.root
  let T := glue (sT₁ A.deleted g) (AnnularSplit.component₂ h)
  let U := glue (sT₁ B.deleted g') (AnnularSplit.component₂ h')
  change (∀ x, E (T.edge x) = A.deleted.edge (E x)) ∧
    (∀ x, E (T.vertex x) = A.deleted.vertex (E x)) ∧ E T.root = A.deleted.root at hA
  change (∀ x, F (U.edge x) = B.deleted.edge (F x)) ∧
    (∀ x, F (U.vertex x) = B.deleted.vertex (F x)) ∧ F U.root = B.deleted.root at hB
  change (∀ x, G (T.edge x) = U.edge (G x)) ∧
    (∀ x, G (T.vertex x) = U.vertex (G x)) ∧ G T.root = U.root at hG
  refine reinsert_iso f ?_ ?_ ?_ ho
  · intro x
    obtain ⟨x, rfl⟩ := E.surjective x
    rw [← hA.1, hf, hG.1, hB.1, hf]
  · intro x
    obtain ⟨x, rfl⟩ := E.surjective x
    rw [← hA.2.1, hf, hG.2.1, hB.2.1, hf]
  · rw [← hA.2.2, hf, hG.2.2, hB.2.2]

/-- View an isomorphism of surviving annuli as an isomorphism of their carriers
rooted on the new contour, while retaining the outer root equality. -/
theorem annulus_iso {P : SplitPiece A g} {Q : SplitPiece B g'}
    {hp : P.support A.remainingOuterRoot} {hq : Q.support B.remainingOuterRoot}
    (hi : (P.annulus h hp).Iso (Q.annulus h' hq)) :
    ∃ e : Counting.MapIso P.rootedMap Q.rootedMap,
      e.darts ⟨A.remainingOuterRoot, hp⟩ = ⟨B.remainingOuterRoot, hq⟩ := by
  obtain ⟨e, he⟩ := hi
  exact ⟨⟨e.darts, he, e.edge, e.vertex⟩, e.root⟩

end SplitPiece
end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
