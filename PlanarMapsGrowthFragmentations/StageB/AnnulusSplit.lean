/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusGrowth

/-!
# Splitting the pinched inner contour

The geometric parts of the rotation-system split adapt the corresponding
PercolationLooptrees peeling-carrier proofs. The other boundary can have any
perimeter, so the split uses planarity and the pinch data independently of
the lengths of other faces.
-/

@[expose] public section

open Set Equiv Equiv.Perm BGW BGW.RandomMaps PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.AnnularSplit

variable {D : Type} [DecidableEq D] {M : AMap D} {g : D}

/-- The geometric hypotheses of a split at a pinch, allowing an additional boundary face. -/
structure SplitData (M : AMap D) (g : D) : Prop where
  valid : M.Valid
  t12 : M.t1 ≠ M.t2
  inj : ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 → M.vertex.SameCycle x y → x = y
  ext : M.IsExt g
  ne : g ≠ M.t2
  sc : M.vertex.SameCycle M.t2 g

section Fintype

variable [Fintype D]

theorem split_cover (h : SplitData M g) (d : D) :
    sP M g d ∨ Cls M.edge (splitV M g) g d := by
  have hc := h.valid.2.2.1
  rw [rc_iff] at hc
  have hcl : Closed M.edge (splitV M g) (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨Or.inl (sP_closed M g y hy).1, Or.inl (sP_closed M g y hy).2⟩
    · exact ⟨Or.inr (cls_closed _ _ _ y hy).1, Or.inr (cls_closed _ _ _ y hy).2⟩
  apply hc (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) _ M.t2 (Or.inl (cls_self _ _ _))
  intro x hx
  refine ⟨(hcl x hx).1, ?_⟩
  have hv : M.vertex x = Equiv.swap M.t2 g (splitV M g x) := by
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
  rw [hv]
  have hs := (hcl x hx).2
  by_cases h1 : splitV M g x = M.t2
  · rw [h1, Equiv.swap_apply_left]
    exact Or.inr (cls_self _ _ _)
  by_cases h2 : splitV M g x = g
  · rw [h2, Equiv.swap_apply_right]
    exact Or.inl (cls_self _ _ _)
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem split_card_vertex (h : SplitData M g) :
    Nat.card (OrbitClass (splitV M g)) = Nat.card (OrbitClass M.vertex) + 1 :=
  card_split h.ne.symm h.sc

theorem split_card_face (h : SplitData M g) :
    Nat.card (OrbitClass (splitM M g).face) = Nat.card (OrbitClass M.face) + 1 := by
  rw [splitM_face]
  exact card_split h.ne.symm h.ext

theorem split_not_g (h : SplitData M g) : ¬ sP M g g := by
  intro hg
  have hall : ∀ d, sP M g d := by
    intro d
    rcases split_cover h d with hd | hd
    · exact hd
    · exact cls_sub (sP_closed M g) hg hd
  have hc : RotationConnected M.edge (splitV M g) := by
    rw [rc_iff]
    intro C hC c₀ hc₀ y
    exact cls_sub hC (cls_sub hC hc₀ (cls_symm (hall c₀))) (hall y)
  have he := card_orbitClass_add_card_orbitClass_le M.edge (splitV M g) h.valid.1
    h.valid.2.1 hc
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  change 2 * (Nat.card (OrbitClass (splitV M g)) +
    Nat.card (OrbitClass (splitM M g).face)) ≤ _ at he
  omega

theorem split_compl_iff (h : SplitData M g) (d : D) :
    ¬ sP M g d ↔ Cls M.edge (splitV M g) g d := by
  constructor
  · intro hd
    exact (split_cover h d).resolve_left hd
  · intro hd hP
    exact split_not_g h (cls_sub (sP_closed M g) hP (cls_symm hd))

theorem split_not_t1 (h : SplitData M g) : ¬ sP M g M.t1 := by
  intro ht
  apply split_not_g h
  have := (sP_face M g M.t1).mpr ht
  rwa [split_face_t1] at this

theorem split_isExt (h : SplitData M g) (d : D) : M.IsExt d ↔
    (splitM M g).face.SameCycle M.t2 d ∨ (splitM M g).face.SameCycle M.t1 d := by
  have hab : M.face.SameCycle M.t2 g := h.ext
  have hgt1 : (splitM M g).face.SameCycle M.t1 g := by
    have := Perm.sameCycle_apply_right.mpr (SameCycle.refl (splitM M g).face M.t1)
    rwa [split_face_t1] at this
  constructor
  · intro hd
    have hd' : M.face.SameCycle M.t2 d := hd
    rcases split_endpoints (b := g) hd' with h' | h'
    · left
      rw [splitM_face]
      exact h'
    · right
      exact hgt1.trans (by rw [splitM_face]; exact h')
  · rintro (h' | h')
    · rw [splitM_face] at h'
      exact split_imp hab h'
    · rw [splitM_face] at h'
      exact (M.isExt_iff_t1 _).mp (split_imp hab h')

/-- The part containing `t1`. -/
def component₂ (h : SplitData M g) : AMap {d // ¬ sP M g d} where
  edge := M.edge.subtypePerm (fun d => (sP_edge M g d).not)
  vertex := (splitV M g).subtypePerm (fun d => (sP_vertex M g d).not)
  root := ⟨M.edge M.t1, (sP_edge M g _).not.mpr (split_not_t1 h)⟩

theorem component₂_face (h : SplitData M g) :
    (component₂ h).face = (splitM M g).face.subtypePerm (fun d => (sP_face M g d).not) :=
  Equiv.ext fun _ => Subtype.ext rfl

theorem component₁_isExt (h : SplitData M g) (d : {d // sP M g d}) :
    (sT₁ M g).IsExt d ↔ (splitM M g).face.SameCycle M.t2 d.1 := by
  unfold AMap.IsExt
  rw [sT₁_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t2)) d.1 ↔ _
  rw [h.valid.1]

theorem component₂_isExt (h : SplitData M g) (d : {d // ¬ sP M g d}) :
    (component₂ h).IsExt d ↔ (splitM M g).face.SameCycle M.t1 d.1 := by
  unfold AMap.IsExt
  rw [component₂_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t1)) d.1 ↔ _
  rw [h.valid.1]

theorem component₁_valid (h : SplitData M g) : (sT₁ M g).Valid ∧ (component₂ h).Valid := by
  classical
  have hc₁ : RotationConnected (sT₁ M g).edge (sT₁ M g).vertex :=
    rc_subtype_cls (fun _ => Iff.rfl) (sP_edge M g) (sP_vertex M g)
  have hc₂ : RotationConnected (component₂ h).edge (component₂ h).vertex :=
    rc_subtype_cls (split_compl_iff h) (fun d => (sP_edge M g d).not)
      (fun d => (sP_vertex M g d).not)
  have hi₁ : ∀ d, (sT₁ M g).edge ((sT₁ M g).edge d) = d :=
    fun d => Subtype.ext (h.valid.1 d.1)
  have hi₂ : ∀ d, (component₂ h).edge ((component₂ h).edge d) = d :=
    fun d => Subtype.ext (h.valid.1 d.1)
  have hf₁ : ∀ d, (sT₁ M g).edge d ≠ d :=
    fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have hf₂ : ∀ d, (component₂ h).edge d ≠ d := fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have e₁ := card_orbitClass_add_card_orbitClass_le _ _ hi₁ hf₁ hc₁
  have e₂ := card_orbitClass_add_card_orbitClass_le _ _ hi₂ hf₂ hc₂
  change 2 * (Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (sT₁ M g).face)) ≤ _ at e₁
  change 2 * (Nat.card (OrbitClass (component₂ h).vertex) +
    Nat.card (OrbitClass (component₂ h).face)) ≤ _ at e₂
  have hv := card_orbit_split (splitV M g) (sP M g) (sP_vertex M g)
  have hf := card_orbit_split (splitM M g).face (sP M g) (sP_face M g)
  rw [← sT₁_face, ← component₂_face h] at hf
  change _ = Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (component₂ h).vertex) at hv
  have hcard : Nat.card D = Nat.card {d // sP M g d} + Nat.card {d // ¬ sP M g d} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (sP M g))).symm
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  exact ⟨⟨hi₁, hf₁, hc₁, by omega⟩, ⟨hi₂, hf₂, hc₂, by omega⟩⟩

theorem split_perim (h : SplitData M g) :
    (sT₁ M g).perim + (component₂ h).perim = M.perim := by
  classical
  unfold AMap.perim
  rw [card_split_pred (fun d => M.IsExt d) (sP M g)]
  congr 1
  · rw [← card_subtype_sub (sP M g) (fun d => M.IsExt d ∧ sP M g d) (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [component₁_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inl hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact hd'
      · exact absurd (sP_sameCycle M g d.2 hd'.symm) (split_not_t1 h)
  · rw [← card_subtype_sub (fun d => ¬ sP M g d) (fun d => M.IsExt d ∧ ¬ sP M g d)
      (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [component₂_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inr hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact absurd (sP_sameCycle M g (cls_self _ _ _) hd') d.2
      · exact hd'

end Fintype


section Pieces

variable [Fintype D]

theorem split_vertex_imp (h : SplitData M g) {x y : D}
    (hxy : (splitV M g).SameCycle x y) : M.vertex.SameCycle x y :=
  split_imp h.sc hxy

theorem split_face_outside (h : SplitData M g) {x : D} (hx : ¬ M.IsExt x) (z : D) :
    (splitM M g).face.SameCycle x z ↔ M.face.SameCycle x z := by
  rw [splitM_face]
  apply split_outside
  rintro (h' | h')
  · exact hx h'
  · exact hx ((h.ext : M.face.SameCycle M.t2 g).trans h')

theorem component₁_simple (h : SplitData M g) : (sT₁ M g).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [component₁_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inl hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inl hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h ((Perm.sameCycle_subtypePerm (h := sP_vertex M g)).mp hdd)
  have key : ∀ x : D, sP M g x → M.IsExt x → x ≠ M.t2 → ¬ M.vertex.SameCycle M.t2 x := by
    intro x hx hxe' hx2 hs'
    have := h.inj g x h.ext hxe' h.ne hx2 (h.sc.symm.trans hs')
    exact split_not_g h (this ▸ hx)
  by_cases h1 : d.1 = M.t2
  · by_cases h2 : d'.1 = M.t2
    · rw [h1, h2]
    · rw [h1] at hs
      exact absurd hs (key d'.1 d'.2 hye h2)
  · by_cases h2 : d'.1 = M.t2
    · rw [h2] at hs
      exact absurd hs.symm (key d.1 d.2 hxe h1)
    · exact h.inj _ _ hxe hye h1 h2 hs

theorem component₂_simple (h : SplitData M g) : (component₂ h).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [component₂_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inr hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inr hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h
      ((Perm.sameCycle_subtypePerm (h := fun x => (sP_vertex M g x).not)).mp hdd)
  have ht2 : ∀ x : {d // ¬ sP M g d}, x.1 ≠ M.t2 := fun x hx => x.2 (hx ▸ cls_self _ _ _)
  exact h.inj _ _ hxe hye (ht2 d) (ht2 d') hs

open scoped Classical in
/-- Reassembly commutes with the explicit inclusion of both components. -/
theorem split_glue_commutes (h : SplitData M g) :
    let E := Equiv.sumCompl (sP M g)
    let N := glue (sT₁ M g) (component₂ h)
    (∀ x, E (N.edge x) = M.edge (E x)) ∧ (∀ x, E (N.vertex x) = M.vertex (E x)) ∧
      E N.root = M.root := by
  classical
  let E := Equiv.sumCompl (sP M g)
  have hG1 : E (Sum.inl (sT₁ M g).t2) = M.t2 := h.valid.1 M.t2
  have hG2 : E (glueG2 (D₁ := {d // sP M g d}) (component₂ h)) = g := by
    rw [glueG2_def]
    change (splitM M g).face (M.edge (M.edge M.t1)) = g
    rw [h.valid.1, split_face_t1]
  have hσ : ∀ y, E (Perm.sumCongr (sT₁ M g).vertex (component₂ h).vertex y) = splitV M g (E y) := by
    rintro (x | x) <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · intro y
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2, hσ]
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
    rfl
  · exact h.valid.1 M.root

theorem split_glue_aiso (h : SplitData M g) : AIso (glue (sT₁ M g) (component₂ h)) M := by
  classical
  exact ⟨Equiv.sumCompl (sP M g), split_glue_commutes h⟩

end Pieces

end StageB.Corollary26.AnnularSplit
namespace StageB.Corollary26.Annulus

open scoped Classical
open AnnularSplit

variable (A : Annulus)

/-- A split at the inner boundary is witnessed by its old contour corner that shares
the third vertex of the peeled triangle. -/
theorem split_exists (h : A.origin A.deleted.t2.val ∈ A.innerBoundaryVertices) :
    ∃ g : A.Remaining, Nonempty (AnnularSplit.SplitData A.deleted g) := by
  let : Fintype A.Dart := Fintype.ofFinite _
  obtain ⟨d, hd, he⟩ := h
  have hn : ¬ A.innerCarrier.VInner := by
    intro hV
    rw [A.deleted_t2_val] at he
    exact hV d (Quotient.exact hd).symm (Quotient.exact he).symm
  have hg := (del_vInner_iff A.innerDeleteHyp).not.mp hn
  push Not at hg
  obtain ⟨g, hg, hneq, hcycle⟩ := hg
  exact ⟨g, ⟨⟨A.deleted_valid, del_t12 A.innerDeleteHyp,
    del_inj A.innerDeleteHyp A.innerCarrier_simple, hg, hneq, hcycle⟩⟩⟩

/-- All outer face darts lie in the same split component as the opposite of the
outer root dart. -/
theorem split_outer_component {g : A.Remaining} (h : AnnularSplit.SplitData A.deleted g)
    {x : A.Remaining} (hx : A.leftFace x.val = A.externalFace) :
    sP A.deleted g x ↔ sP A.deleted g A.remainingOuterRoot := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let y := A.deleted.edge A.remainingOuterRoot
  have hy : A.leftFace y.val = A.externalFace := rfl
  have hs : A.deleted.face.SameCycle y x := (A.deletedOuter_ext x).mpr hx
  have hxy := (AnnularSplit.split_face_outside h (A.outer_not_deleted_ext _ hy) x).mpr hs
  rw [← sP_edge A.deleted g A.remainingOuterRoot]
  exact ⟨fun hp => sP_sameCycle A.deleted g hp hxy.symm,
    fun hp => sP_sameCycle A.deleted g hp hxy⟩

end StageB.Corollary26.Annulus

end PlanarMapsGrowthFragmentations
