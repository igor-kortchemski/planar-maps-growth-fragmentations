/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUnconeDarts
public import PlanarMapsGrowthFragmentations.Peeling.FillingPlanar

/-!
# Uncapping the rotations of the distinguished filling

Keep the filling rotation off the rim. Replace the apex triangles by the
original outer face along the rim.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus.ConeRegion

open AnnulusCone PeelingD2
open PercolationLooptrees.Proofs
open PercolationLooptrees.Proofs.Cap (AMap iso_valid conj_sameCycle)
open PercolationLooptrees.Peeling

noncomputable section

variable {A : Annulus} {c : List A.ConeDart} (h : ConeRegion A c)

abbrev Ordinary (A : Annulus) (c : List A.ConeDart) :=
  {x : Old A c // ¬ Hole A.coneBase x.val}

/-- The face rotation on the old nonrim darts comes from the filling. -/
def ordinaryFace : Perm (Ordinary A c) := by
  let f (x : Ordinary A c) :=
    (h.fillFace_old_nonrim x.val x.property).choose
  have hf (x : Ordinary A c) :
      ¬ Hole A.coneBase (f x).val ∧
        h.encloses.fillFace (h.dartEquiv (.inl (.inl x.val))) =
          h.dartEquiv (.inl (.inl (f x))) :=
    (h.fillFace_old_nonrim x.val x.property).choose_spec
  let F (x : Ordinary A c) : Ordinary A c := ⟨f x, (hf x).1⟩
  have hF : Function.Injective F := by
    intro x y he
    have hh := congrArg (fun z : Ordinary A c => h.dartEquiv (.inl (.inl z.val))) he
    change h.dartEquiv (.inl (.inl (f x))) = h.dartEquiv (.inl (.inl (f y))) at hh
    rw [← (hf x).2, ← (hf y).2] at hh
    exact Subtype.ext (Sum.inl_injective (Sum.inl_injective
      (h.dartEquiv.injective (h.encloses.fillFace.injective hh))))
  exact Equiv.ofBijective F ⟨hF, Finite.injective_iff_surjective.mp hF⟩

theorem ordinaryFace_apply (x : Ordinary A c) :
    h.dartEquiv (.inl (.inl (h.ordinaryFace x).val)) =
      h.encloses.fillFace (h.dartEquiv (.inl (.inl x.val))) :=
  ((h.fillFace_old_nonrim x.val x.property).choose_spec.2).symm

/-- The selected rim is unchanged by cutting out the filling. -/
def rimEquiv : Rim A.coneBase ≃ {x : Old A c // Hole A.coneBase x.val} where
  toFun x := ⟨h.rimDart x, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The old face permutation replaces the cone triangles by the rim face. -/
def oldFace : Perm (Old A c) :=
  Equiv.permCongr (Equiv.sumCompl (fun x : Old A c => Hole A.coneBase x.val))
    (Perm.sumCongr (Equiv.permCongr h.rimEquiv (rimFace A.coneBase)) h.ordinaryFace)

theorem oldFace_rim (d : Rim A.coneBase) :
    h.oldFace (h.rimDart d) = h.rimDart (rimFace A.coneBase d) := by
  simp [oldFace, Equiv.sumCompl, rimEquiv, rimDart, d.property, Equiv.permCongr]

theorem oldFace_off (d : Ordinary A c) :
    h.oldFace d.val = (h.ordinaryFace d).val := by
  simp [oldFace, Equiv.sumCompl, d.property, Equiv.permCongr]

/-- The old outer root survives in the filling. -/
def outerRoot : Old A c :=
  h.oldEdge (h.rimDart ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩)

theorem outerRoot_val : h.outerRoot.val = A.root :=
  A.edge_edge _

/-- The first dart on the hole contour determines the inner root. -/
def innerRoot : Old A c := by
  let d := c.head h.encloses.simple.nonempty
  have hd : d ∈ c := List.head_mem _
  let a := (h.boundary_old d hd).choose
  have ha := (h.boundary_old d hd).choose_spec
  exact ⟨a, ha ▸ h.encloses.mem_fillDarts hd⟩

theorem dartEquiv_innerRoot :
    h.dartEquiv (.inl (.inl h.innerRoot)) = h.encloses.fillMap.root :=
  Subtype.ext ((h.boundary_old _ (List.head_mem h.encloses.simple.nonempty)).choose_spec).symm

/-- The uncapped carrier, with root on the old outer face. -/
def carrier : Cap.AMap (Old A c) :=
  ⟨h.oldEdge, h.oldEdge.trans h.oldFace, h.outerRoot⟩

theorem carrier_face : h.carrier.face = h.oldFace := by
  apply Equiv.ext
  intro d
  change h.oldFace (h.oldEdge (h.oldEdge d)) = h.oldFace d
  rw [h.oldEdge_oldEdge]

theorem carrier_rim {d : Old A c} : Hole h.carrier d ↔ Hole A.coneBase d.val := by
  have hr : h.oldEdge h.outerRoot =
      h.rimDart ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩ :=
    h.oldEdge_oldEdge _
  change h.carrier.face.SameCycle (h.oldEdge h.outerRoot) d ↔ _
  rw [h.carrier_face, hr]
  let d₀ : Rim A.coneBase := ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩
  change h.oldFace.SameCycle (h.rimDart d₀) d ↔ _
  have hn (n : ℕ) :
      (h.oldFace ^ n) (h.rimDart d₀) = h.rimDart ((rimFace A.coneBase ^ n) d₀) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, ih, h.oldFace_rim, pow_succ', mul_apply]
  constructor
  · intro hs
    obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
    rw [hn]
    exact ((rimFace A.coneBase ^ n) d₀).property
  · intro hd
    let x : Rim A.coneBase := ⟨d.val, hd⟩
    have hh : (rimFace A.coneBase).SameCycle d₀ x := sameCycle_subtypePerm.mpr hd
    obtain ⟨n, he⟩ := hh.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, hn, he]; rfl⟩

/-- Identify the rim of the uncapped carrier with the original rim. -/
def rimExtract : Rim h.carrier ≃ Rim A.coneBase where
  toFun d := ⟨d.val.val, h.carrier_rim.mp d.property⟩
  invFun d := ⟨h.rimDart d, h.carrier_rim.mpr d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rimExtract_face (d : Rim h.carrier) :
    h.rimExtract (rimFace h.carrier d) = rimFace A.coneBase (h.rimExtract d) := by
  apply Subtype.ext
  change (h.carrier.face d.val).val = (rimFace A.coneBase (h.rimExtract d)).val
  rw [h.carrier_face]
  have hd : d.val = h.rimDart (h.rimExtract d) := rfl
  rw [hd, h.oldFace_rim]
  rfl

/-- Coning the uncapped rotations recovers the canonical filling dart type. -/
def coneEquiv : Filled h.carrier ≃ Fill A c :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) h.rimExtract) h.rimExtract).trans h.dartEquiv

theorem coneEquiv_edge (d : Filled h.carrier) :
    h.coneEquiv ((cone h.carrier).edge d) = h.encloses.fillMap.edge (h.coneEquiv d) := by
  rcases d with (d | d) | d <;> rfl

theorem fillMap_face_eq (x : Fill A c) :
    (h.encloses.fillMap.face x : Fill A c) = h.encloses.fillFace x :=
  Subtype.ext (h.encloses.incl_face x)

set_option backward.isDefEq.respectTransparency false in
theorem coneEquiv_face (d : Filled h.carrier) :
    h.coneEquiv ((cone h.carrier).face d) = h.encloses.fillMap.face (h.coneEquiv d) := by
  let T := A.coneDisk.toRootedMap
  have hv (x : Fill A c) :
      Subtype.val (p := (· ∈ Fill A c)) (h.encloses.fillFace x) = fillNext (T := T) c x.val :=
    rfl
  rw [h.fillMap_face_eq]
  rcases d with (d | d) | d
  · change h.coneEquiv ((cone h.carrier).face (old h.carrier d)) = _
    by_cases hd : Hole h.carrier d
    · let u : Rim h.carrier := ⟨d, hd⟩
      rw [cone_face_old, dite_eq_left hd]
      apply Subtype.ext
      change spoke A.coneBase (h.rimExtract (rimFace h.carrier u)) =
        (h.encloses.fillFace (h.dartEquiv (.inl (.inl d)))).val
      rw [h.rimExtract_face, hv]
      change _ = fillNext (T := T) c (old A.coneBase d.val)
      rw [fillNext_of_notMem (T := T) (d := old A.coneBase d.val)
        (h.encloses.edge_notMem (h.old_inside (h.rimExtract u)))]
      change _ = (cone A.coneBase).face (old A.coneBase d.val)
      rw [cone_face_old, dite_eq_left (h.carrier_rim.mp hd)]
      rfl
    · let u : Ordinary A c := ⟨d, mt h.carrier_rim.mpr hd⟩
      rw [cone_face_old, dite_eq_right hd, h.carrier_face, h.oldFace_off u]
      change h.dartEquiv (.inl (.inl (h.ordinaryFace u).val)) =
        h.encloses.fillFace (h.dartEquiv (.inl (.inl d)))
      exact h.ordinaryFace_apply u
  · change h.coneEquiv ((cone h.carrier).face (spoke h.carrier d)) = _
    rw [cone_face_spoke]
    have hs : h.rimExtract ((rimFace h.carrier).symm d) =
        (rimFace A.coneBase).symm (h.rimExtract d) := by
      apply (rimFace A.coneBase).injective
      rw [← h.rimExtract_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    change centre A.coneBase (h.rimExtract ((rimFace h.carrier).symm d)) =
      (h.encloses.fillFace (h.dartEquiv (.inl (.inr (h.rimExtract d))))).val
    rw [hs, hv]
    change _ = fillNext (T := T) c (spoke A.coneBase (h.rimExtract d))
    rw [fillNext_of_notMem (T := T) (d := spoke A.coneBase (h.rimExtract d))
      (h.encloses.edge_notMem (h.spoke_inside (h.rimExtract d)))]
    rfl
  · apply Subtype.ext
    change old A.coneBase d.val.val =
      (h.encloses.fillFace (h.dartEquiv (.inr (h.rimExtract d)))).val
    rw [hv]
    change _ = fillNext (T := T) c (centre A.coneBase (h.rimExtract d))
    rw [fillNext_of_notMem (T := T) (d := centre A.coneBase (h.rimExtract d))
      (h.encloses.edge_notMem (h.inside (h.rimExtract d)))]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem coneEquiv_vertex (d : Filled h.carrier) :
    h.coneEquiv ((cone h.carrier).vertex d) =
      h.encloses.fillMap.vertex (h.coneEquiv d) := by
  have he (x : Filled h.carrier) : (cone h.carrier).edge ((cone h.carrier).edge x) = x := by
    apply h.coneEquiv.injective
    rw [h.coneEquiv_edge, h.coneEquiv_edge, h.encloses.fillMap.edge_edge]
  have hv := h.coneEquiv_face ((cone h.carrier).edge d)
  change h.coneEquiv ((cone h.carrier).vertex ((cone h.carrier).edge ((cone h.carrier).edge d))) =
    h.encloses.fillMap.face (h.coneEquiv ((cone h.carrier).edge d)) at hv
  rw [he, h.coneEquiv_edge, ← vertex_eq_face_edge] at hv
  exact hv

/-- The canonical filling has the Euler characteristic of a disk map. -/
theorem fillFinitePlanar : h.encloses.fillMap.IsFinitePlanar := by
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  exact h.encloses.isSubmap.isFinitePlanar (Counting.finitePlanar_of_isPlanar A.coneDisk.planar)

def fillCarrier : Cap.AMap (Fill A c) :=
  ⟨h.encloses.fillMap.edge, h.encloses.fillMap.vertex, h.encloses.fillMap.root⟩

theorem fillCarrier_valid : h.fillCarrier.Valid := by
  let T := h.encloses.fillMap
  have he : T.IsFinitePlanar := h.fillFinitePlanar
  have : Finite T.Dart := he.1
  exact ⟨T.edge_edge, T.edge_ne, RootStep.carrier_connected _, by
    change 2 * (Nat.card T.Vertex + Nat.card T.Face) = Nat.card T.Dart + 4
    have hu : Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2 := he.2
    rw [PeelingD2.card_dart T, hu]
    omega⟩

set_option backward.isDefEq.respectTransparency false in
/-- Removing the cone preserves planarity and connectedness of this filling. -/
theorem carrier_valid : h.carrier.Valid := by
  apply valid_of_cone_valid
  have : Finite (Fill A c) := h.fillFinitePlanar.1
  have he (x : Fill A c) :
      h.coneEquiv.symm (h.fillCarrier.edge x) = (cone h.carrier).edge (h.coneEquiv.symm x) := by
    apply h.coneEquiv.injective
    rw [h.coneEquiv_edge]
    change h.coneEquiv (h.coneEquiv.symm (h.fillCarrier.edge x)) =
      h.fillCarrier.edge (h.coneEquiv (h.coneEquiv.symm x))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv (x : Fill A c) :
      h.coneEquiv.symm (h.fillCarrier.vertex x) = (cone h.carrier).vertex (h.coneEquiv.symm x) := by
    apply h.coneEquiv.injective
    rw [h.coneEquiv_vertex]
    change h.coneEquiv (h.coneEquiv.symm (h.fillCarrier.vertex x)) =
      h.fillCarrier.vertex (h.coneEquiv (h.coneEquiv.symm x))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Cap.iso_valid (M := h.fillCarrier) (N := cone h.carrier)
    (e := h.coneEquiv.symm) he hv h.fillCarrier_valid

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus.ConeRegion
