/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusPointed

/-!
# Coning off the outer face of an annulus

The rotation construction adapts the face-coning argument in
PercolationLooptrees. Only the marked outer face is coned, irrespective of
its degree. The other boundary is retained.
-/

@[expose] public section

open Set Equiv Equiv.Perm BGW.RandomMaps
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.AnnulusCone

open PercolationLooptrees.Proofs.Cap
open PercolationLooptrees.Proofs

noncomputable section

variable {E : Type} (M : Cap.AMap E)

/-- The face to fill by a cone, including all its corners. -/
def Hole (d : E) : Prop := M.IsExt d

theorem hole_face (d : E) : Hole M (M.face d) ↔ Hole M d := by
  change M.face.SameCycle (M.edge M.root) (M.face d) ↔ _
  exact sameCycle_apply_right

abbrev Rim := {d // Hole M d}
abbrev Filled := (E ⊕ Rim M) ⊕ Rim M

variable [Finite E]

def rimFace : Perm (Rim M) := M.face.subtypePerm (hole_face M)

def old (d : E) : Filled M := .inl (.inl d)
def spoke (d : Rim M) : Filled M := .inl (.inr d)
def centre (d : Rim M) : Filled M := .inr d

/-- Swap each marked corner with its new outgoing spoke dart. -/
def insertSpokes : Perm (E ⊕ Rim M) := by
  classical
  let f : E ⊕ Rim M → E ⊕ Rim M :=
    Sum.elim (fun d => if h : Hole M d then .inr ⟨d, h⟩ else .inl d)
      (fun d => .inl d.val)
  refine (show Function.Involutive f from ?_).toPerm f
  rintro (d | d) <;> simp [f]
  · split <;> simp_all
  · simp [d.property]

def coneVertexLeft : Perm (E ⊕ Rim M) :=
  (Perm.sumCongr M.vertex (.refl _)).trans (insertSpokes M)

/-- At each corner of a nontriangular face, insert one outgoing spoke. The other
ends of the spokes rotate around the new vertex in reverse face order. -/
def cone : Cap.AMap (Filled M) :=
  ⟨Perm.sumCongr (Perm.sumCongr M.edge (.refl _)) (.refl _) |>.trans
      ((Equiv.sumAssoc E (Rim M) (Rim M)).trans
        ((Equiv.sumCongr (.refl _) (Equiv.sumComm (Rim M) (Rim M))).trans
          (Equiv.sumAssoc E (Rim M) (Rim M)).symm)),
    Perm.sumCongr (coneVertexLeft M) (rimFace M).symm, old M M.root⟩

omit [Finite E] in
@[local simp] theorem cone_edge_old (d : E) : (cone M).edge (old M d) = old M (M.edge d) := rfl
omit [Finite E] in
@[local simp] theorem cone_edge_spoke (d : Rim M) : (cone M).edge (spoke M d) = centre M d := rfl
omit [Finite E] in
@[local simp] theorem cone_edge_centre (d : Rim M) : (cone M).edge (centre M d) = spoke M d := rfl

omit [Finite E] in
@[local simp] private lemma vertexLeft_inl (d : E) :
    coneVertexLeft M (.inl d) =
      if h : Hole M (M.vertex d) then .inr ⟨M.vertex d, h⟩ else .inl (M.vertex d) := by
  classical
  rfl

omit [Finite E] in
@[local simp] private lemma vertexLeft_inr (d : Rim M) :
    coneVertexLeft M (.inr d) = .inl d.val := rfl

omit [Finite E] in
@[local simp] theorem cone_vertex_old (d : E) :
    (cone M).vertex (old M d) =
      if h : Hole M (M.vertex d) then spoke M ⟨M.vertex d, h⟩ else old M (M.vertex d) := by
  classical
  change Sum.inl (coneVertexLeft M (Sum.inl d)) = _
  rw [vertexLeft_inl]
  split <;> rfl

omit [Finite E] in
@[local simp] theorem cone_vertex_spoke (d : Rim M) :
    (cone M).vertex (spoke M d) = old M d.val := rfl

omit [Finite E] in
@[local simp] theorem cone_vertex_centre (d : Rim M) :
    (cone M).vertex (centre M d) = centre M ((rimFace M).symm d) := rfl

omit [Finite E] in
@[local simp] theorem cone_face_old (d : E) :
    (cone M).face (old M d) =
      if h : Hole M d then spoke M (rimFace M ⟨d, h⟩) else old M (M.face d) := by
  classical
  rw [AMap.face_apply, cone_edge_old, cone_vertex_old]
  by_cases h : Hole M d
  · rw [dite_eq_left h, dite_eq_left (show Hole M (M.vertex (M.edge d)) from (hole_face M d).mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ Hole M (M.vertex (M.edge d)) from
      mt (hole_face M d).mp h)]
    rfl

omit [Finite E] in
@[local simp] theorem cone_face_spoke (d : Rim M) :
    (cone M).face (spoke M d) = centre M ((rimFace M).symm d) := rfl

omit [Finite E] in
@[local simp] theorem cone_face_centre (d : Rim M) :
    (cone M).face (centre M d) = old M d.val := rfl

private def vertexProjection : E ⊕ Rim M → E := Sum.elim id Subtype.val

omit [Finite E] in
private lemma proj_vertex (x : E ⊕ Rim M) :
    M.vertex.SameCycle (vertexProjection M (coneVertexLeft M x)) (vertexProjection M x) := by
  classical
  rcases x with d | d
  · rw [vertexLeft_inl]
    split <;> exact (sameCycle_of_eq rfl : M.vertex.SameCycle d (M.vertex d)).symm
  · exact SameCycle.refl _ _

omit [Finite E] in
private lemma incl_vertex (d : E) :
    (coneVertexLeft M).SameCycle (.inl d) (.inl (M.vertex d)) := by
  classical
  have h := sameCycle_of_eq (f := coneVertexLeft M) (x := Sum.inl d) rfl
  rw [vertexLeft_inl] at h
  split at h
  · exact h.trans (sameCycle_of_eq (vertexLeft_inr M _))
  · exact h

omit [Finite E] in
private lemma lift_vertex (x : E ⊕ Rim M) :
    (coneVertexLeft M).SameCycle x (.inl (vertexProjection M x)) := by
  rcases x with d | d
  · exact SameCycle.refl _ _
  · exact sameCycle_of_eq (vertexLeft_inr M d)

private lemma card_cone_vertex :
    Nat.card (OrbitClass (cone M).vertex) =
      Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass (rimFace M)) := by
  change Nat.card (OrbitClass (Perm.sumCongr (coneVertexLeft M) (rimFace M).symm)) = _
  rw [card_orbit_sumCongr, card_orbitClass_eq_of_proj _ M.vertex Sum.inl (vertexProjection M)
    (proj_vertex M) (incl_vertex M) (lift_vertex M) (fun d => SameCycle.refl _ _)]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := Quotient.map id (fun _ _ h => sameCycle_inv.mp h)
      invFun := Quotient.map id (fun _ _ h => sameCycle_inv.mpr h)
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

private abbrev Kept := {d // ¬ Hole M d}

private def keptFace : Perm (Kept M) :=
  M.face.subtypePerm (fun d => not_congr (hole_face M d))

private lemma card_old_face :
    Nat.card (OrbitClass M.face) =
      Nat.card (OrbitClass (rimFace M)) + Nat.card (OrbitClass (keptFace M)) := by
  classical
  rw [← card_orbit_sumCongr]
  apply card_orbit_conj (Equiv.sumCompl (Hole M)).symm
  intro d
  by_cases hd : Hole M d
  · simp [Equiv.sumCompl, hd, (hole_face M d).mpr hd, rimFace]
  · simp [Equiv.sumCompl, hd, mt (hole_face M d).mp hd, keptFace]

private def faceProjection : Filled M → Rim M ⊕ Kept M := by
  classical
  exact Sum.elim (Sum.elim (Equiv.sumCompl (Hole M)).symm
    (fun d => .inl ((rimFace M).symm d))) Sum.inl

private def faceSection : Rim M ⊕ Kept M → Filled M := fun d =>
  old M (Equiv.sumCompl (Hole M) d)

private lemma card_cone_face :
    Nat.card (OrbitClass (cone M).face) =
      Nat.card (Rim M) + Nat.card (OrbitClass (keptFace M)) := by
  classical
  let p : Perm (Rim M ⊕ Kept M) := Perm.sumCongr (.refl _) (keptFace M)
  have oldR (d : Rim M) : faceProjection M (old M d.val) = .inl d := by
    simp [faceProjection, old, Equiv.sumCompl, d.property]
  have oldK (d : Kept M) : faceProjection M (old M d.val) = .inr d := by
    simp [faceProjection, old, Equiv.sumCompl, d.property]
  have hsR (d : Rim M) : faceSection M (.inl d) = old M d.val := rfl
  have hsK (d : Kept M) : faceSection M (.inr d) = old M d.val := rfl
  have hsp (d : Rim M) :
      faceProjection M (spoke M d) = .inl ((rimFace M).symm d) := rfl
  have hce (d : Rim M) : faceProjection M (centre M d) = .inl d := rfl
  have h₁ (x) : p.SameCycle (faceProjection M ((cone M).face x)) (faceProjection M x) := by
    rcases x with (d | d) | d
    · change p.SameCycle (faceProjection M ((cone M).face (old M d)))
        (faceProjection M (old M d))
      by_cases hd : Hole M d
      · rw [cone_face_old, dite_eq_left hd, hsp, Equiv.symm_apply_apply, oldR ⟨d, hd⟩]
      · rw [cone_face_old, dite_eq_right hd, oldK ⟨d, hd⟩]
        change p.SameCycle (faceProjection M (old M (keptFace M ⟨d, hd⟩).val)) _
        rw [oldK]
        exact (sameCycle_of_eq (f := p) (x := Sum.inr ⟨d, hd⟩) rfl).symm
    · change p.SameCycle (faceProjection M ((cone M).face (spoke M d))) _
      rw [cone_face_spoke, hce, show Sum.inl (Sum.inr d) = spoke M d from rfl, hsp]
    · change p.SameCycle (faceProjection M ((cone M).face (centre M d))) _
      rw [cone_face_centre, oldR d, show Sum.inr d = centre M d from rfl, hce]
  have h₂ (x) : (cone M).face.SameCycle (faceSection M x) (faceSection M (p x)) := by
    rcases x with d | d
    · exact SameCycle.refl _ _
    · rw [show p (.inr d) = .inr (keptFace M d) from rfl, hsK, hsK]
      exact sameCycle_of_eq (by rw [cone_face_old, dite_eq_right d.property]; rfl)
  have h₃ (x) : (cone M).face.SameCycle x (faceSection M (faceProjection M x)) := by
    rcases x with (d | d) | d
    · change (cone M).face.SameCycle (old M d) (faceSection M (faceProjection M (old M d)))
      by_cases hd : Hole M d
      · rw [oldR ⟨d, hd⟩, hsR]
      · rw [oldK ⟨d, hd⟩, hsK]
    · change (cone M).face.SameCycle (spoke M d) (faceSection M (faceProjection M (spoke M d)))
      rw [hsp, hsR]
      exact (sameCycle_of_eq (cone_face_spoke M d)).trans (sameCycle_of_eq (cone_face_centre M _))
    · change (cone M).face.SameCycle (centre M d) (faceSection M (faceProjection M (centre M d)))
      rw [hce, hsR]
      exact sameCycle_of_eq (cone_face_centre M d)
  have h₄ (x) : p.SameCycle (faceProjection M (faceSection M x)) x := by
    rcases x with d | d
    · rw [hsR, oldR]
    · rw [hsK, oldK]
  rw [card_orbitClass_eq_of_proj _ p _ _ h₁ h₂ h₃ h₄, card_orbit_sumCongr]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := Quotient.lift id (fun a b hab => by
        change (1 : Perm (Rim M)).SameCycle a b at hab
        obtain ⟨z, hz⟩ := hab
        simpa using hz)
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

/-- Each coned face of degree `k` contributes one vertex and `k` edges and is
replaced by `k` triangular faces. These changes preserve the Euler relation. -/
theorem cone_valid (hM : M.Valid) : (cone M).Valid := by
  classical
  have hα : ∀ x, (cone M).edge ((cone M).edge x) = x := by
    rintro ((d | d) | d)
    · exact congrArg (old M) (hM.1 d)
    · rfl
    · rfl
  refine ⟨hα, ?_, ?_, ?_⟩
  · rintro ((d | d) | d)
    · intro h
      exact hM.2.1 d (Sum.inl.inj (Sum.inl.inj h))
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
  · rw [rotationConnected_iff_efConn _ _ hα]
    intro C hC x hx y
    have old_next (d : E) (hd : old M d ∈ C) : old M (M.face d) ∈ C := by
      have hf := (hC _ hd).2
      change (cone M).face (old M d) ∈ C at hf
      rw [cone_face_old] at hf
      split at hf
      · exact (hC _ (hC _ hf).1).2
      · exact hf
    let C₀ : Set E := {d | old M d ∈ C}
    have hC₀ : ∀ d ∈ C₀, M.edge d ∈ C₀ ∧ M.face d ∈ C₀ :=
      fun d hd => ⟨(hC _ hd).1, old_next d hd⟩
    have hex : ∃ d, d ∈ C₀ := by
      rcases x with (d | d) | d
      · exact ⟨d, hx⟩
      · exact ⟨d.val, (hC _ (hC _ hx).1).2⟩
      · exact ⟨d.val, (hC _ hx).2⟩
    obtain ⟨d, hd⟩ := hex
    have hall := (rotationConnected_iff_efConn _ _ hM.1).mp hM.2.2.1 C₀ hC₀ d hd
    have hsp (a : Rim M) : spoke M a ∈ C := by
      have h := (hC _ (hall ((rimFace M).symm a).val)).2
      change (cone M).face (old M ((rimFace M).symm a).val) ∈ C at h
      simpa only [cone_face_old, dite_eq_left ((rimFace M).symm a).property, Subtype.coe_eta,
        Equiv.apply_symm_apply] using h
    rcases y with (a | a) | a
    · exact hall a
    · exact hsp a
    · exact (hC _ (hsp a)).1
  · rw [card_cone_vertex, card_cone_face, Nat.card_sum, Nat.card_sum]
    have h := hM.2.2.2
    rw [card_old_face] at h
    omega


/-- The cone preserves enough of the vertex, face and edge counts to recover
validity of the map before coning. -/
theorem valid_of_cone_valid (h : (cone M).Valid) : M.Valid := by
  have he (d : E) : M.edge (M.edge d) = d :=
    Sum.inl_injective (Sum.inl_injective (h.1 (old M d)))
  have hn (d : E) : M.edge d ≠ d :=
    fun hd => h.2.1 (old M d) (congrArg (old M) hd)
  refine ⟨he, hn, ?_, ?_⟩
  · rw [rotationConnected_iff_efConn _ _ he]
    intro S hS x hx y
    let P : Filled M → Prop
      | .inl (.inl d) => d ∈ S
      | .inl (.inr d) => ((rimFace M).symm d).val ∈ S
      | .inr d => d.val ∈ S
    have hc (d : Rim M) :
        ((rimFace M).symm d).val ∈ S ↔ d.val ∈ S := by
      have hinv (z : E) (hz : z ∈ S) : M.face.symm z ∈ S := by
        obtain ⟨n, hn⟩ :=
          (sameCycle_symm_apply_right.mpr (SameCycle.refl M.face z)).exists_nat_pow_eq
        rw [← hn]
        clear hn
        induction n with
        | zero => exact hz
        | succ n ih =>
          rw [pow_succ', mul_apply]
          exact (hS _ ih).2
      constructor
      · intro hd
        have hh := (hS _ hd).2
        change M.face (M.face.symm d.val) ∈ S at hh
        simpa using hh
      · exact hinv _
    have hP : ∀ d ∈ {d | P d}, (cone M).edge d ∈ {d | P d} ∧
        (cone M).face d ∈ {d | P d} := by
      rintro ((d | d) | d) hd
      · change d ∈ S at hd
        refine ⟨(hS _ hd).1, ?_⟩
        change P ((cone M).face (old M d))
        rw [cone_face_old]
        split
        · change ((rimFace M).symm (rimFace M _)).val ∈ S
          simpa using hd
        · exact (hS _ hd).2
      · change ((rimFace M).symm d).val ∈ S at hd
        exact ⟨(hc d).mp hd, hd⟩
      · change d.val ∈ S at hd
        exact ⟨(hc d).mpr hd, hd⟩
    exact (rotationConnected_iff_efConn _ _ h.1).mp h.2.2.1
      {d | P d} hP (old M x) hx (old M y)
  · have hh := h.2.2.2
    rw [card_cone_vertex, card_cone_face, Nat.card_sum, Nat.card_sum] at hh
    rw [card_old_face]
    omega

/-- Adding the spokes preserves and reflects coincidence of old vertices. -/
theorem cone_vertex_old_iff (d e : E) :
    (cone M).vertex.SameCycle (old M d) (old M e) ↔ M.vertex.SameCycle d e := by
  change (Perm.sumCongr (coneVertexLeft M) (rimFace M).symm).SameCycle
    (.inl (.inl d)) (.inl (.inl e)) ↔ _
  rw [sumCongr_sameCycle_inl]
  have h := sameCycle_iff_of_proj (proj_vertex M) (incl_vertex M) (lift_vertex M)
    (Sum.inl d) (Sum.inl e)
  constructor
  · rintro ⟨x, he, hx⟩
    exact h.mp ((Sum.inl_injective he).symm ▸ hx)
  · intro hx
    exact ⟨_, rfl, h.mpr hx⟩

omit [Finite E] in
/-- The non-apex end of each spoke has the original corner as its origin. -/
theorem cone_vertex_spoke_old (d : Rim M) :
    (cone M).vertex.SameCycle (spoke M d) (old M d.val) :=
  sameCycle_of_eq (cone_vertex_spoke M d)

omit [Finite E] in
/-- No old vertex is the cone apex. -/
theorem cone_vertex_not_centre (d : E) (x : Rim M) :
    ¬ (cone M).vertex.SameCycle (old M d) (centre M x) := by
  intro h
  obtain ⟨y, he, _⟩ := (sumCongr_sameCycle_inl (coneVertexLeft M) (rimFace M).symm _ _).mp h
  exact Sum.inr_ne_inl he

/-- Every dart of an unchanged face is an old dart on the same face. -/
theorem cone_face_kept (d : E) (hd : ¬ Hole M d) (x : Filled M) :
    (cone M).face.SameCycle (old M d) x ↔ ∃ e, x = old M e ∧ M.face.SameCycle d e := by
  have hp (n : ℕ) : ((cone M).face ^ n) (old M d) = old M ((M.face ^ n) d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, cone_face_old, pow_succ', mul_apply]
      have hsc : M.face.SameCycle d ((M.face ^ n) d) := (SameCycle.refl _ _).pow_right
      exact dite_eq_right (fun h => hd (h.trans hsc.symm))
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨_, hp n, (SameCycle.refl _ _).pow_right⟩
  · rintro ⟨e, rfl, he⟩
    obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, hp]⟩

/-- The degree of a face off the old outer boundary is unchanged. -/
theorem cone_face_card_old (d : E) (hd : ¬ Hole M d) :
    Nat.card {x // (cone M).face.SameCycle (old M d) x} =
      Nat.card {e // M.face.SameCycle d e} := by
  apply Nat.card_congr
  refine (Equiv.ofBijective
    (fun e : {e // M.face.SameCycle d e} =>
      (⟨old M e.val, (cone_face_kept M d hd _).mpr ⟨e.val, rfl, e.property⟩⟩ :
        {x // (cone M).face.SameCycle (old M d) x})) ⟨?_, ?_⟩).symm
  · intro x y he
    exact Subtype.ext (Sum.inl_injective (Sum.inl_injective (congrArg Subtype.val he)))
  · intro x
    obtain ⟨e, he, hc⟩ := (cone_face_kept M d hd _).mp x.property
    exact ⟨⟨e, hc⟩, Subtype.ext he.symm⟩

omit [Finite E] in
/-- Each new face has one old side, one outgoing spoke, and one spoke from the apex. -/
theorem cone_triangle (d : Rim M) :
    Tri3 (cone M).face (old M d.val) ∧
      Tri3 (cone M).face (spoke M ((rimFace M) d)) ∧
      Tri3 (cone M).face (centre M d) := by
  have h₀ : (cone M).face (old M d.val) = spoke M (rimFace M d) := by
    rw [cone_face_old, dite_eq_left d.property, Subtype.coe_eta]
  have h₁ : (cone M).face (spoke M (rimFace M d)) = centre M d := by
    rw [cone_face_spoke, Equiv.symm_apply_apply]
  have h₂ : (cone M).face (centre M d) = old M d.val := rfl
  simp only [Tri3, h₀, h₁, h₂]
  simp [old, spoke, centre]

/-- Every newly created face has degree three. -/
theorem cone_face_card_new (x : Filled M) (hx : ¬ ∃ d, x = old M d ∧ ¬ Hole M d) :
    Nat.card {y // (cone M).face.SameCycle x y} = 3 := by
  apply (card_sameCycle_eq_three_iff _ _).mpr
  rcases x with (d | d) | d
  · have hh : Hole M d := Classical.byContradiction (fun h => hx ⟨d, rfl, h⟩)
    exact (cone_triangle M ⟨d, hh⟩).1
  · have hh := (cone_triangle M ((rimFace M).symm d)).2.1
    rwa [Equiv.apply_symm_apply] at hh
  · exact (cone_triangle M d).2.2

end
end StageB.Corollary26.AnnulusCone
end PlanarMapsGrowthFragmentations
