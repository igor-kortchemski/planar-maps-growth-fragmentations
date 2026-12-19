/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Annulus

/-!
# Annular census and partition function

A rooted annulus has two ordered boundary roots. Fixing both perimeters and
the volume fixes its number of darts.
-/

@[expose] public section

open Set
open scoped Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open Counting

/-- An isomorphism preserves the marked root on each boundary. -/
def Iso (A B : Annulus) : Prop :=
  ∃ e : MapIso A.toRootedMap B.toRootedMap, e.darts A.innerRoot = B.innerRoot

instance isoSetoid : Setoid Annulus where
  r := Iso
  iseqv := by
    refine ⟨fun _ => ⟨⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      exact ⟨⟨e.darts.symm, by simp [← e.root],
        fun d => e.darts.injective (by simp [e.edge]),
        fun d => e.darts.injective (by simp [e.vertex])⟩, by simp [← he]⟩
    · rintro A B D ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨⟨e.darts.trans f.darts, by simp [e.root, f.root],
        fun d => by simp [e.edge, f.edge], fun d => by simp [e.vertex, f.vertex]⟩,
        by simp [he, hf]⟩

/-- Both perimeters and the volume are invariant under two-root isomorphism. -/
theorem Iso.size {A B : Annulus} (h : A.Iso B) :
    A.innerPerimeter = B.innerPerimeter ∧ A.perimeter = B.perimeter ∧ A.volume = B.volume := by
  obtain ⟨e, he⟩ := h
  have hf : e.faces A.innerFace = B.innerFace := by
    unfold innerFace
    rw [e.faces_leftFace, e.edge, he]
  have hi : A.innerPerimeter = B.innerPerimeter := by
    apply Nat.card_congr (e.darts.subtypeEquiv _)
    intro d
    change A.leftFace d = A.innerFace ↔ B.leftFace (e.darts d) = B.innerFace
    rw [← hf, ← e.faces_leftFace, e.faces.apply_eq_iff_eq]
  have ho := e.perimeter
  have hv := Nat.card_congr e.vertices
  have ha := A.card_vertices
  have hb := B.card_vertices
  refine ⟨hi, ho, ?_⟩
  change Nat.card A.Vertex = Nat.card B.Vertex at hv
  change A.perimeter = B.perimeter at ho
  omega

/-- The annular dart count includes both boundary lengths. -/
theorem card_dart (A : Annulus) :
    Nat.card A.Dart = 6 * A.volume + 4 * (A.perimeter + A.innerPerimeter) := by
  let : Finite A.Face := Quotient.finite _
  let := Fintype.ofFinite A.Face
  let f (x : A.Face) := {d : A.Dart | A.leftFace d = x}.ncard
  have hf (x : A.Face) :
      f x + (if x = A.externalFace then 3 else 0) + (if x = A.innerFace then 3 else 0) =
        3 + (if x = A.externalFace then A.perimeter else 0) +
          (if x = A.innerFace then A.innerPerimeter else 0) := by
    by_cases h : x = A.externalFace
    · subst x
      simp [A.externalFace_ne_innerFace, f, RootedMap.perimeter, add_comm]
    by_cases h' : x = A.innerFace
    · subst x
      simp [A.externalFace_ne_innerFace.symm, f, innerPerimeter, add_comm]
    simpa [f, h, h'] using A.triangle x h h'
  have hD : Nat.card A.Dart = ∑ x : A.Face, f x := by
    change Nat.card A.Dart = ∑ x : A.Face, Nat.card {d : A.Dart // A.leftFace d = x}
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv A.leftFace), Nat.card_sigma]
  have hbalance : Nat.card A.Dart + 3 + 3 =
      3 * Nat.card A.Face + A.perimeter + A.innerPerimeter := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hf x)
    simpa [Finset.sum_add_distrib, ← hD, ← Nat.card_eq_fintype_card, mul_comm 3] using hs
  have he := PeelingD2.card_dart A.toRootedMap
  have hE := A.euler
  have hV := A.card_vertices
  omega

/-- Census of the two-root annuli with volume `n` and boundary lengths `k` and `p`. -/
def census (n k p : ℕ) : Set (Quotient isoSetoid) :=
  Quotient.mk _ '' {A | A.volume = n ∧ A.innerPerimeter = k ∧ A.perimeter = p}

/-- The selected representative of a census element has the specified size. -/
theorem census_out {n k p : ℕ} (a : census n k p) :
    (Quotient.out a.val).volume = n ∧ (Quotient.out a.val).innerPerimeter = k ∧
      (Quotient.out a.val).perimeter = p := by
  obtain ⟨A, hA, hq⟩ := a.property
  have he : A.Iso (Quotient.out a.val) :=
    Quotient.exact (hq.trans (Quotient.out_eq a.val).symm)
  obtain ⟨hinner, houter, hvolume⟩ := he.size
  exact ⟨hvolume.symm.trans hA.1, hinner.symm.trans hA.2.1, houter.symm.trans hA.2.2⟩

private noncomputable def censusDarts {n k p : ℕ} (a : census n k p) :
    (Quotient.out a.val).Dart ≃ Fin (6 * n + 4 * (p + k)) := by
  let A := Quotient.out a.val
  have h := A.card_dart
  obtain ⟨hvol, hin, hout⟩ := census_out a
  change A.volume = n at hvol
  change A.innerPerimeter = k at hin
  change A.perimeter = p at hout
  rw [hvol, hin, hout] at h
  exact (Finite.equivFin A.Dart).trans (finCongr h)

/-- Each census is finite since both rotations and both roots can be recorded on a fixed
finite dart type. -/
theorem census_finite (n k p : ℕ) : (census n k p).Finite := by
  classical
  let D := Fin (6 * n + 4 * (p + k))
  let encode : census n k p → Equiv.Perm D × Equiv.Perm D × D × D := fun a =>
    let A := Quotient.out a.val
    let e := censusDarts a
    ⟨e.permCongr A.edge, e.permCongr A.vertex, e A.root, e A.innerRoot⟩
  change Finite ↑(census n k p)
  refine Finite.of_injective encode ?_
  intro a b hab
  let A := Quotient.out a.val
  let B := Quotient.out b.val
  let e := censusDarts a
  let f := censusDarts b
  let g : A.Dart ≃ B.Dart := e.trans f.symm
  have hα : e.permCongr A.edge = f.permCongr B.edge := congrArg Prod.fst hab
  have hσ : e.permCongr A.vertex = f.permCongr B.vertex := congrArg (·.2.1) hab
  have hroot : e A.root = f B.root := congrArg (·.2.2.1) hab
  have hmark : e A.innerRoot = f B.innerRoot := congrArg (·.2.2.2) hab
  have comm (u : Equiv.Perm A.Dart) (v : Equiv.Perm B.Dart)
      (h : e.permCongr u = f.permCongr v) (x : A.Dart) : g (u x) = v (g x) := by
    have hh := DFunLike.congr_fun h (e x)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hh
    exact (Equiv.symm_apply_eq f).mpr hh
  have he : A.Iso B :=
    ⟨⟨g, (Equiv.symm_apply_eq f).mpr hroot, comm _ _ hα, comm _ _ hσ⟩,
      (Equiv.symm_apply_eq f).mpr hmark⟩
  exact Subtype.ext ((Quotient.out_eq a.val).symm.trans
    ((Quotient.sound he).trans (Quotient.out_eq b.val)))

/-- Critical Boltzmann partition function for the annular census. -/
noncomputable def partition (k p : ℕ) : ℝ :=
  ∑' n : ℕ, criticalWeight ^ n * (census n k p).ncard

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
