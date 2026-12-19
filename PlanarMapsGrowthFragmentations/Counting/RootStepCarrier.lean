/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.PeelingCarrier
public import PlanarMapsGrowthFragmentations.Counting.MapIso

/-!
# Finite triangulations as root-edge peeling carriers
-/

@[expose] public section

open Set Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

/-- Retain the two rotations and the root of a rooted map. -/
def carrier (T : RootedMap) : AMap T.Dart := ⟨T.edge, T.vertex, T.root⟩

theorem carrier_external (T : RootedMap) (d : T.Dart) :
    (carrier T).IsExt d ↔ T.leftFace d = T.externalFace :=
  ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

theorem carrier_perim (T : RootedMap) : (carrier T).perim = T.perimeter :=
  Nat.card_congr (Equiv.subtypeEquivRight (carrier_external T))

theorem carrier_inner (T : RootedMap) : (carrier T).inner = T.innerVertices := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro x
  change (∀ d, T.origin d = x → ¬ (carrier T).IsExt d) ↔
    ¬ ∃ d, T.origin d = x ∧ T.leftFace d = T.externalFace
  simp only [carrier_external, not_exists, not_and]

theorem carrier_simple (T : RootedMap) [Finite T.Dart] :
    (carrier T).Simple ↔
      InjOn T.origin {d | T.leftFace d = T.externalFace} := by
  rw [AMap.simple_iff]
  constructor
  · intro h d hd e he hde
    exact h d e ((carrier_external T d).mpr hd) ((carrier_external T e).mpr he)
      (Quotient.exact hde)
  · intro h d e hd he hde
    exact h ((carrier_external T d).mp hd) ((carrier_external T e).mp he)
      (Quotient.sound hde)

theorem carrier_tri (T : RootedMap) :
    (carrier T).Tri ↔ ∀ d, T.leftFace d ≠ T.externalFace →
      {e | T.leftFace e = T.leftFace d}.ncard = 3 := by
  change (∀ f : T.Face, f ≠ T.externalFace → Nat.card {d // T.leftFace d = f} = 3) ↔ _
  exact ⟨fun h d => h (T.leftFace d), fun h f => Quotient.inductionOn f h⟩

private theorem cycle_card_edge (T : RootedMap) (d : T.Dart) :
    {e | T.edge.SameCycle d e}.ncard = 2 := by
  have h₂ : T.edge ^ (2 : ℤ) = 1 := by
    ext x
    simp [pow_two, T.edge_edge]
  have hset : {e | T.edge.SameCycle d e} = {d, T.edge d} := by
    ext e
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      rw [zpow_eq_zpow_emod i h₂] at hi
      have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases h with h | h <;> simp_all
    · rintro (rfl | rfl)
      · exact SameCycle.refl _ _
      · exact ⟨1, by simp⟩
  rw [hset]
  exact Set.ncard_pair (T.edge_ne d).symm

private theorem dart_card (T : RootedMap) [Finite T.Dart] :
    Nat.card T.Dart = 2 * Nat.card T.Edge := by
  classical
  let : Finite T.Edge := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Dart
  let := Fintype.ofFinite T.Edge
  let π : T.Dart → T.Edge := Quotient.mk _
  have hc (x : T.Edge) : Nat.card {d // π d = x} = 2 := by
    refine Quotient.inductionOn x fun d => ?_
    rw [← cycle_card_edge T d]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e =>
      ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← @Fintype.card_congr _ _ (Sigma.instFintype) _ (Equiv.sigmaFiberEquiv π),
    Fintype.card_sigma]
  simp [← Nat.card_eq_fintype_card, hc, Nat.mul_comm]

theorem carrier_connected (T : RootedMap) [Finite T.Dart] :
    RotationConnected T.edge T.vertex := by
  apply (rc_iff _ _).mpr
  intro P hP x hx y
  let G := Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart))
  obtain ⟨fx, hfx, hxroot⟩ := T.connected x
  obtain ⟨fy, hfy, hyroot⟩ := T.connected y
  have hmem : fy * fx⁻¹ ∈ G := G.mul_mem hfy (G.inv_mem hfx)
  have heval : (fy * fx⁻¹) x = y := by
    rw [← hxroot, ← hyroot]
    simp
  rw [← heval]
  clear heval hyroot hxroot hfy hfx y
  generalize fy * fx⁻¹ = f at hmem ⊢
  change f ∈ Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart)) at hmem
  induction hmem using Subgroup.closure_induction generalizing x with
  | mem f hf =>
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact (hP x hx).1
    · obtain rfl := Set.mem_singleton_iff.mp hf
      exact (hP x hx).2
  | one => exact hx
  | mul f g _ _ hf hg => exact hf (g x) (hg x hx)
  | inv f _ ih => exact closed_symm ih x hx

/-- A finite project triangulation gives a valid carrier of the same size and perimeter. -/
theorem carrier_valid (T : Triangulation) [Finite T.Dart] :
    (carrier T.toRootedMap).Valid := by
  refine ⟨T.edge_edge, T.edge_ne, carrier_connected _, ?_⟩
  have h := (Counting.finitePlanar_of_isPlanar T.planar).2
  change 2 * (Nat.card T.Vertex + Nat.card T.Face) = Nat.card T.Dart + 4
  rw [dart_card T.toRootedMap, h]
  omega

/-- Realize a finite valid carrier on its own dart type. -/
def realizeMap {D : Type} [Finite D] (M : AMap D) (h : M.Valid) : RootedMap where
  Dart := D
  edge := M.edge
  vertex := M.vertex
  root := M.root
  edge_edge := h.1
  edge_ne := h.2.1
  connected d := by
    let G := Subgroup.closure ({M.edge, M.vertex} : Set (Equiv.Perm D))
    let P (e : D) : Prop := ∃ g ∈ G, g M.root = e
    have he : M.edge ∈ G := Subgroup.subset_closure (by simp)
    have hv : M.vertex ∈ G := Subgroup.subset_closure (by simp)
    have hP : Closed M.edge M.vertex P := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨⟨M.edge * g, G.mul_mem he hg, rfl⟩, ⟨M.vertex * g, G.mul_mem hv hg, rfl⟩⟩
    exact (rc_iff _ _).mp h.2.2.1 P hP M.root ⟨1, G.one_mem, rfl⟩ d
  locallyFinite _ := Set.toFinite _

@[simp] theorem carrier_realizeMap {D : Type} [Finite D] (M : AMap D) (h : M.Valid) :
    carrier (realizeMap M h) = M := by cases M; rfl

/-- A valid simple triangular carrier gives a triangulation with the same rotations and root. -/
def realize {D : Type} [Finite D] (M : AMap D) (h : M.Valid) (hs : M.Simple)
    (ht : M.Tri) : Triangulation where
  toRootedMap := realizeMap M h
  perimeter_pos := by
    rw [← carrier_perim, carrier_realizeMap]
    change 0 < Nat.card {d // M.IsExt d}
    exact Nat.card_pos_iff.mpr ⟨⟨⟨M.edge M.root, M.isExt_edge_root⟩⟩, inferInstance⟩
  simple := by
    let : Finite (realizeMap M h).Dart := ‹Finite D›
    exact (carrier_simple _).mp (by rwa [carrier_realizeMap])
  triangle := (carrier_tri _).mp (by rwa [carrier_realizeMap])
  planar r := by
    let T := realizeMap M h
    let : Finite T.Dart := ‹Finite D›
    refine ⟨T, ⟨‹Finite T.Dart›, ?_⟩, Counting.agreeUpTo_self T r⟩
    have he := dart_card T
    have hg := h.2.2.2
    change 2 * (Nat.card T.Vertex + Nat.card T.Face) = Nat.card T.Dart + 4 at hg
    omega

/-- The carrier dictionary preserves and reflects rooted isomorphism. -/
theorem carrier_iso (T U : Triangulation) :
    AIso (carrier T.toRootedMap) (carrier U.toRootedMap) ↔ T.Iso U := by
  constructor
  · rintro ⟨f, he, hv, hr⟩
    exact ⟨f, hr, fun d => ⟨he d, hv d⟩⟩
  · rintro ⟨f, hr, h⟩
    exact ⟨f, fun d => (h d).1, fun d => (h d).2, hr⟩

end RootStep
end PlanarMapsGrowthFragmentations
