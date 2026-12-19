/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepCarrier
public import PlanarMapsGrowthFragmentations.Peeling.RigidityCore
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Closing the initial hole
-/

@[expose] public section

open Set Equiv.Perm PercolationLooptrees.Peeling
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
open PeelingD2 BoltzmannProbability
namespace RootStep

def singleCarrier : AMap Bool := ⟨Equiv.swap true false, 1, true⟩

private theorem singleCarrier_ext (d : Bool) : singleCarrier.IsExt d :=
  bool_sameCycle _ _

private theorem singleCarrier_valid : singleCarrier.Valid := by
  refine ⟨fun d => ?_, fun d => ?_, ?_, ?_⟩
  · cases d <;> decide
  · cases d <;> decide
  · apply (rc_iff _ _).mpr
    intro P hP x hx y
    cases x <;> cases y
    · exact hx
    · exact (hP _ hx).1
    · exact (hP _ hx).1
    · exact hx
  · change 2 * (Nat.card (BGW.RandomMaps.OrbitClass (1 : Equiv.Perm Bool)) +
      Nat.card (BGW.RandomMaps.OrbitClass (Equiv.swap true false))) = Nat.card Bool + 4
    rw [card_orbit_one_bool, card_orbit_swap_bool]
    simp

/-- The trivial digon, consisting of a single edge with its two orientations. -/
def singleEdge : Triangulation :=
  realize singleCarrier (by exact singleCarrier_valid)
    ((AMap.simple_iff _).mpr fun _ _ _ _ h => sameCycle_one.mp h)
    (by exact (AMap.tri_iff _).mpr fun d hd => (hd (singleCarrier_ext d)).elim)

theorem singleEdge_perimeter : singleEdge.perimeter = 2 := by
  rw [← carrier_perim]
  change Nat.card {d // singleCarrier.IsExt d} = 2
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv singleCarrier_ext)]
  simp

theorem singleEdge_innerVertices : singleEdge.innerVertices = 0 := by
  rw [← carrier_inner]
  change singleCarrier.inner = 0
  refine Nat.card_eq_zero.mpr (Or.inl ?_)
  refine ⟨?_⟩
  rintro ⟨v, hv⟩
  induction v using Quotient.inductionOn with
  | _ d => exact hv d rfl (singleCarrier_ext d)

/-- At any boundary dart, closing is equivalent to having the exterior on its left too. -/
theorem event_close_iff_external (T : Triangulation) {d : T.Dart} (hd : d ∈ T.boundary) :
    event d (WithHoles.after d T.boundary) = .close ↔
      T.leftFace d = T.externalFace := by
  have he : event d (WithHoles.after d T.boundary) = .close ↔
      WithHoles.after d T.boundary = [T.edge d] := by
    unfold event
    split
    · simp_all
    · split <;> simp_all
  have hop := (boundary_mem T.perimeter_pos) (T.edge d)
  rw [T.edge_edge] at hop
  rw [he, ← hop]
  exact ⟨fun h => (mem_cons_after_iff hd).mp (by simp [h]),
    (simpleCycle_boundary T).after_eq_opposite hd⟩

/-- A boundary edge with the exterior on both sides forces the entire map to be a single edge. -/
theorem iso_singleEdge_of_external (T : Triangulation) {d : T.Dart}
    (hd : T.leftFace d = T.externalFace) (he : T.leftFace (T.edge d) = T.externalFace) :
    T.Iso singleEdge := by
  have hdv : T.vertex d = d := by
    have hh := (leftFace_face (T.edge d)).trans he
    change T.leftFace (T.vertex (T.edge (T.edge d))) = T.externalFace at hh
    rw [T.edge_edge] at hh
    exact T.simple hh hd (Quotient.sound (sc_step _ _).symm)
  have hev : T.vertex (T.edge d) = T.edge d :=
    T.simple ((leftFace_face d).trans hd) he (Quotient.sound (sc_step _ _).symm)
  let P (x : T.Dart) : Prop := x = d ∨ x = T.edge d
  have hs : ∀ f ∈ Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart)),
      ∀ x, P x ↔ P (f x) := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · intro x
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (T.edge_edge _)
        · rintro (hh | hh)
          · right
            rw [← hh, T.edge_edge]
          · left
            exact T.edge.injective hh
      · obtain rfl := Set.mem_singleton_iff.mp hf
        intro x
        change (x = d ∨ x = T.edge d) ↔ (T.vertex x = d ∨ T.vertex x = T.edge d)
        exact or_congr
          (T.vertex.apply_eq_iff_eq.symm.trans (by rw [hdv]))
          (T.vertex.apply_eq_iff_eq.symm.trans (by rw [hev]))
    | one => exact fun _ => Iff.rfl
    | mul f g _ _ hf hg => exact fun x => (hg x).trans (hf (g x))
    | inv f _ ih =>
      intro x
      exact (by simpa using (ih (f⁻¹ x)).symm)
  obtain ⟨f, hf, hfd⟩ := T.connected d
  have hr : P T.root := (hs f hf _).mpr (by rw [hfd]; exact Or.inl rfl)
  have hall (x : T.Dart) : P x := by
    obtain ⟨g, hg, rfl⟩ := T.connected x
    exact (hs g hg _).mp hr
  have hroot (x : T.Dart) : x = T.root ∨ x = T.edge T.root := by
    rcases hr with h | h <;> rcases hall x with hx | hx
    · exact Or.inl (hx.trans h.symm)
    · exact Or.inr (by rwa [h])
    · exact Or.inr (by rw [h, T.edge_edge, hx])
    · exact Or.inl (hx.trans h.symm)
  classical
  let e : Bool ≃ T.Dart := Equiv.ofBijective (fun b => if b then T.root else T.edge T.root) (by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact (T.edge_ne T.root hab).elim
      · exact (T.edge_ne T.root hab.symm).elim
      · rfl
    · intro x
      rcases hroot x with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  have hIso : singleEdge.Iso T := by
    refine ⟨e, rfl, fun b => ⟨?_, ?_⟩⟩
    · cases b
      · change T.root = T.edge (T.edge T.root)
        exact (T.edge_edge _).symm
      · rfl
    · change e b = T.vertex (e b)
      rcases hall (e b) with h | h
      · rw [h, hdv]
      · rw [h, hev]
  exact Triangulation.isoSetoid.iseqv.symm hIso

/-- The closing event at a boundary index in the initial contour of a polygon. -/
def closeEvent (q k : ℕ) : Set Triangulation :=
  {T | T.perimeter = q ∧ ∃ d : T.Dart, T.boundary[k]? = some d ∧
    event d (WithHoles.after d T.boundary) = .close}

/-- The closing event is empty away from perimeter two, and otherwise is one rooted class. -/
theorem closeEvent_eq (q k : ℕ) (hk : k < q) :
    closeEvent q k = if q = 2 then isoClass singleEdge else ∅ := by
  classical
  have forward (T : Triangulation) (h : T ∈ closeEvent q k) :
      singleEdge.Iso T ∧ q = 2 := by
    obtain ⟨hp, d, hidx, hc⟩ := h
    have hd : d ∈ T.boundary := List.mem_iff_getElem?.mpr ⟨k, hidx⟩
    have h := iso_singleEdge_of_external T ((event_close_iff_external T hd).mp hc)
      ((boundary_mem T.perimeter_pos d).mp hd)
    obtain ⟨e⟩ := Counting.iso_mapIso h
    exact ⟨Triangulation.isoSetoid.iseqv.symm h, hp.symm.trans
      (e.perimeter.trans singleEdge_perimeter)⟩
  split_ifs with hq
  · ext T
    refine ⟨fun h => (forward T h).1, fun h => ?_⟩
    obtain ⟨e⟩ := Counting.iso_mapIso h
    have hp : T.perimeter = q := e.perimeter.symm.trans (singleEdge_perimeter.trans hq.symm)
    have hlen : k < T.boundary.length := by simpa [RootedMap.boundary, hp] using hk
    let d := T.boundary[k]
    refine ⟨hp, d, List.getElem?_eq_getElem hlen, (event_close_iff_external T ?_).mpr ?_⟩
    · exact List.getElem_mem hlen
    · obtain ⟨b, hb⟩ := e.darts.surjective d
      rw [← hb]
      exact (e.external_iff b).mp ((carrier_external _ b).mp (singleCarrier_ext b))
  · exact Set.eq_empty_iff_forall_notMem.mpr fun T h => hq (forward T h).2

/-- The Boltzmann probability of closing is the mass of the trivial digon. -/
theorem boltzmann_close (q k : ℕ) (hk : k < q) :
    boltzmann q (closeEvent q k) = if q = 2 then ENNReal.ofReal bClose else 0 := by
  rw [closeEvent_eq q k hk]
  split_ifs with hq
  · subst q
    have hfin : Finite singleEdge.Dart := by
      change Finite Bool
      infer_instance
    rw [boltzmann_isoClass _ _ hfin, singleEdge_perimeter, singleEdge_innerVertices]
    simp [bClose]
  · exact MeasureTheory.measure_empty

end RootStep
end PlanarMapsGrowthFragmentations
