/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepCarrier
public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# Recognizing fillings from dart embeddings
-/

@[expose] public section

open Set PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2

/-- An injective embedding realizes a filling if it carries the contour to the hole, preserves
edge reversal, and preserves the face permutation on internal faces. -/
theorem isFilling_of_embedding {T : RootedMap} [Finite T.Dart] {t : Triangulation}
    [Finite t.Dart] {c : List T.Dart} {g : t.Dart → T.Dart} (hg : Function.Injective g)
    (hc : t.boundary.map g = c) (he : ∀ d, g (t.edge d) = T.edge (g d))
    (hf : ∀ d, t.leftFace d ≠ t.externalFace → g (t.face d) = T.face (g d)) :
    T.IsFilling c t := by
  let I (d : t.Dart) : Prop := t.leftFace d ≠ t.externalFace
  let J (d : T.Dart) : Prop := ∃ x, I x ∧ g x = d
  let K (d : T.Dart) : Prop := T.leftFace d ∈ T.inside c
  have hb (d : t.Dart) : g d ∈ c ↔ t.leftFace (t.edge d) = t.externalFace := by
    rw [← hc, ← boundary_mem t.perimeter_pos d]
    exact ⟨fun h => by
      obtain ⟨x, hx, hxd⟩ := List.mem_map.mp h
      rwa [hg hxd] at hx, List.mem_map_of_mem⟩
  have hJ_face (d : T.Dart) (hd : J d) : J (T.face d) := by
    obtain ⟨x, hx, rfl⟩ := hd
    exact ⟨t.face x, by simpa only [I, leftFace_face] using hx, hf x hx⟩
  have hJ_cycle {d e : T.Dart} (hd : J d) (hde : T.leftFace d = T.leftFace e) : J e :=
    closed_sameCycle hJ_face hd (Quotient.exact hde)
  have hJ_edge {d : T.Dart} (hd : J d) (hc' : d ∉ c) : J (T.edge d) := by
    obtain ⟨x, _, rfl⟩ := hd
    exact ⟨t.edge x, fun h => hc' ((hb x).mpr h), he x⟩
  have hKJ (d : T.Dart) (hd : K d) : J d := by
    obtain ⟨e, hce, hne, hreach⟩ := hd
    have hstart : J e := by
      rw [← hc] at hce
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hce
      refine ⟨x, fun hx => hne ?_, rfl⟩
      rw [← he]
      exact (hb _).mpr (by rwa [t.edge_edge])
    have hfaces (F : T.Face) :
        Relation.ReflTransGen
          (fun F G => ∃ a, T.leftFace a = F ∧ T.leftFace (T.edge a) = G ∧
            a ∉ c ∧ T.edge a ∉ c) (T.leftFace e) F →
          ∀ a, T.leftFace a = F → J a := by
      intro h
      induction h with
      | refl => exact fun a ha => hJ_cycle hstart ha.symm
      | tail _ hstep ih =>
        obtain ⟨a, ha, hb', hca, _⟩ := hstep
        exact fun b hbb => hJ_cycle (hJ_edge (ih a ha) hca) (hb'.trans hbb.symm)
    exact hfaces _ hreach d rfl
  have hK_cross {d : T.Dart} (hd : K d) (h₁ : d ∉ c) (h₂ : T.edge d ∉ c) :
      K (T.edge d) := by
    obtain ⟨a, ha, ha', h⟩ := hd
    exact ⟨a, ha, ha', h.tail ⟨d, rfl, rfl, h₁, h₂⟩⟩
  have hP_edge (d : t.Dart) (hd : I d → K (g d)) : I (t.edge d) → K (g (t.edge d)) := by
    intro hed
    by_cases h : I d
    · rw [he]
      exact hK_cross (hd h) (fun h => hed ((hb _).mp h)) (by
        rw [← he]
        exact fun h' => h (by simpa only [t.edge_edge] using (hb _).mp h'))
    · have hcontour : g (t.edge d) ∈ c := (hb _).mpr (by
        rw [t.edge_edge]
        exact not_ne_iff.mp h)
      have hop : T.edge (g (t.edge d)) ∉ c := by
        rw [← he, t.edge_edge]
        exact fun h' => hed ((hb _).mp h')
      exact ⟨_, hcontour, hop, .refl⟩
  have hP_face (d : t.Dart) (hd : I d → K (g d)) : I (t.face d) → K (g (t.face d)) := by
    intro h
    have hn : I d := by simpa only [I, leftFace_face] using h
    rw [hf d hn]
    change T.leftFace (T.face (g d)) ∈ T.inside c
    rw [leftFace_face]
    exact hd hn
  have hP : ∀ d, I d → K (g d) := by
    let P (d : t.Dart) := I d → K (g d)
    have hclosed : Closed t.edge t.vertex P := by
      intro d hd
      refine ⟨hP_edge d hd, ?_⟩
      have h := hP_face (t.edge d) (hP_edge d hd)
      change P (t.face (t.edge d)) at h
      simpa only [RootedMap.face, Equiv.trans_apply, t.edge_edge] using h
    exact (rc_iff _ _).mp (carrier_connected t.toRootedMap) P hclosed (t.edge t.root)
      (fun h => (h rfl).elim)
  refine ⟨g, hc, ⟨hP, hg.injOn, ?_⟩, fun d hd => ⟨hf d hd, fun _ => he d⟩⟩
  exact fun d hd => hKJ d hd

end RootStep
end PlanarMapsGrowthFragmentations
