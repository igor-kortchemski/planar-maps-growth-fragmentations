/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingBasic

/-!
# The inside of a hole is its region

`IsRegions.inside_eq`: the faces reached from a hole without crossing it are those of its region.
`Encloses` collects the properties of one hole which are needed to study its filling.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap} {h : WithHoles T} {R : List T.Dart → Set T.Face} {c : List T.Dart}

/-- A property preserved by a permutation and by its inverse is constant on the cycles. -/
theorem sameCycle_induction {D : Type*} {f : Equiv.Perm D} {P : D → Prop}
    (h : ∀ x, P x → P (f x)) (h' : ∀ x, P x → P (f.symm x)) {x y : D} (hxy : f.SameCycle x y)
    (hx : P x) : P y := by
  obtain ⟨i, rfl⟩ := hxy
  induction i using Int.induction_on with
  | zero => exact hx
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact h _ ih
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact h' _ ih

/-- The inside of a cycle is reached from its left faces. -/
theorem leftFace_mem_inside {d : T.Dart} (hd : d ∈ c) (he : T.edge d ∉ c) :
    T.leftFace d ∈ T.inside c := ⟨d, hd, he, .refl⟩

/-- The inside of a cycle can only be left through the cycle. -/
theorem leftFace_edge_mem_inside {d : T.Dart} (h : T.leftFace d ∈ T.inside c) (hd : d ∉ c)
    (he : T.edge d ∉ c) : T.leftFace (T.edge d) ∈ T.inside c := by
  obtain ⟨a, ha, ha', hr⟩ := h
  exact ⟨a, ha, ha', hr.tail ⟨d, rfl, rfl, hd, he⟩⟩

/-- The faces inside a hole of a state with regions are exactly the faces of its region. -/
theorem IsRegions.inside_eq (hr : IsRegions h R) (hext : T.externalFace ∈ h.faces)
    (hc : c ∈ h.holes) : T.inside c = R c := by
  have hsub : T.inside c ⊆ R c := by
    rintro F ⟨d, hd, hd', hF⟩
    induction hF with
    | refl => exact ((hr.bound c hc d).mpr ⟨hd, hd'⟩).1
    | tail _ hstep ih =>
      obtain ⟨e, rfl, rfl, he, -⟩ := hstep
      by_contra hn
      exact he ((hr.bound c hc e).mp ⟨ih, hn⟩).1
  refine hsub.antisymm fun F hF => ?_
  by_contra hn
  -- Otherwise the rest of the region would be the whole map.
  have hall : ∀ d : T.Dart, T.leftFace d ∈ R c ∧ T.leftFace d ∉ T.inside c := by
    obtain ⟨a, rfl⟩ : ∃ a, T.leftFace a = F := by
      obtain ⟨a⟩ := F
      exact ⟨a, rfl⟩
    refine dart_induction ⟨hF, hn⟩ ?_ ?_
    · rintro d ⟨hd, hd'⟩
      have hne : R c ≠ ∅ := fun he => by simp [he] at hd
      have hdc : d ∉ c := fun hm => by
        by_cases he : T.edge d ∈ c
        · exact hne (hr.trivial c hc d hm he)
        · exact hd' (leftFace_mem_inside hm he)
      have hec : T.edge d ∉ c := fun hm => by
        have := (hr.bound c hc (T.edge d)).mpr ⟨hm, by rwa [T.edge_edge]⟩
        rw [T.edge_edge] at this
        exact this.2 hd
      refine ⟨?_, fun hi => hd' ?_⟩
      · by_contra he
        exact hdc ((hr.bound c hc d).mp ⟨hd, he⟩).1
      · simpa only [T.edge_edge] using
          leftFace_edge_mem_inside hi hec (by rwa [T.edge_edge])
    · intro d hd
      rwa [leftFace_face]
  exact (hr.cover _).mpr ⟨c, hc, (hall (T.edge T.root)).1⟩ hext

/-- The cycle `c` is simple and separates the faces inside it, which are all inner faces, from the
others. A cycle with both sides of an edge has no face inside it. -/
structure Encloses (T : RootedMap) (c : List T.Dart) : Prop where
  simple : SimpleCycle c
  external : T.externalFace ∉ T.inside c
  bound : ∀ d, (T.leftFace d ∈ T.inside c ∧ T.leftFace (T.edge d) ∉ T.inside c) ↔
    (d ∈ c ∧ T.edge d ∉ c)
  trivial : ∀ d ∈ c, T.edge d ∈ c → T.inside c = ∅

/-- The holes of a state with regions are enclosing cycles. -/
theorem IsRegions.encloses (hr : IsRegions h R) (hext : T.externalFace ∈ h.faces)
    (hc : c ∈ h.holes) : Encloses T c := by
  have he := hr.inside_eq hext hc
  refine ⟨hr.simple c hc, ?_, ?_, ?_⟩
  · rw [he]
    exact fun hm => (hr.cover _).mpr ⟨c, hc, hm⟩ hext
  · rw [he]
    exact hr.bound c hc
  · rw [he]
    exact hr.trivial c hc

namespace Encloses

/-- A dart with its left face inside the cycle is not the opposite of a dart of the cycle. -/
theorem edge_notMem (hc : Encloses T c) {d : T.Dart} (hd : T.leftFace d ∈ T.inside c) :
    T.edge d ∉ c := by
  intro he
  by_cases hm : d ∈ c
  · rw [hc.trivial d hm he] at hd
    exact hd
  · have := (hc.bound (T.edge d)).mpr ⟨he, by rwa [T.edge_edge]⟩
    rw [T.edge_edge] at this
    exact this.2 hd

/-- Crossing an edge from the inside, one stays inside or crosses the cycle. -/
theorem edge_inside_or_mem (hc : Encloses T c) {d : T.Dart} (hd : T.leftFace d ∈ T.inside c) :
    T.leftFace (T.edge d) ∈ T.inside c ∨ d ∈ c := by
  by_cases h : T.leftFace (T.edge d) ∈ T.inside c
  · exact Or.inl h
  · exact Or.inr ((hc.bound d).mp ⟨hd, h⟩).1

end Encloses

end PeelingD2
end PlanarMapsGrowthFragmentations
