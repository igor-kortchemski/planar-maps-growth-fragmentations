/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Potential
public import PlanarMapsGrowthFragmentations.Peeling.RegionsExistStep

/-!
# The region of a hole from its flow

A set of faces `S` is the region of a simple cycle `q` as soon as the flow along `q` is the
difference of the indicator function of `S` across each edge. Such a set exists for each hole of a
state whose revealed sides are connected (`exists_region_of_hole`): the potential of the hole is
zero at the revealed faces, hence takes its values in `{0, 1}`.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap} {q : List T.Dart} {S : Set T.Face}

/-- The indicator of a proposition, with rational values. -/
noncomputable def indQ (P : Prop) : ℚ := if P then 1 else 0

theorem indQ_of {P : Prop} (h : P) : indQ P = 1 := ite_eq_left h

theorem indQ_of_not {P : Prop} (h : ¬P) : indQ P = 0 := ite_eq_right h

theorem chainFlow_eq_indQ (q : List T.Dart) (x : T.Dart) :
    chainFlow q x = indQ (x ∈ q) - indQ (T.edge x ∈ q) := by
  by_cases h₁ : x ∈ q <;> by_cases h₂ : T.edge x ∈ q <;> simp [chainFlow, indQ, h₁, h₂]

theorem indQ_sub_eq_one_iff {P Q : Prop} : indQ P - indQ Q = 1 ↔ P ∧ ¬Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> norm_num [indQ, hP, hQ]

theorem chainFlow_eq_one_iff {x : T.Dart} : chainFlow q x = 1 ↔ x ∈ q ∧ T.edge x ∉ q := by
  rw [chainFlow_eq_indQ, indQ_sub_eq_one_iff]

/-- The flow along `q` is the difference of the indicator function of `S` across each edge. -/
def FlowOf (q : List T.Dart) (S : Set T.Face) : Prop :=
  ∀ x, chainFlow q x = indQ (T.leftFace x ∈ S) - indQ (T.leftFace (T.edge x) ∈ S)

/-- The darts of `q` bound `S`. -/
theorem FlowOf.bound (hS : FlowOf q S) (x : T.Dart) :
    (T.leftFace x ∈ S ∧ T.leftFace (T.edge x) ∉ S) ↔ (x ∈ q ∧ T.edge x ∉ q) := by
  rw [← chainFlow_eq_one_iff, hS x, indQ_sub_eq_one_iff]

/-- Conversely a set bounded by `q` gives the flow along `q`. -/
theorem flowOf_of_bound (hb : ∀ x, (T.leftFace x ∈ S ∧ T.leftFace (T.edge x) ∉ S) ↔
    (x ∈ q ∧ T.edge x ∉ q)) : FlowOf q S := by
  intro x
  have h₁ := hb x
  have h₂ := hb (T.edge x)
  rw [T.edge_edge] at h₂
  rw [chainFlow_eq_indQ]
  by_cases p₁ : x ∈ q <;> by_cases p₂ : T.edge x ∈ q <;> by_cases p₃ : T.leftFace x ∈ S <;>
    by_cases p₄ : T.leftFace (T.edge x) ∈ S <;> simp_all [indQ]

/-- A function of the faces with no change across the edges is constant. -/
theorem eq_of_forall_leftFace_edge {α : Type*} {ψ : T.Face → α}
    (hψ : ∀ x, ψ (T.leftFace x) = ψ (T.leftFace (T.edge x))) (F G : T.Face) : ψ F = ψ G := by
  obtain ⟨x⟩ := F
  obtain ⟨y⟩ := G
  exact (K6Regions.dual_constant T {F | ψ F = ψ (T.leftFace y)}
    (fun e => by simp only [Set.mem_ofPred_eq, hψ e]) y x).mpr rfl

/-- A simple cycle with both sides of an edge has no face inside it. -/
theorem FlowOf.eq_empty (hS : FlowOf q S) (hext : T.externalFace ∉ S) (hq : SimpleCycle q)
    {e : T.Dart} (he : e ∈ q) (hee : T.edge e ∈ q) : S = ∅ := by
  have hm (x : T.Dart) : x ∈ q ↔ x = e ∨ x = T.edge e := by
    rw [← List.mem_rotate (n := q.idxOf e), K6Regions.rotate_eq_pair hq he hee]
    simp
  have hop (x : T.Dart) (hx : x ∈ q) : T.edge x ∈ q := by
    rcases (hm x).mp hx with rfl | rfl
    · exact hee
    · rwa [T.edge_edge]
  have hop' (x : T.Dart) : x ∈ q ↔ T.edge x ∈ q :=
    ⟨hop x, fun hx => by simpa only [T.edge_edge] using hop _ hx⟩
  have hψ (x : T.Dart) : indQ (T.leftFace x ∈ S) = indQ (T.leftFace (T.edge x) ∈ S) := by
    have h := hS x
    rw [chainFlow_eq_indQ, hop' x, sub_self] at h
    exact (sub_eq_zero.mp h.symm)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro F hF
  have h := eq_of_forall_leftFace_edge (ψ := fun F => indQ (F ∈ S)) hψ F T.externalFace
  simp [indQ, hF, hext] at h

/-- **The region of a hole.** If the revealed sides of `h` are connected, and if a dart of the hole
`q` whose left face is revealed has its opposite in some hole, then the flow along `q` is given by
a set of unrevealed faces. -/
theorem exists_region_of_hole {T₀ : Triangulation} {h : WithHoles T₀.toRootedMap} (hv : Valid h)
    (hconn : ∀ d ∈ h.sides, Relation.ReflTransGen (SideStep h) (T₀.edge T₀.root) d)
    {q : List T₀.Dart} (hq : q ∈ h.holes) (hs : SimpleCycle q)
    (hop : ∀ x ∈ q, x ∈ h.sides → ∃ p ∈ h.holes, T₀.edge x ∈ p) :
    ∃ S : Set T₀.Face, (∀ F ∈ h.faces, F ∉ S) ∧ FlowOf q S := by
  obtain ⟨φ₀, hφ₀⟩ := existsPotential T₀ q hs
  obtain ⟨φ, hφ, hφe⟩ : ∃ φ : T₀.Face → ℚ,
      (∀ x, chainFlow q x = φ (T₀.leftFace x) - φ (T₀.leftFace (T₀.edge x))) ∧
        φ T₀.externalFace = 0 :=
    ⟨fun F => φ₀ F - φ₀ T₀.externalFace, fun x => by rw [hφ₀ x]; ring, sub_self _⟩
  -- The potential is zero at the revealed faces.
  have hzero (x : T₀.Dart) (hx : x ∈ h.sides) : φ (T₀.leftFace x) = 0 := by
    suffices hh : x ∈ h.sides ∧ φ (T₀.leftFace x) = 0 from hh.2
    have hr := hconn x hx
    clear hx
    induction hr with
    | refl => exact ⟨hv.root_side, hφe⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hy, ih⟩ := ih
      rcases hyz with rfl | ⟨rfl, hn⟩
      · exact ⟨face_mem_sides.mpr hy, by rw [leftFace_face, ih]⟩
      · refine ⟨hv.edge_mem_of_no_hole hy hn, ?_⟩
        have hyq : y ∉ q := fun hm => by
          obtain ⟨p, hp, hm'⟩ := hop y hm hy
          exact hn p hp hm'
        have h₀ := hφ y
        rw [chainFlow_eq_indQ, indQ_of_not hyq, indQ_of_not (hn q hq), ih] at h₀
        linarith
  have hright (x : T₀.Dart) (hx : x ∈ q) : φ (T₀.leftFace (T₀.edge x)) = 0 :=
    hzero _ (hv.right_side q hq x hx)
  -- Hence it takes its values in `{0, 1}`.
  have hstep (x : T₀.Dart) : (φ (T₀.leftFace x) = 0 ∨ φ (T₀.leftFace x) = 1) ↔
      (φ (T₀.leftFace (T₀.edge x)) = 0 ∨ φ (T₀.leftFace (T₀.edge x)) = 1) := by
    have h₀ := hφ x
    rw [chainFlow_eq_indQ] at h₀
    by_cases h₁ : x ∈ q <;> by_cases h₂ : T₀.edge x ∈ q
    · rw [indQ_of h₁, indQ_of h₂] at h₀
      rw [show φ (T₀.leftFace x) = φ (T₀.leftFace (T₀.edge x)) by linarith]
    · rw [indQ_of h₁, indQ_of_not h₂, hright x h₁] at h₀
      exact ⟨fun _ => Or.inl (hright x h₁), fun _ => Or.inr (by linarith)⟩
    · have h₃ := hright _ h₂
      rw [T₀.edge_edge] at h₃
      rw [indQ_of_not h₁, indQ_of h₂, h₃] at h₀
      exact ⟨fun _ => Or.inr (by linarith), fun _ => Or.inl h₃⟩
    · rw [indQ_of_not h₁, indQ_of_not h₂] at h₀
      rw [show φ (T₀.leftFace x) = φ (T₀.leftFace (T₀.edge x)) by linarith]
  have hval (F : T₀.Face) : φ F = 0 ∨ φ F = 1 := by
    obtain ⟨x⟩ := F
    exact (K6Regions.dual_constant T₀.toRootedMap {F | φ F = 0 ∨ φ F = 1} hstep
      (T₀.edge T₀.root) x).mpr (Or.inl hφe)
  have hind (F : T₀.Face) : indQ (F ∈ {F | φ F = 1}) = φ F := by
    rcases hval F with hF | hF
    · rw [hF]
      exact indQ_of_not (by simp [hF])
    · rw [hF]
      exact indQ_of hF
  refine ⟨{F | φ F = 1}, ?_, fun x => by rw [hind, hind, hφ x]⟩
  rintro ⟨x⟩ hx hx'
  have h₀ := hzero x hx
  have h₁ : φ (T₀.leftFace x) = 1 := hx'
  rw [h₀] at h₁
  exact zero_ne_one h₁

end PeelingD2
end PlanarMapsGrowthFragmentations
