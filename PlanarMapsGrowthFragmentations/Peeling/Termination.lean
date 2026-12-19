/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.WellFounded
public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# Termination from the trivial-hole criterion

Each genuine peel reveals a fresh face or closes a trivial hole. The lexicographic measure
counts unrevealed faces first and then holes.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T₀ : Triangulation}

/-- A finite triangulation has finite stop time if peeling an already revealed dart closes its
hole. The algorithm may also stop early by returning `none`. -/
theorem stopTime_lt_top_of_trivial [Finite T₀.Dart] (A : PeelingAlgorithm)
    (htrivial : ∀ {h : WithHoles T₀.toRootedMap}, h.Reachable → ∀ c ∈ h.holes,
      ∀ d ∈ c, d ∈ h.sides → WithHoles.after d c = [T₀.edge d]) :
    A.stopTime T₀ < ⊤ := by
  let _ : Finite T₀.toRootedMap.Face := Finite.of_surjective T₀.leftFace (by
    rintro ⟨d⟩
    exact ⟨d, rfl⟩)
  let rank (h : WithHoles T₀.toRootedMap) :=
    (h.facesᶜ.ncard, h.holes.length)
  let measure (n : ℕ) := rank (A.explore T₀ n)
  have wf : WellFounded (Prod.Lex Nat.lt Nat.lt) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  have he : ∃ n, A.next T₀ (A.explore T₀ n) = none := by
    obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := wf.has_min (Set.range measure) (Set.range_nonempty _)
    refine ⟨n, ?_⟩
    cases hn : A.next T₀ (A.explore T₀ n) with
    | none => rfl
    | some d =>
      exfalso
      apply hmin (measure (n + 1)) (Set.mem_range_self _)
      let h := A.explore T₀ n
      change A.next T₀ h = _ at hn
      have hh : h.Reachable := explore_reachable A _ _
      obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ hn
      have hm : A.explore T₀ (n + 1) = h.peel d := by
        rw [PeelingAlgorithm.explore]
        change (match A.next T₀ h with
          | some e => h.peel e
          | none => h) = h.peel d
        rw [hn]
      change Prod.Lex Nat.lt Nat.lt (rank (A.explore T₀ (n + 1))) (rank h)
      rw [hm]
      by_cases hs : d ∈ h.sides
      · have hf : (h.peel d).faces = h.faces := Set.insert_eq_of_mem hs
        have hholes : (h.peel d).holes = h.holes.filter (fun q => decide (d ∉ q)) := by
          change h.holes.flatMap _ = _
          have hr (q : List T₀.Dart) (hq : q ∈ h.holes) :
              (if d ∈ q then WithHoles.peelHole d (WithHoles.after d q) else [q]) =
                if d ∈ q then [] else [q] := by
            by_cases hdq : d ∈ q
            · simp [hdq, WithHoles.peelHole, htrivial hh q hq d hdq hs]
            · simp [hdq]
          rw [List.flatMap_congr hr]
          induction h.holes with
          | nil => rfl
          | cons q qs ih =>
            by_cases hdq : d ∈ q <;> simp [hdq, ih]
        unfold rank
        rw [hf]
        apply Prod.Lex.right
        change (h.peel d).holes.length < h.holes.length
        rw [hholes, List.length_filter_lt_length_iff_exists]
        exact ⟨c, hc, by simp [hd]⟩
      · apply Prod.Lex.left
        change (insert (T₀.leftFace d) h.faces)ᶜ.ncard < h.facesᶜ.ncard
        have hcompl : (insert (T₀.leftFace d) h.faces)ᶜ =
            h.facesᶜ \ {T₀.leftFace d} := by
          ext x
          simp [and_comm]
        rw [hcompl]
        exact Set.ncard_sdiff_singleton_lt_of_mem hs
  simp [PeelingAlgorithm.stopTime, firstTime, he]

/-- At the stopping time, an algorithm that peels whenever possible has revealed every face. -/
theorem faces_at_stop_of_continue (A : PeelingAlgorithm)
    (hstop : A.stopTime T₀ < ⊤)
    (hcontinue : ∀ n, A.next T₀ (A.explore T₀ n) = none → (A.explore T₀ n).holes = []) :
    (A.exploreAt T₀ (A.stopTime T₀)).holes = [] ∧
      (A.exploreAt T₀ (A.stopTime T₀)).faces = Set.univ := by
  have he : ∃ n, A.next T₀ (A.explore T₀ n) = none := by
    by_contra hn
    simp [PeelingAlgorithm.stopTime, firstTime, hn] at hstop
  let n := @Nat.find _ (fun _ => Classical.propDecidable _) he
  have hn : A.next T₀ (A.explore T₀ n) = none :=
    @Nat.find_spec _ (fun _ => Classical.propDecidable _) he
  have ht : A.stopTime T₀ = (n : WithTop ℕ) := by
    unfold PeelingAlgorithm.stopTime firstTime
    rw [dite_eq_left he]
  rw [ht, PeelingAlgorithm.exploreAt]
  have hh := hcontinue _ hn
  exact ⟨hh, (valid_of_reachable (explore_reachable A _ _)).faces_eq_univ_of_no_holes hh⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
