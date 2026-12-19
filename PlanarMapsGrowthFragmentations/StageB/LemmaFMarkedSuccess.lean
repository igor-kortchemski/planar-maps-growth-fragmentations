/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFSideFillPolicy

/-!
# Certifying success on a marked trial history
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- The filling extension stopped with exposed paths to enough nearby vertices. -/
def fillingTrialSuccess (limits : TrialLimits) (index radius : ℕ) : Set Triangulation :=
  {T | ∃ d : T.Dart, T.boundary[index]? = some d ∧
    ∃ k, let P := fillingTrialPolicy limits index
      P.selected (P.run T k).1 (P.run T k).2 = none ∧
      limits.scale ^ 4 < {v ∈ (P.run T k).1.vertices |
        ∃ j ≤ radius, RevealedPath (P.run T k).1 (T.origin d) j v}.ncard}

/-- On every finite realized marked history, the concrete filling extension
certifies success with probability bounded below by the side-filling constant. -/
theorem boltzmann_marked_filling_success :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ (limits : TrialLimits), 3 ≤ limits.barrier → 1 ≤ limits.scale →
      ∀ (T : Triangulation) [Finite T.Dart] (i : Fin T.perimeter) (n side radius : ℕ),
      let P := twoPhasePolicy limits (i : ℕ)
      (∀ j < n + 1, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
      (P.run T (n + 1)).2.stage = .marked side →
      (P.run T n).2.contour.depth + 1 + ⌈A * (limits.scale : ℝ)⌉₊ ≤ radius →
      let S := {U : Triangulation | P.SameHistory T U (n + 1)}
      boltzmann T.perimeter S * ENNReal.ofReal δ ≤
        boltzmann T.perimeter (S ∩ fillingTrialSuccess limits i radius) := by
  obtain ⟨A, δ, hA, hδ, hgood⟩ := boltzmann_good_side_on_history
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro limits hbar hs T _ i n side radius P hsteps hmark hrad S
  let root : T.Dart := T.boundary[i.val]'(by simpa only [length_boundary] using i.isLt)
  have hi : T.boundary[i.val]? = some root := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  obtain ⟨c, hc, hlo, hhi, _⟩ :=
    twoPhasePolicy_marked_certificate limits hbar hi (hsteps n (Nat.lt_succ_self _)) hmark
  have hc' : (P.run T (n + 1)).1.holes[side]? = some c := hc
  obtain ⟨hside, hc''⟩ := List.getElem?_eq_some_iff.mp hc'
  let j : Fin (P.run T (n + 1)).1.holes.length := ⟨side, hside⟩
  let p := (P.run T (n + 1)).1.holes[j].length
  have hp : p = c.length := congrArg List.length hc''
  have hlow : limits.scale ^ 2 ≤ p := hp.symm ▸ hlo
  have hhigh : p ≤ 3 * limits.scale ^ 2 := hp.symm ▸ hhi
  have hmass := hgood P T (n + 1) hsteps j hs hlow hhigh
  refine hmass.trans (measure_mono_ae ?_)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU h
  obtain ⟨hUhis, q, t, hq, ht, hF⟩ := h
  let := hU.1
  let _ : Finite U.Vertex := Quotient.finite _
  have huSteps (k : ℕ) (hk : k < n + 1) :
      (P.selected (P.run U k).1 (P.run U k).2).isSome := by
    rw [P.sameHistory_selected hsteps hUhis k hk.le]
    exact hsteps k hk
  have hUmark : (P.run U (n + 1)).2.stage = .marked side := by
    rw [← P.memory_eq_of_sameHistory hsteps hUhis]
    exact hmark
  have hradU : (P.run U n).2.contour.depth + 1 + ⌈A * (limits.scale : ℝ)⌉₊ ≤ radius := by
    have hm := P.memory_eq_of_sameHistory
      (fun k hk => hsteps k (hk.trans (Nat.lt_succ_self _)))
      (fun k hk => hUhis k (hk.trans (Nat.le_succ _)))
    rwa [← hm]
  let d : U.Dart := U.boundary[i.val]'(by
    rw [length_boundary, hU.2]
    exact i.isLt)
  have hid : U.boundary[i.val]? = some d := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  obtain ⟨q', hq', _, _, hb⟩ :=
    twoPhasePolicy_marked_certificate limits hbar hid (huSteps n (Nat.lt_succ_self _)) hUmark
  have he : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst q'
  have htF : Finite t.Dart := ht.1
  let := htF
  let _ : Finite t.Vertex := Quotient.finite _
  have hh (v : t.Vertex) : t.height v ≤ ⌈A * (limits.scale : ℝ)⌉₊ := by
    have h₁ : t.height v ≤ ⨆ x, t.height x := Finite.le_ciSup_of_le v le_rfl
    have h₂ : (↑(⨆ x, t.height x) : ℝ) ≤ ⌈A * (limits.scale : ℝ)⌉₊ :=
      ht.2.2.2.le.trans (Nat.le_ceil _)
    exact h₁.trans (by exact_mod_cast h₂)
  obtain ⟨k, hk, hcount⟩ := fillingTrialPolicy_certifies_side limits i U huSteps hUmark hq hF
    ht.2.2.1 hh (fun a ha => hb _ (List.mem_map_of_mem ha))
  refine ⟨hUhis, d, hid, n + 1 + k, hk, hcount.trans_le ?_⟩
  apply Set.ncard_le_ncard
  · intro v hv
    obtain ⟨hv, j, hj, hj'⟩ := hv
    exact ⟨hv, j, hj.trans hradU, hj'⟩
  · exact Set.toFinite _

end LemmaF
end PlanarMapsGrowthFragmentations
