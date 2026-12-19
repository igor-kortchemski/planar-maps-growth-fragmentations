/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlan

/-!
# Transporting finite stateful peeling plans
-/

@[expose] public section

open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling
namespace Policy

open PeelingD2 Proposition3Finite

variable {σ τ : Type*} {P : Policy σ} {Q : Policy τ}

/-- Refining the memory of a policy preserves its finite positive plans whenever
the refinement preserves the choices and updates along those plans. -/
theorem Plan.transport {R : σ → τ → Prop} {s : σ} {t : τ} {q : List ℕ}
    {es : List Event} {w : ℝ≥0∞} (h : P.Plan s q es w) (hR : R s t)
    (hstep : ∀ a b q pos e, R a b → P.choose a q = some pos →
      Q.choose b q = some pos ∧ R (P.update a q pos e) (Q.update b q pos e)) :
    Q.Plan t q es w := by
  induction h generalizing t with
  | nil => exact .nil _ _
  | cons hchoose hper hoff hE hw ht ih =>
    obtain ⟨hb, hr⟩ := hstep _ _ _ _ _ hR hchoose
    exact .cons hb hper hoff hE hw (ih hr)

/-- The state and ordered perimeters after applying an ordered word to a
configuration. Validity of the word is accounted for separately by a plan. -/
def replayConfig (P : Policy σ) : σ → List ℕ → List Event → σ × List ℕ
  | s, q, [] => (s, q)
  | s, q, e :: es =>
    match P.choose s q with
    | none => (s, q)
    | some pos =>
      let p := q[pos.1]?.getD 0
      replayConfig P (P.update s q pos e) (replaceAt q pos.1 p e) es

/-- Two related memories produce related endpoint configurations on a common plan. -/
theorem Plan.replay_transport {R : σ → τ → Prop} {s : σ} {t : τ} {q : List ℕ}
    {es : List Event} {w : ℝ≥0∞} (h : P.Plan s q es w) (hR : R s t)
    (hstep : ∀ a b q pos e, R a b → P.choose a q = some pos →
      Q.choose b q = some pos ∧ R (P.update a q pos e) (Q.update b q pos e)) :
    R (P.replayConfig s q es).1 (Q.replayConfig t q es).1 ∧
      (P.replayConfig s q es).2 = (Q.replayConfig t q es).2 := by
  induction h generalizing t with
  | nil => exact ⟨hR, rfl⟩
  | cons hchoose hper hoff hE hw ht ih =>
    obtain ⟨hb, hr⟩ := hstep _ _ _ _ _ hR hchoose
    simpa only [replayConfig, hchoose, hb, hper, Option.getD_some] using ih hr

/-- Observing a positive plan realizes its replayed endpoint configuration. -/
theorem Plan.replay_realized {s : σ} {q : List ℕ} {es : List Event} {w : ℝ≥0∞}
    (h : P.Plan s q es w) {T : Triangulation} {n : ℕ}
    (hs : (P.run T n).2 = s) (hq : (P.run T n).1.holes.map List.length = q)
    (hobs : P.observes T n es) :
    ((P.run T (n + es.length)).2, (P.run T (n + es.length)).1.holes.map List.length) =
      P.replayConfig s q es := by
  induction h generalizing n with
  | nil => exact Prod.ext hs hq
  | @cons s q pos p e es w hchoose hper hoff hE hw ht ih =>
    have hc := P.run_config_succ (hs.symm ▸ hq.symm ▸ hchoose) (hq.symm ▸ hper) hoff hobs.1
    rw [hs, hq] at hc
    rw [List.length_cons, show n + (es.length + 1) = n + 1 + es.length by omega]
    simpa only [replayConfig, hchoose, hper, Option.getD_some] using ih hc.1 hc.2 hobs.2

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
