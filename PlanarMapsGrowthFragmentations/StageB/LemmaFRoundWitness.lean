/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedFilling

/-!
# Conditional exposed-volume success within a marked round
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles Counting

/-- A volume certificate obtained while the specified round is still current. -/
def roundWitness (limits : TrialLimits) (L i total remaining radius : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = L ∧ ∃ (j : ℕ) (d : T.Dart),
    let P := repeatedTrialPolicy limits i total
    T.boundary[i]? = some d ∧ (P.run T j).2.rounds = remaining ∧
    limits.scale ^ 4 < {v ∈ (P.run T j).1.vertices |
      ∃ k ≤ radius, RevealedPath (P.run T j).1 (T.origin d) k v}.ncard}

/-- The existence of a volume certificate in a round depends only on the rooted map. -/
theorem measurableSet_roundWitness (limits : TrialLimits) (L i total remaining radius : ℕ) :
    MeasurableSet (roundWitness limits L i total remaining radius) := by
  let W := roundWitness limits L i total remaining radius
  have he : W = {T | Finite T.Dart ∧ T.perimeter = L ∧ T ∈ W} := by
    ext T
    exact ⟨fun h => ⟨h.1, h.2.1, h⟩, fun h => h.2.2⟩
  change MeasurableSet W
  rw [he]
  apply measurable_finite_event L
  intro T U hIso hT
  obtain ⟨e⟩ := Counting.iso_mapIso hIso
  obtain ⟨hF, hL, j, d, hd, hr, hcount⟩ := hT
  let P := repeatedTrialPolicy limits i total
  let := hF
  let _ : Finite U.Dart := Finite.of_equiv _ e.darts
  have hU : U.perimeter = L := e.perimeter ▸ hL
  have hi : i < U.boundary.length := by
    rw [length_boundary, ← e.perimeter, ← length_boundary]
    exact (List.getElem?_eq_some_iff.mp hd).1
  let d' := U.boundary[i]
  have hd' : U.boundary[i]? = some d' := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  obtain ⟨hf, hm⟩ := P.run_iso e j
  exact ⟨inferInstance, hU, j, d', hd', (congrArg RepeatedTrialState.rounds hm) ▸ hr,
    hcount.trans_le (exposedBall_boundary_ncard_le hf
      (P.run_reachable T j) (P.run_reachable U j) hd hd')⟩

/-- In a realized mark transition the selected side has the required perimeter
and every side-boundary vertex is certified from the initial boundary root. -/
theorem repeated_mark_geometry {limits : TrialLimits} {i total n base side : ℕ}
    (hbar : 3 ≤ limits.barrier) {T : Triangulation} (hstart : limits.barrier ≤ T.perimeter)
    {d₀ : T.Dart} (hd₀ : T.boundary[i]? = some d₀)
    {t : TrialState} {pos : Position} {c : List T.Dart} {d : T.Dart}
    (hresume : let P := repeatedTrialPolicy limits i total
      ((P.run T n).2.resume limits).current = .trying t)
    (hchoose : t.choose (limits.atDepth base) = some pos)
    (hpos : atPosition ((repeatedTrialPolicy limits i total).run T n).1 pos = some (c, d))
    (hsel : let P := repeatedTrialPolicy limits i total
      P.selected (P.run T n).1 (P.run T n).2 = some (c, d))
    (hmark : (t.update (limits.atDepth base) pos (event d (after d c))).stage = .marked side) :
    let P := repeatedTrialPolicy limits i total
    ∃ a : List T.Dart, (P.run T (n + 1)).1.holes[side]? = some a ∧
      limits.scale ^ 2 ≤ a.length ∧ a.length ≤ 3 * limits.scale ^ 2 ∧
      ∀ v ∈ a.map T.origin, ∃ j ≤ t.contour.depth + 1,
        RevealedPath (P.run T (n + 1)).1 (T.origin d₀) j v := by
  let P := repeatedTrialPolicy limits i total
  have hv := repeatedTrialPolicy_geometry limits i total hbar hstart hd₀ n
  have ht := RepeatedTrialState.resume_valid limits (P.run_reachable T n) hv.1
  rw [hresume] at ht
  have hg := TrialState.update_geometry (limits := limits.atDepth base) hbar
    (P.run_reachable T n) ht hchoose hpos
  change ∃ a : List T.Dart, (P.run T (n + 1)).1.holes[side]? = some a ∧
    limits.scale ^ 2 ≤ a.length ∧ a.length ≤ 3 * limits.scale ^ 2 ∧
    ∀ v ∈ a.map T.origin, ∃ j ≤ t.contour.depth + 1,
      RevealedPath (P.run T (n + 1)).1 (T.origin d₀) j v
  rw [P.run_succ_of_selected hsel]
  exact hg.2 side hmark

/-- Conditional good-filling probability on an actual prefix ending at a mark
transfers to a certificate before the current round changes. -/
theorem boltzmann_repeated_mark_witness :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ {limits : TrialLimits} {i total n rounds base side radius : ℕ}
        (_hbar : 3 ≤ limits.barrier) (_hs : 1 ≤ limits.scale)
        (T : Triangulation) [Finite T.Dart],
        let P := repeatedTrialPolicy limits i total
        let X := P.run T n
        let Y := X.2.resume limits
        i < T.perimeter → limits.barrier ≤ T.perimeter →
        0 < rounds → Y.rounds = rounds → Y.base = base →
        (∀ j < n + 1, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
        ∀ {t : TrialState} {pos : Position} {c : List T.Dart} {d : T.Dart},
          Y.current = .trying t → t.choose (limits.atDepth base) = some pos →
          atPosition X.1 pos = some (c, d) →
          (t.update (limits.atDepth base) pos (event d (after d c))).stage = .marked side →
          t.contour.depth + 1 + ⌈A * (limits.scale : ℝ)⌉₊ ≤ radius →
          let S := {U | P.SameHistory T U (n + 1)}
          boltzmann T.perimeter S * ENNReal.ofReal δ ≤ boltzmann T.perimeter
            (S ∩ roundWitness limits T.perimeter i total rounds radius) := by
  obtain ⟨A, δ, hA, hδ, hgood⟩ := boltzmann_good_side_on_history
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro limits i total n rounds base side radius hbar hs T _ P X Y hi hstart hr hround hbase
    hsteps t pos c d ht hchoose hpos hmark hrad S
  let e := event d (after d c)
  have hc : P.choose X.2 (X.1.holes.map List.length) = some pos := by
    change (if Y.rounds = 0 then none else _) = _
    rw [hround, ite_eq_right hr.ne', ht, hbase]
    exact hchoose
  have hsel : P.selected X.1 X.2 = some (c, d) := by simp [Policy.selected, hc, hpos]
  let d₀ := T.boundary[i]'(by simpa only [length_boundary] using hi)
  have hd₀ : T.boundary[i]? = some d₀ := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  obtain ⟨a, ha, hlo, hhi, hab⟩ :=
    repeated_mark_geometry hbar hstart hd₀ ht hchoose hpos hsel hmark
  obtain ⟨ha', ha''⟩ := List.getElem?_eq_some_iff.mp ha
  let j : Fin (P.run T (n + 1)).1.holes.length := ⟨side, ha'⟩
  have hlen : (P.run T (n + 1)).1.holes[j].length = a.length := congrArg List.length ha''
  have hmass := hgood P T (n + 1) hsteps j hs (hlen.symm ▸ hlo) (hlen.symm ▸ hhi)
  refine hmass.trans (measure_mono_ae ?_)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU h
  obtain ⟨hu, a', F, haU, hF, hfill⟩ := h
  let := hU.1
  have heU : P.observedEvent U n = some e :=
    ((P.sameHistory_succ_iff_observed (fun k hk => hsteps k (by omega)) hsel).mp hu).2
  have hu₀ : P.SameHistory T U n := fun k hk => hu k (hk.trans (Nat.le_succ n))
  have hm := P.sameHistory_config (fun k hk => hsteps k (by omega)) hu₀
  let X' := P.run U n
  have hY' : X'.2.resume limits = Y := congrArg (RepeatedTrialState.resume limits) hm.1.symm
  have hc' : P.choose X'.2 (X'.1.holes.map List.length) = some pos := by
    rw [← hm.1, ← hm.2]
    exact hc
  obtain ⟨r, hr', hr''⟩ := Option.bind_eq_some_iff.mp hpos
  obtain ⟨u, hu', heq⟩ := Option.map_eq_some_iff.mp hr''
  have hre : r = c := congrArg Prod.fst heq
  subst r
  have hper : (X'.1.holes.map List.length)[pos.1]? = some c.length := by
    rw [← hm.2]
    simp [X, hr']
  have hj : pos.2 < c.length := (List.getElem?_eq_some_iff.mp hu').1
  obtain ⟨c', d', _, hsel'⟩ := P.run_selected_position hc' hper hj
  have hpos' : atPosition X'.1 pos = some (c', d') := by
    change (P.choose X'.2 (X'.1.holes.map List.length)).bind (atPosition X'.1) = _ at hsel'
    simpa only [hc', Option.bind_some] using hsel'
  have hev : event d' (after d' c') = e := by
    simpa [Policy.observedEvent, hsel'] using heU
  have hmem := (P.run_config_succ hc' hper hj heU).1
  change _ = {X'.2.resume limits with current :=
    (X'.2.resume limits).current.advance (limits.atDepth (X'.2.resume limits).base) pos e} at hmem
  rw [hY'] at hmem
  dsimp only at hmem
  rw [hround, hbase, ht] at hmem
  let t' := (t.update (limits.atDepth base) pos e).contour
  have henter : (P.run U (n + 1)).2 = ⟨rounds, base, .filling (SideBlock.start side) t'⟩ := by
    rw [hmem]
    have hmark₀ : (t.update (limits.atDepth base) pos e).stage = .marked side := hmark
    simp [FillingTrialState.advance, beginFilling, hmark₀, t']
  let d₁ := U.boundary[i]'(by simpa only [length_boundary, hU.2] using hi)
  have hd₁ : U.boundary[i]? = some d₁ := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  have hmark' : (t.update (limits.atDepth base) pos (event d' (after d' c'))).stage =
      .marked side := by rwa [hev]
  have hresume' : (X'.2.resume limits).current = .trying t :=
    (congrArg RepeatedTrialState.current hY').trans ht
  obtain ⟨a'', ha'', _, _, hboundary⟩ :=
    repeated_mark_geometry hbar (hU.2.symm ▸ hstart) hd₁ hresume'
      hchoose hpos' hsel' hmark'
  have haEq : a'' = a' := Option.some.inj (ha''.symm.trans haU)
  subst a''
  let terminal := transcriptTerminalTime P T.perimeter U
  have hstop := transcriptTerminalTime_spec P hU
  have hterm : n + 1 ≤ terminal := by
    by_contra! hlt
    have huSteps := P.sameHistory_selected hsteps hu terminal hlt.le
    rw [hstop.1] at huSteps
    exact Bool.false_ne_true (huSteps.trans (hsteps terminal hlt))
  let := hF.1
  let _ : Finite F.Vertex := Quotient.finite _
  have hheight (v : F.Vertex) : F.height v ≤ ⌈A * (limits.scale : ℝ)⌉₊ := by
    have hh := Finite.le_ciSup_of_le v (f := F.height) le_rfl
    have hh' : (↑(⨆ w, F.height w) : ℝ) ≤ ⌈A * (limits.scale : ℝ)⌉₊ :=
      hF.2.2.2.le.trans (Nat.le_ceil _)
    exact hh.trans (by exact_mod_cast hh')
  obtain ⟨k, _, _, hkr, hcount⟩ := repeatedTrialPolicy_certifies_filling limits i total U
    hr hterm henter haU hstop.1 hfill hF.2.2.1 hheight hboundary
  refine ⟨hu, hU.1, hU.2, k, d₁, hd₁, hkr, hcount.trans_le ?_⟩
  let _ : Finite U.Vertex := Quotient.finite _
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro v ⟨hv, ell, he, hp⟩
  exact ⟨hv, ell, he.trans hrad, hp⟩

end LemmaF
end PlanarMapsGrowthFragmentations
