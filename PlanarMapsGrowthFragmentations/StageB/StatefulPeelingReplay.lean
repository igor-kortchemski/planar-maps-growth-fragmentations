/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeeling

/-!
# Replay of one stateful peeling history
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open WithHoles PeelingD2 Proposition3Finite

namespace Policy

variable {σ : Type*} (P : Policy σ)

private noncomputable def instruction (T : Triangulation) (i : ℕ) : Option Position :=
  P.choose (P.run T i).2 ((P.run T i).1.holes.map List.length)

private theorem selected_eq (T : Triangulation) (i : ℕ) :
    P.selected (P.run T i).1 (P.run T i).2 =
      (P.instruction T i).bind (atPosition (P.run T i).1) := rfl

theorem run_succ_of_selected {T : Triangulation} {i : ℕ} {c : List T.Dart} {d : T.Dart}
    (h : P.selected (P.run T i).1 (P.run T i).2 = some (c, d)) :
    (P.run T (i + 1)).1 = (P.run T i).1.peel d := by
  obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.mp ((P.selected_eq T i) ▸ h)
  unfold instruction at hp
  rw [run]
  cases he : P.run T i with
  | mk H s =>
    rw [he] at hp hd
    simp [hp, hd]

theorem selected_mem {T : Triangulation} {H : WithHoles T.toRootedMap} {s : σ}
    {c : List T.Dart} {d : T.Dart} (h : P.selected H s = some (c, d)) :
    c ∈ H.holes ∧ d ∈ c := by
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp h
  exact atPosition_mem hd

private theorem peel_progress {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) {c : List T.Dart} {d : T.Dart}
    (hc : c ∈ H.holes) (hd : d ∈ c) :
    H.sides.ncard < (H.peel d).sides.ncard ∨
      (H.sides.ncard = (H.peel d).sides.ncard ∧ (H.peel d).holes.length < H.holes.length) := by
  by_cases hs : d ∈ H.sides
  · have hv := valid_of_reachable hH
    obtain ⟨R, hR⟩ := reachableRegions T H hH
    obtain ⟨L, M, hh⟩ := List.append_of_mem hc
    have hclose := (hR.close_iff_side hv hc hd).mpr hs
    apply Or.inr
    rw [sides_peel_of_side hs, peel_holes_append hR hh hd]
    have hn : peelHole d (after d c) = [] := by simp [peelHole, hclose]
    simp [hn, hh]
  · apply Or.inl
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    rw [sides_peel_of_not_side (valid_of_reachable hH) hs]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, ?_⟩
    intro he
    apply hs
    rw [he]
    simp

private theorem run_progress {T : Triangulation} [Finite T.Dart] {n i j : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hij : i < j) (hj : j ≤ n) :
    (P.run T i).1.sides.ncard < (P.run T j).1.sides.ncard ∨
      ((P.run T i).1.sides.ncard = (P.run T j).1.sides.ncard ∧
        (P.run T j).1.holes.length < (P.run T i).1.holes.length) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases hk : P.selected (P.run T j).1 (P.run T j).2 with
    | none => simpa [hk] using hsteps j (by omega)
    | some a =>
      obtain ⟨c, d⟩ := a
      obtain ⟨hc, hd⟩ := P.selected_mem hk
      have h := peel_progress (P.run_reachable T j) hc hd
      rw [← P.run_succ_of_selected hk] at h
      by_cases he : i = j
      · simpa [he] using h
      · specialize ih (by omega) (by omega)
        omega

private theorem eq_of_same_run {T : Triangulation} [Finite T.Dart] {n i j : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hi : i ≤ n) (hj : j ≤ n) (hs : (P.run T i).1.Same (P.run T j).1) :
    i = j := by
  obtain ⟨f, hf⟩ := hs
  have hc := hf.bijOn.ncard_eq
  have hh := same_hole_count ⟨f, hf⟩
  rcases lt_trichotomy i j with ht | h | ht
  · have := P.run_progress hsteps ht hj
    omega
  · exact h
  · have := P.run_progress hsteps ht hi
    omega

private noncomputable def replayPosition (T : Triangulation) (n : ℕ)
    {U : RootedMap} (J : WithHoles U) : Option Position :=
  if h : ∃ i, i ≤ n ∧ (P.run T i).1.Same J then P.instruction T (Nat.find h) else none

/-- Replay the prescribed choices on a reference history, stopping elsewhere. This is a
memoryless algorithm, even though its choices on the reference path were made with memory. -/
private noncomputable def replay (T : Triangulation) (n : ℕ) : PeelingAlgorithm where
  next _ J := ((replayPosition P T n J).bind (atPosition J)).map Prod.snd
  mem_hole := by
    intro U J d hd
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨a.1, (atPosition_mem hp).1, (atPosition_mem hp).2⟩
  next_eq := by
    intro U V J K f hJ hK hf
    have hs (i : ℕ) : (P.run T i).1.Same J ↔ (P.run T i).1.Same K :=
      ⟨fun h => same_trans (valid_of_reachable (P.run_reachable T i)) h ⟨f, hf⟩,
        fun h => same_trans (valid_of_reachable (P.run_reachable T i)) h
          (same_symm (valid_of_reachable hJ) (valid_of_reachable hK) ⟨f, hf⟩)⟩
    have he : replayPosition P T n J = replayPosition P T n K := by
      unfold replayPosition
      simp only [hs]
    rw [← he]
    cases replayPosition P T n J with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, atPosition_iso hf]
      cases atPosition J p <;> rfl

private theorem replayPosition_eq {T : Triangulation} [Finite T.Dart] {n i : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) (hi : i ≤ n)
    {U : Triangulation} {J : WithHoles U.toRootedMap} (hJ : J.Reachable)
    (hs : (P.run T i).1.Same J) :
    replayPosition P T n J = P.instruction T i := by
  have hex : ∃ j, j ≤ n ∧ (P.run T j).1.Same J := ⟨i, hi, hs⟩
  have hs' := same_symm (valid_of_reachable (P.run_reachable T i)) (valid_of_reachable hJ) hs
  have hj := Nat.find_spec hex
  have he := P.eq_of_same_run hsteps hj.1 hi
    (same_trans (valid_of_reachable (P.run_reachable T (Nat.find hex))) hj.2 hs')
  simp [replayPosition, hex, he]


/-- The isomorphism class at each time up to and including `n`. -/
def SameHistory (T U : Triangulation) (n : ℕ) : Prop :=
  ∀ i ≤ n, (P.run T i).1.Same (P.run U i).1

private theorem next_replay {T U : Triangulation} [Finite T.Dart] {n i : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hi : i ≤ n) (hs : (P.run T i).1.Same (P.run U i).1) (hm : (P.run T i).2 = (P.run U i).2) :
    (replay P T n).next U (P.run U i).1 =
      (P.selected (P.run U i).1 (P.run U i).2).map Prod.snd := by
  have hp := P.replayPosition_eq hsteps hi (P.run_reachable U i) hs
  change ((replayPosition P T n (P.run U i).1).bind _).map _ = _
  rw [hp, instruction, hm, same_perimeters hs]
  rfl

private theorem memory_succ {T U : Triangulation} {i : ℕ}
    (h : P.SameHistory T U (i + 1)) (hm : (P.run T i).2 = (P.run U i).2)
    (hstep : (P.selected (P.run T i).1 (P.run T i).2).isSome) :
    (P.run T (i + 1)).2 = (P.run U (i + 1)).2 := by
  obtain ⟨f, hf⟩ := h i (by omega)
  have hl := same_perimeters ⟨f, hf⟩
  cases hd : P.selected (P.run T i).1 (P.run T i).2 with
  | none => simp [hd] at hstep
  | some a =>
    obtain ⟨c, d⟩ := a
    obtain ⟨hc, hd'⟩ := P.selected_mem hd
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.mp ((P.selected_eq T i) ▸ hd)
    have hpa : instruction P U i = some p := by simpa [instruction, ← hm, ← hl] using hp
    have hau := atPosition_iso hf p
    rw [ha] at hau
    have hdu : P.selected (P.run U i).1 (P.run U i).2 =
        some (c.map (across f), across f d) := by
      rw [selected_eq, hpa]
      exact hau
    have he := (same_peel_iff_event reachableRegions (P.run_reachable T i)
      (P.run_reachable U i) hf hc hd').mp
      (by rw [← P.run_succ_of_selected hd, ← P.run_succ_of_selected hdu]; exact h _ le_rfl)
    rw [run, run]
    unfold instruction at hp hpa
    cases ht : P.run T i with
    | mk H s =>
      cases hu : P.run U i with
      | mk J t =>
        simp only [ht, hu] at hm hl hp hpa ha hau
        simp [hpa, ha, hau, he, hm, hl]

private theorem map_succ_of_next {T U : Triangulation} [Finite T.Dart] {n i : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hi : i ≤ n) (hstep : (P.selected (P.run T i).1 (P.run T i).2).isSome)
    (hs : (P.run T i).1.Same (P.run U i).1) (hm : (P.run T i).2 = (P.run U i).2)
    (hmap : (replay P T n).explore U i = (P.run U i).1) :
    (replay P T n).explore U (i + 1) = (P.run U (i + 1)).1 := by
  have hn := P.next_replay hsteps hi hs hm
  obtain ⟨f, hf⟩ := hs
  have ha : P.selected (P.run U i).1 (P.run U i).2 =
      (P.selected (P.run T i).1 (P.run T i).2).map
        (fun (c, d) => (c.map (across f), across f d)) :=
    hm ▸ P.selected_iso hf (P.run T i).2
  cases hd : P.selected (P.run T i).1 (P.run T i).2 with
  | none => simp [hd] at hstep
  | some a =>
    obtain ⟨c, d⟩ := a
    rw [hd] at ha
    have hdu : P.selected (P.run U i).1 (P.run U i).2 =
        some (c.map (across f), across f d) := ha
    rw [PeelingAlgorithm.explore, hmap, hn, hdu, P.run_succ_of_selected hdu]
    rfl

private theorem replay_agrees {T U : Triangulation} [Finite T.Dart] {n i : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hi : i ≤ n) (h : P.SameHistory T U i) :
    (replay P T n).explore U i = (P.run U i).1 ∧ (P.run T i).2 = (P.run U i).2 := by
  induction i with
  | zero =>
    have h0 := (start_same_iff (T := T) (U := U)).mp (h 0 le_rfl)
    exact ⟨rfl, congrArg P.initial h0⟩
  | succ i ih =>
    obtain ⟨he, hm⟩ := ih (by omega) (fun j hj => h j (by omega))
    exact ⟨P.map_succ_of_next hsteps (by omega) (hsteps i (by omega)) (h i (by omega)) hm he,
      P.memory_succ h hm (hsteps i (by omega))⟩

private theorem replay_reference {T : Triangulation} [Finite T.Dart] {n i : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) (hi : i ≤ n) :
    (replay P T n).explore T i = (P.run T i).1 :=
  (P.replay_agrees hsteps hi (fun j _ => same_refl (P.run T j).1)).1

private theorem sameHistory_iff_replay {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) :
    P.SameHistory T U n ↔ ((replay P T n).explore T n).Same ((replay P T n).explore U n) := by
  constructor
  · intro h
    rw [P.replay_reference hsteps le_rfl, (P.replay_agrees hsteps le_rfl h).1]
    exact h n le_rfl
  · intro h
    have h' := explore_same_of_le reachableRegions (replay P T n) h
    have go (i : ℕ) (hi : i ≤ n) : P.SameHistory T U i := by
      induction i with
      | zero =>
        intro j hj
        have : j = 0 := by omega
        subst j
        exact h' 0 hi
      | succ i ih =>
        have hi' : i ≤ n := by omega
        have hp := ih hi'
        obtain ⟨he, hm⟩ := P.replay_agrees hsteps hi' hp
        intro j hj
        by_cases hj' : j ≤ i
        · exact hp j hj'
        · have : j = i + 1 := by omega
          subst j
          have hs := h' _ hi
          rwa [P.replay_reference hsteps hi,
            P.map_succ_of_next hsteps hi' (hsteps i (by omega)) (hp i le_rfl) hm he] at hs
    exact go n le_rfl

/-- On each history of actual peeling steps, arbitrary measurable restrictions on the ordered
fillings have joint mass equal to the history mass times the product of their Boltzmann masses. -/
theorem boltzmann_fillings_on_history (T : Triangulation) [Finite T.Dart] (n : ℕ)
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    let S := {U : Triangulation | P.SameHistory T U n}
    let H := (P.run T n).1
    boltzmann T.perimeter {U ∈ S | ∀ i c, (P.run U n).1.holes[i]? = some c →
        ∃ t ∈ B i, U.IsFilling c t} =
      boltzmann T.perimeter S * ∏ i : Fin H.holes.length, boltzmann H.holes[i].length (B i) := by
  dsimp only
  let A := replay P T n
  have hS : {U : Triangulation | P.SameHistory T U n} =
      {U | (A.explore T n).Same (A.explore U n)} := by
    ext U
    exact P.sameHistory_iff_replay hsteps
  have he : {U : Triangulation | P.SameHistory T U n ∧
      ∀ i c, (P.run U n).1.holes[i]? = some c → ∃ t ∈ B i, U.IsFilling c t} =
      fillingEvent A n (A.explore T n) B := by
    ext U
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [← P.sameHistory_iff_replay hsteps]
    exact and_congr_right (fun hs => by rw [(P.replay_agrees hsteps le_rfl hs).1])
  simp only [Set.mem_ofPred_eq]
  rw [he, hS]
  have h := (proposition3_finite reachableRegions A T n).2 B hB
  have href : A.explore T n = (P.run T n).1 := P.replay_reference hsteps le_rfl
  have hprod := congrArg (fun (J : WithHoles T.toRootedMap) =>
    ∏ i : Fin J.holes.length, boltzmann J.holes[i].length (B i)) href
  exact h.trans (congrArg (fun r => boltzmann T.perimeter
    {U | (A.explore T n).Same (A.explore U n)} * r) hprod)

/-- Two matching histories of actual peels have the same policy memory. -/
theorem memory_eq_of_sameHistory {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hs : P.SameHistory T U n) : (P.run T n).2 = (P.run U n).2 :=
  (P.replay_agrees hsteps le_rfl hs).2

/-- A class of finite peeling histories is null measurable under every finite Boltzmann law. -/
theorem nullMeasurableSet_sameHistory (T : Triangulation) [Finite T.Dart] (n p : ℕ)
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) :
    NullMeasurableSet {U | P.SameHistory T U n} (boltzmann p) := by
  have he : {U | P.SameHistory T U n} =
      {U | ((replay P T n).explore T n).Same ((replay P T n).explore U n)} := by
    ext U
    exact P.sameHistory_iff_replay hsteps
  rw [he]
  exact nullMeasurableSet_history p _ T n

/-- At the next selected edge the finite Boltzmann law gives the ordered replacement
perimeters with the usual event weights, including the two orientations of a split. -/
theorem boltzmann_one_step_on_history {T : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    {L R : List (List T.Dart)} {c : List T.Dart} (hh : (P.run T n).1.holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length)
    (hn : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]))
    (G : List ℕ → ℝ≥0∞) :
    let S := {U : Triangulation | P.SameHistory T U n}
    ∫⁻ U in S, G ((P.run U (n + 1)).1.holes.map List.length) ∂boltzmann T.perimeter =
      boltzmann T.perimeter S * ∑' e : {e // Admissible c.length e},
        ENNReal.ofReal (eventWeight c.length e.val) *
          G (L.map List.length ++ replacementPerimeters c.length e.val ++
            R.map List.length) := by
  dsimp only
  let A := replay P T n
  let S := {U : Triangulation | P.SameHistory T U n}
  have href : A.explore T n = (P.run T n).1 := P.replay_reference hsteps le_rfl
  have hn' : A.next T (A.explore T n) = some c[k] := by
    rw [href, P.next_replay hsteps le_rfl (same_refl _) rfl, hn]
    rfl
  have hS : S = {U | (A.explore T n).Same (A.explore U n)} := by
    ext U
    exact P.sameHistory_iff_replay hsteps
  have hG : (fun U : Triangulation => G ((P.run U (n + 1)).1.holes.map List.length)) =ᵐ[
      (boltzmann T.perimeter).restrict S]
      fun U => G ((A.explore U (n + 1)).holes.map List.length) := by
    apply (ae_restrict_iff'₀ (P.nullMeasurableSet_sameHistory T n _ hsteps)).mpr
    filter_upwards with U (hu : P.SameHistory T U n)
    obtain ⟨he, hm⟩ := P.replay_agrees hsteps le_rfl hu
    have hstep : (P.selected (P.run T n).1 (P.run T n).2).isSome := by simp [hn]
    rw [P.map_succ_of_next hsteps le_rfl hstep (hu n le_rfl) hm he]
  change (∫⁻ U in S, _ ∂_) = boltzmann T.perimeter S * _
  rw [lintegral_congr_ae hG, hS]
  exact one_step_lintegral reachableRegions A (href ▸ hh) hk hn' G

/-- Any stateful policy on a finite map eventually stops. A nonclosing peel increases
the exposed side count, and a closing peel at the same side count removes a hole. -/
theorem exists_first_stop (T : Triangulation) [Finite T.Dart] :
    ∃ n, P.selected (P.run T n).1 (P.run T n).2 = none ∧
      ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome := by
  classical
  let lack (n : ℕ) := Nat.card T.Dart - (P.run T n).1.sides.ncard
  have hex : ∃ a : ℕ, ∃ n, lack n = a := ⟨lack 0, 0, rfl⟩
  let a := Nat.find hex
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hs : ∃ b : ℕ, ∃ n, lack n = a ∧ (P.run T n).1.holes.length = b :=
    ⟨(P.run T k).1.holes.length, k, hk, rfl⟩
  obtain ⟨n, hn, hn'⟩ := Nat.find_spec hs
  have hstop : P.selected (P.run T n).1 (P.run T n).2 = none := by
    cases hsel : P.selected (P.run T n).1 (P.run T n).2 with
    | none => rfl
    | some cd =>
      obtain ⟨c, d⟩ := cd
      obtain ⟨hc, hd⟩ := P.selected_mem hsel
      have hh := peel_progress (P.run_reachable T n) hc hd
      rw [← P.run_succ_of_selected hsel] at hh
      rcases hh with hh | ⟨he, hh⟩
      · have hb := Nat.find_min' hex (⟨n + 1, rfl⟩ : ∃ j, lack j = lack (n + 1))
        have hu : (P.run T (n + 1)).1.sides.ncard ≤ Nat.card T.Dart := Set.ncard_le_card _
        change a ≤ lack (n + 1) at hb
        rw [← hn] at hb
        dsimp only [lack] at hb
        omega
      · have heq : lack (n + 1) = a := by
          rw [← hn]
          simp only [lack, he]
        have hb := Nat.find_min' hs
          (⟨n + 1, heq, rfl⟩ : ∃ k, lack k = a ∧
            (P.run T k).1.holes.length = (P.run T (n + 1)).1.holes.length)
        omega
  have hx : ∃ t, P.selected (P.run T t).1 (P.run T t).2 = none := ⟨n, hstop⟩
  refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
  intro j hj
  cases hsel : P.selected (P.run T j).1 (P.run T j).2 with
  | none => exact False.elim (Nat.find_min hx hj hsel)
  | some cd => simp

/-- All faces exposed by a stateful run stay exposed. -/
theorem run_faces_mono (T : Triangulation) :
    Monotone fun n => (P.run T n).1.faces := by
  apply monotone_nat_of_le_succ
  intro n
  cases hsel : P.selected (P.run T n).1 (P.run T n).2 with
  | some cd =>
    obtain ⟨c, d⟩ := cd
    rw [P.run_succ_of_selected hsel]
    exact Set.subset_insert _ _
  | none =>
    rw [Policy.run]
    cases hr : P.run T n with
    | mk H s =>
      rw [hr] at hsel
      cases hc : P.choose s (H.holes.map List.length) with
      | none => simp [hc]
      | some p =>
        have hpos : atPosition H p = none := by simpa [Policy.selected, hc] using hsel
        simp [hc, hpos]


/-- After a policy stops, the state stays fixed at every later time. -/
theorem run_eq_after_stop (T : Triangulation) {n : ℕ}
    (hstop : P.selected (P.run T n).1 (P.run T n).2 = none) (k : ℕ) :
    P.run T (n + k) = P.run T n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = n + k + 1 by rfl, Policy.run, ih]
    cases hr : P.run T n with
    | mk H s =>
      rw [hr] at hstop
      cases hc : P.choose s (H.holes.map List.length) with
      | none => simp [hc]
      | some p =>
        have hpos : atPosition H p = none := by simpa [Policy.selected, hc] using hstop
        simp [hc, hpos]


end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
