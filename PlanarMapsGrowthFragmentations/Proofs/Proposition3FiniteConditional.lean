/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3Finite

/-!
# One-step conditional law of the ordered perimeters in Proposition 3
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting RootStep

/-- The possible events at a hole of perimeter `q`. -/
def Admissible (q : ℕ) : Event → Prop
  | .close => q = 2
  | .grow => True
  | .split j => j < q

instance admissible_countable (q : ℕ) : Countable {E // Admissible q E} :=
  Function.Injective.countable
    (f := fun E : {E // Admissible q E} => match E.val with
      | .close => (none : Option (Option ℕ))
      | .grow => some none
      | .split j => some (some j))
    (by rintro ⟨x, hx⟩ ⟨y, hy⟩ h; cases x <;> cases y <;> simp_all)

private def unrestricted (k : ℕ) : List (Set Triangulation) := List.replicate k Set.univ

private theorem hasFillings_unrestricted (hR : ReachableRegions) {T : Triangulation}
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) :
    HasFillings T H.holes (unrestricted H.holes.length) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [unrestricted], fun i hi hi' => ?_⟩
  obtain ⟨t, ht, _⟩ := exists_filling_unique hR hH (List.getElem_mem hi)
  exact ⟨t, by simp [unrestricted], ht⟩

private theorem fillingProduct_unrestricted {qs : List ℕ}
    (hq : ∀ q ∈ qs, 0 < q) : fillingProduct qs (unrestricted qs.length) = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    let := boltzmannProbability q (hq q List.mem_cons_self)
    have h := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    simpa [fillingProduct, unrestricted, List.replicate_succ, measure_univ] using h

private theorem replacement_pos {q : ℕ} {E : Event} (hE : Admissible q E) :
    ∀ r ∈ replacementPerimeters q E, 0 < r := by
  cases E with
  | close => simp [replacementPerimeters]
  | grow => simp [replacementPerimeters]
  | split j =>
    have hj : j < q := hE
    simp [replacementPerimeters, Nat.sub_pos_of_lt hj]

private def eventClass (A : PeelingAlgorithm) (n : ℕ) {T : Triangulation}
    (L R : List (List T.Dart)) (q k : ℕ) (E : Event) : Set Triangulation :=
  historyEvent A n (A.explore T n)
    (unrestricted L.length ++
      stepEvent q k E (unrestricted (replacementPerimeters q E).length) :: unrestricted R.length)

private theorem eventClass_iff (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T U : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k])
    {f : T.Dart → U.Dart} (hf : IsIso f (A.explore T n) (A.explore U n))
    (E : Event) :
    U ∈ eventClass A n L R c.length k E ↔
      event (across f c[k]) (after (across f c[k]) (c.map (across f))) = E := by
  let c' := c.map (across f)
  have hk' : k < c'.length := by simpa [c'] using hk
  have hd' : c'[k] = across f c[k] := List.getElem_map ..
  have hh' : (A.explore U n).holes =
      L.map (List.map (across f)) ++ c' :: R.map (List.map (across f)) := by
    rw [hf.holes, hh, List.map_append, List.map_cons]
  have hn' : A.next U (A.explore U n) = some c'[k] := by
    rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn, hd']
    rfl
  have hP : (L.map (List.map (across f))).length = (unrestricted L.length).length := by
    simp [unrestricted]
  have hlen : c'.length = c.length := List.length_map _
  have hstep : stepEvent c'.length k E (unrestricted (replacementPerimeters c.length E).length) =
      stepEvent c.length k E (unrestricted (replacementPerimeters c.length E).length) := by
    rw [hlen]
  rw [← hd']
  constructor
  · intro h
    have hh := h.2
    rw [← hstep] at hh
    exact (fillings_before_iff hR (explore_reachable A U n) hh' hk' hP hh).1
  · intro he
    have hU := explore_reachable A U n
    obtain ⟨S, hS⟩ := hR U _ hU
    have hlen' : ((A.explore U n).peel c'[k]).holes.length =
        L.length + (replacementPerimeters c.length E).length + R.length := by
      rw [peel_holes_append hS hh' (List.getElem_mem hk')]
      have h := congrArg List.length (replacement_perimeters _ (List.getElem_mem hk') E he)
      simp only [List.length_map, hlen] at h
      simp only [List.length_append, List.length_map, h, Nat.add_assoc]
    have hB := hasFillings_unrestricted hR (explore_reachable A U (n + 1))
    rw [explore_succ_of_next A U n hn', hlen'] at hB
    simp only [unrestricted, List.replicate_add] at hB
    refine ⟨⟨f, hf⟩, ?_⟩
    rw [← hstep]
    exact fillings_after_iff hR hU hh' hk' hP (by simp [unrestricted, hlen]) he hB

private theorem mass_eventClass (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    {E : Event} (hE : Admissible c.length E) :
    boltzmann T.perimeter (eventClass A n L R c.length k E) =
      ENNReal.ofReal (boltzmannWeight T.perimeter (A.explore T n)) *
        ENNReal.ofReal (eventWeight c.length E) := by
  let P := unrestricted L.length
  let Q := unrestricted R.length
  let M := unrestricted (replacementPerimeters c.length E).length
  let S := stepEvent c.length k E M
  let S' : Set Triangulation := {t | Finite t.Dart ∧ t.perimeter = c.length ∧ t ∈ S}
  have hS' : MeasurableSet S' := measurable_finite_event _ _
    (fun {_ _} h => stepEvent_mono_iso h)
  have hSS' (t : Triangulation) (ht : Finite t.Dart) : t ∈ S ↔ t ∈ S' :=
    ⟨fun h => ⟨ht, h.1, h⟩, fun h => h.2.2⟩
  have hmass : boltzmann c.length S' = boltzmann c.length S := by
    apply measure_congr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter c.length] with t ht
    exact propext (hSS' t ht.1).symm
  have hBC : List.Forall₂ (fun B C => ∀ t : Triangulation, Finite t.Dart → (t ∈ B ↔ t ∈ C))
      (P ++ S :: Q) (P ++ S' :: Q) :=
    List.rel_append (list_refl P) (.cons hSS' (list_refl Q))
  have hB (B : Set Triangulation) (hb : B ∈ P ++ S' :: Q) : MeasurableSet B := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain rfl : B = Set.univ := List.eq_of_mem_replicate hb
      exact MeasurableSet.univ
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hS'
      · obtain rfl : B = Set.univ := List.eq_of_mem_replicate hb
        exact MeasurableSet.univ
  have hp (l : List T.Dart) (hl : l ∈ (A.explore T n).holes) : 0 < l.length :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty l hl)
  have hside (K : List (List T.Dart)) (hK : ∀ l ∈ K, l ∈ (A.explore T n).holes) :
      fillingProduct (K.map List.length) (unrestricted K.length) = 1 := by
    have h := fillingProduct_unrestricted (qs := K.map List.length)
      (fun r hr => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact hp l (hK l hl))
    simpa using h
  have hP := hside L (fun l hl => hh ▸ List.mem_append_left _ hl)
  have hQ := hside R (fun l hl => hh ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hl))
  have hstep := boltzmann_stepEvent (Bs := M) hk hE (by simp [M, unrestricted])
    (fun B hb => by
      obtain rfl : B = Set.univ := List.eq_of_mem_replicate hb
      exact MeasurableSet.univ)
  change boltzmann T.perimeter (historyEvent A n (A.explore T n) (P ++ S :: Q)) = _
  rw [measure_congr (historyEvent_congr_finite hR T.perimeter A n _ hBC),
    boltzmann_historyEvent hR A T n _ (by simp [hh, P, Q, unrestricted]) hB]
  rw [hh, List.map_append, List.map_cons, fillingProduct_append (by simp [P, unrestricted])]
  change _ * (fillingProduct (L.map List.length) P *
    (boltzmann c.length S' * fillingProduct (R.map List.length) Q)) = _
  rw [hP, hQ, hmass, hstep, fillingProduct_unrestricted (replacement_pos hE)]
  simp

/-- Given a history that peels, each admissible event contributes its Boltzmann probability
times the observable evaluated at the corresponding list of successor perimeters. -/
theorem one_step_lintegral (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (G : List ℕ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    ∫⁻ U in S, G ((A.explore U (n + 1)).holes.map List.length) ∂boltzmann T.perimeter =
      boltzmann T.perimeter S * ∑' E : {E // Admissible c.length E},
        ENNReal.ofReal (eventWeight c.length E.val) *
          G (L.map List.length ++ replacementPerimeters c.length E.val ++ R.map List.length) := by
  dsimp only
  let I := {E // Admissible c.length E}
  let C (E : I) := eventClass A n L R c.length k E.val
  have hU : (⋃ E : I, C E) = {U : Triangulation | (A.explore T n).Same (A.explore U n)} := by
    ext U
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨E, hE⟩ := Set.mem_iUnion.mp h
      exact hE.1
    · obtain ⟨f, hf⟩ := h
      let c' := c.map (across f)
      have hk' : k < c'.length := by simpa [c'] using hk
      have hd' : c'[k] = across f c[k] := List.getElem_map ..
      let E := event c'[k] (after c'[k] c')
      have hE : Admissible c.length E := by
        have h := event_admissible (List.getElem_mem hk' : c'[k] ∈ c')
        change Admissible c'.length E at h
        simpa only [c', List.length_map] using h
      exact Set.mem_iUnion.mpr ⟨⟨E, hE⟩,
        (eventClass_iff hR A hh hk hn hf E).mpr (by rw [← hd'])⟩
  have hdis : Pairwise (fun E E' : I => Disjoint (C E) (C E')) := by
    intro E E' hne
    apply Set.disjoint_left.mpr
    intro U h h'
    obtain ⟨f, hf⟩ := h.1
    exact hne (Subtype.ext (((eventClass_iff hR A hh hk hn hf _).mp h).symm.trans
      ((eventClass_iff hR A hh hk hn hf _).mp h')))
  have hmeas (E : I) : NullMeasurableSet (C E) (boltzmann T.perimeter) := by
    apply nullMeasurableSet_of_iso
    intro V W hIso hV
    obtain ⟨e⟩ := iso_mapIso hIso
    have hi := explore_iso A e n
    have hm := hi.holes
    rw [across_darts e] at hm
    exact ⟨same_trans (valid_of_reachable (explore_reachable A T n)) hV.1 ⟨_, hi⟩,
      hm ▸ hasFillings_map e hV.2⟩
  rw [← hU, lintegral_iUnion₀ hmeas (fun _ _ h => (hdis h).aedisjoint),
    hU, (proposition3_finite hR A T n).1, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro E
  let value := G (L.map List.length ++ replacementPerimeters c.length E.val ++ R.map List.length)
  have hc : (fun U => G ((A.explore U (n + 1)).holes.map List.length)) =ᵐ[
      (boltzmann T.perimeter).restrict (C E)] fun _ => value := by
    apply (ae_restrict_iff'₀ (hmeas E)).mpr
    apply Filter.Eventually.of_forall
    intro U h
    obtain ⟨f, hf⟩ := h.1
    let a := across f
    let c' := c.map a
    have hk' : k < c'.length := by simpa [c'] using hk
    have hd' : c'[k] = a c[k] := List.getElem_map ..
    have hh' : (A.explore U n).holes = L.map (List.map a) ++ c' :: R.map (List.map a) := by
      rw [hf.holes, hh, List.map_append, List.map_cons]
    have hn' : A.next U (A.explore U n) = some c'[k] := by
      rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn, hd']
      rfl
    have he := (eventClass_iff hR A hh hk hn hf _).mp h
    change event (a c[k]) (after (a c[k]) c') = E.val at he
    rw [← hd'] at he
    obtain ⟨F, hF⟩ := hR U _ (explore_reachable A U n)
    change G ((A.explore U (n + 1)).holes.map List.length) = value
    rw [explore_succ_of_next A U n hn', peel_holes_append hF hh' (List.getElem_mem hk'),
      List.map_append, List.map_append, replacement_perimeters _ (List.getElem_mem hk') _ he]
    simp [c', value, List.map_map, Function.comp_def]
  rw [lintegral_congr_ae hc, lintegral_const, Measure.restrict_apply_univ,
    mass_eventClass hR A hh hk E.property]
  change value * (_ * _) = _ * (_ * value)
  ac_rfl

/-- Each reachable history has positive mass for its finite Boltzmann perimeter. -/
theorem boltzmann_history_pos (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T : Triangulation) (n : ℕ) :
    0 < boltzmann T.perimeter {U | (A.explore T n).Same (A.explore U n)} := by
  rw [(proposition3_finite hR A T n).1, ENNReal.ofReal_pos, boltzmannWeight]
  have hZ := Z_pos T.perimeter_pos
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hprod : 0 < ((A.explore T n).holes.map fun c => Z c.length).prod := by
    apply List.prod_pos
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    exact Z_pos (List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T n)).nonempty c hc))
  positivity

/-- The conditional expectation on a history that peels, expressed as the average on its
positive-mass history class. -/
theorem one_step_conditional (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (G : List ℕ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, G ((A.explore U (n + 1)).holes.map List.length) ∂boltzmann T.perimeter) /
        boltzmann T.perimeter S =
      ∑' E : {E // Admissible c.length E},
        ENNReal.ofReal (eventWeight c.length E.val) *
          G (L.map List.length ++ replacementPerimeters c.length E.val ++ R.map List.length) := by
  dsimp only
  rw [one_step_lintegral hR A hh hk hn G, mul_comm]
  let := boltzmannProbability _ T.perimeter_pos
  exact ENNReal.mul_div_cancel_right (boltzmann_history_pos hR A T n).ne'
    (measure_ne_top _ _)

/-- The conditional expectation on a stopped history evaluates the observable on the current
perimeters. -/
theorem one_step_conditional_stop (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T : Triangulation) (n : ℕ) (hn : A.next T (A.explore T n) = none)
    (G : List ℕ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, G ((A.explore U (n + 1)).holes.map List.length) ∂boltzmann T.perimeter) /
        boltzmann T.perimeter S =
      G ((A.explore T n).holes.map List.length) := by
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  let value := G ((A.explore T n).holes.map List.length)
  change (∫⁻ U in S, G ((A.explore U (n + 1)).holes.map List.length) ∂boltzmann T.perimeter) /
    boltzmann T.perimeter S = value
  have hc : (fun U => G ((A.explore U (n + 1)).holes.map List.length)) =ᵐ[
      (boltzmann T.perimeter).restrict S] fun _ => value := by
    apply (ae_restrict_iff'₀ (nullMeasurableSet_history T.perimeter A T n)).mpr
    apply Filter.Eventually.of_forall
    intro U hU
    obtain ⟨f, hf⟩ := hU
    have hu : A.next U (A.explore U n) = none := by
      rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
      rfl
    change G ((A.explore U (n + 1)).holes.map List.length) = value
    rw [explore_succ_of_stop A U n hu, ← same_perimeters ⟨f, hf⟩]
  rw [lintegral_congr_ae hc, lintegral_const, Measure.restrict_apply_univ]
  let := boltzmannProbability _ T.perimeter_pos
  exact ENNReal.mul_div_cancel_right (boltzmann_history_pos hR A T n).ne'
    (measure_ne_top _ _)

end Proposition3Finite
end PlanarMapsGrowthFragmentations
