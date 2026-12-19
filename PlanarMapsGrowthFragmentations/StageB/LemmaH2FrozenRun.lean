/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Ascent
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Block
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Frozen

/-!
# The frozen daughter trial on marked UIPT histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Finite Proposition3Infinite WithHoles Lemma25Node

private theorem pair_at {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    (i : Fin (A.explore T n).holes.length) :
    (A.costPairs T n)[i.val]? = some (holeCostPair A T n i) :=
  List.getElem?_eq_getElem (by rw [costPairs_length]; exact i.isLt)

private theorem active_hole {A : PeelingAlgorithm} {T : Triangulation} {n p b z : ℕ}
    {i : Fin (A.explore T n).holes.length}
    (hh : FrozenTrialState p b z n i (A.costPairs T n)) :
    (A.explore T n).holes[i].length = b + z ∧
      ∀ c ∈ (A.explore T n).holes, (3 * p : ℕ) ≤ c.length → c = (A.explore T n).holes[i] := by
  obtain ⟨⟨y, hy⟩, hother⟩ := hh.position
  have he := congrArg Prod.fst (Option.some.inj ((pair_at i).symm.trans hy))
  rw [holeCostPair_fst] at he
  refine ⟨he, fun c hc hlarge => ?_⟩
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
  let k : Fin (A.explore T n).holes.length := ⟨j, hj⟩
  have hk : k = i := by
    by_contra hn
    have hh := hother k (fun h => hn (Fin.ext h)) _ (pair_at k)
    rw [holeCostPair_fst, show (A.explore T n).holes[k] = c from hjc] at hh
    exact hh.not_ge hlarge
  exact hjc.symm.trans (congrArg (fun j : Fin (A.explore T n).holes.length =>
    (A.explore T n).holes[j]) hk)

private theorem outcome_pos {p b z k : ℕ} (hk : k < b + z)
    (hz : (daughterTrial p).live z) (a : DaughterBranch p) :
    0 < boltzmann (b + z) (outcomeEvent (b + z) k (daughterOutcome p (b + z) a).1) := by
  have hz' : 18 * p < z := hz.1
  have hq : 1 ≤ b + z := by omega
  rcases a with u | (⟨j, f⟩ | ⟨j, f⟩)
  · change 0 < boltzmann (b + z) (outcomeEvent (b + z) k .grow)
    rw [boltzmann_outcome_grow reachableRegions hk]
    apply ENNReal.ofReal_pos.mpr
    have := Z_pos hq
    have := Z_pos (q := b + z + 1) (by omega)
    unfold bNew criticalWeight
    positivity
  all_goals
    have hj := j.property
    simp only [Finset.mem_range, Finset.mem_Ico] at hj
    let l := if f then b + z - 1 - j.val else j.val
    have hl : l < b + z := by dsimp [l]; split <;> omega
    change 0 < boltzmann (b + z) (outcomeEvent (b + z) k (.split l))
    rw [boltzmann_outcome_split reachableRegions hk hl]
    apply ENNReal.ofReal_pos.mpr
    have := Z_pos hq
    have := Z_pos (q := l + 1) (by omega)
    have := Z_pos (q := b + z - l) (by omega)
    unfold bSplit
    positivity

private theorem marked_univ_null (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) :
    NullMeasurableSet (markedFillingEvent A T n i (fun _ => univ)) (U T.perimeter) := by
  apply nullMeasurableSet_uipt_fillingEvent A T n U hU
  intro k
  by_cases hk : k = i.val
  · simpa only [ite_eq_left hk, univ_inter] using measurableSet_infiniteDarts
  · simp only [ite_eq_right hk, MeasurableSet.univ]

private theorem stopped_height {A : PeelingAlgorithm} {T V : Triangulation} {n r : ℕ} {a : ℝ}
    (hA : A.IsLayersFrozenBelow a) (hSame : (A.explore T n).Same (A.explore V n))
    (hcost : ∀ x ∈ A.costPairs T n, x.2 + 1 ≤ (r : ℝ))
    {c : List V.Dart} (hc : c ∈ (A.explore V n).holes) :
    ∀ d ∈ c, V.height (V.origin d) ≤ r := by
  obtain ⟨y, hy⟩ := exists_cost_of_mem_holes hc
  have hpair : (c.length, y) ∈ A.costPairs V n := List.mem_map_of_mem hy
  rw [← costPairs_eq_of_same reachableRegions hSame] at hpair
  exact fun d hd => by exact_mod_cast (hole_height_le_cost_add_one hA hy hd).trans (hcost _ hpair)

set_option maxHeartbeats 900000 in
/-- A finite-horizon daughter trial on the genuine frozen layer exploration yields
a large boundary ball with the spine walk success weight times the B2 probability. -/
theorem frozen_daughter_volume {p b N r s h : ℕ} (hp : 1 ≤ p)
    (hr : (2 * (N : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) + 2 ≤ r)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    {γ : ℝ} (hB : ∀ q : ℕ, p ≤ q → q ≤ 2 * p + 1 →
      ENNReal.ofReal γ ≤ boltzmann q (largeFilling q (s ^ 4) h)) :
    ENNReal.ofReal (daughterSpineSuccess p b N (32 * p)) * ENNReal.ofReal γ ≤
      U (b + 32 * p) (boundaryVolumeSmall (r + h) s)ᶜ := by
  classical
  let q₀ := b + 32 * p
  let μ := U q₀
  let A := layersAlgorithm reachableRegions (3 * (p : ℝ))
  let E := (boundaryVolumeSmall (r + h) s)ᶜ
  let ready (fuel z : ℕ) (S : Set Triangulation) :=
    ∃ (T : Triangulation) (n : ℕ) (i : Fin (A.explore T n).holes.length),
      T.perimeter = q₀ ∧ n + fuel ≤ N ∧
        FrozenTrialState p b z n i (A.costPairs T n) ∧
        S = markedFillingEvent A T n i (fun _ => univ)
  have hstep : ∀ fuel z S, ready (fuel + 1) z S → (daughterTrial p).live z →
      ∃ V : DaughterBranch p → Set Triangulation,
        (∀ a, NullMeasurableSet (V a) μ) ∧ (Pairwise fun a a' => AEDisjoint μ (V a) (V a')) ∧
        ∀ a, V a ⊆ S ∧
          μ S * ENNReal.ofReal (daughterBranchWeight p b z a) ≤ μ (V a) ∧
          match daughterContinue p z a with
          | some y => ready fuel y (V a)
          | none => μ (V a) * ENNReal.ofReal γ ≤ μ (V a ∩ E) := by
    rintro fuel z S ⟨T, n, i, hTp, ht, hstate, rfl⟩ hz
    have hz' : 18 * p < z := hz.1
    let c := (A.explore T n).holes[i]
    obtain ⟨hc, huniq⟩ := active_hole hstate
    change c.length = b + z at hc
    obtain ⟨d, hd, hn⟩ := layer_next_of_unique_active
      (List.getElem_mem i.isLt)
      (by exact_mod_cast (show 3 * p ≤ c.length by omega))
      (fun C hC hh => huniq C hC (by exact_mod_cast hh))
    obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
    have hn' : A.next T (A.explore T n) = some c[k] := hn.trans (congrArg some hkd.symm)
    let e (a : DaughterBranch p) := (daughterOutcome p (b + z) a).1
    let off (a : DaughterBranch p) := (daughterOutcome p (b + z) a).2
    have hex (a : DaughterBranch p) :
        ∃ (W : Triangulation) (j : Fin (A.explore W (n + 1)).holes.length),
          W.perimeter = q₀ ∧ (A.explore T n).Same (A.explore W n) ∧
          A.costPairs W (n + 1) = stepPairs i.val (e a) (A.costPairs T n) ∧
          j.val = i.val + off a ∧
          markedFillingEvent A W (n + 1) j (fun _ => univ) ⊆
            markedFillingEvent A T n i (fun _ => univ) ∧
          μ (markedFillingEvent A W (n + 1) j (fun _ => univ)) =
            μ (markedFillingEvent A T n i (fun _ => univ)) *
              ENNReal.ofReal (daughterBranchWeight p b z a) := by
      obtain ⟨ha, hy, hw⟩ := daughterOutcome_data (b := b) hz a
      have ha' : off a < (replacementPerimeters c.length (e a)).length := by
        simpa only [hc] using ha
      let l : Fin (replacementPerimeters c.length (e a)).length := ⟨off a, ha'⟩
      have he : 0 < boltzmann c.length (outcomeEvent c.length k (e a)) := by
        rw [hc]
        apply outcome_pos (b := b) (k := k) _ hz a
        change k < c.length at hk
        rwa [hc] at hk
      obtain ⟨W, _, hWp, hs, hcp, j, hj, _, hm⟩ :=
        exists_marked_successor A T n i hk hn' (e a) he l U hU
      have hyv : (replacementPerimeters c.length (e a))[l] = b + daughterChild p z a := by
        change (replacementPerimeters c.length (e a))[off a]'ha' = _
        rw [List.getElem_of_eq (show replacementPerimeters c.length (e a) =
          replacementPerimeters (b + z) (e a) by rw [hc])]
        exact hy
      obtain ⟨hsub, hmass⟩ := hm (fun _ => univ)
      refine ⟨W, j, hWp.trans hTp, hs, hcp, hj, hsub, ?_⟩
      change U T.perimeter _ = U T.perimeter _ * ENNReal.ofReal
        (eventWeight c.length (e a) *
          (cycleWeight (replacementPerimeters c.length (e a))[l] / cycleWeight c.length))
        at hmass
      rw [hTp, hyv, hc, hw] at hmass
      exact hmass
    choose W j hWp hpre hcp hj hsub hmass using hex
    let V (a : DaughterBranch p) := markedFillingEvent A (W a) (n + 1) (j a) (fun _ => univ)
    refine ⟨V, fun a => ?_, fun a a' hne => ?_, fun a => ⟨hsub a, (hmass a).ge, ?_⟩⟩
    · simpa only [V, μ, hWp a] using marked_univ_null A (W a) _ (j a) U hU
    · apply Disjoint.aedisjoint
      apply Set.disjoint_left.mpr
      intro X hX hX'
      have h := (costPairs_eq_of_same reachableRegions hX.1).trans
        (costPairs_eq_of_same reachableRegions hX'.1).symm
      rw [hcp a, hcp a'] at h
      exact hne (daughterOutcome_injective hp (by omega) (hstate.step_injective h))
    · have hcont {y : ℕ} {L R : List ℕ}
          (hl : childLengths (b + z) (e a) = L ++ (b + y) :: R)
          (hi : off a = L.length) (hsmall : ∀ q ∈ L ++ R, q < 3 * p) (hy : y ≤ z + 1) :
          ready fuel y (V a) := by
        refine ⟨W a, n + 1, j a, hWp a, by omega, ?_, rfl⟩
        rw [hcp a]
        have hh := hstate.continue hp (by omega) hy (e a) hl hsmall
        rwa [← hi, ← hj a] at hh
      rcases a with u | (⟨k, flip⟩ | ⟨k, flip⟩)
      · exact hcont (L := []) (R := []) rfl rfl (by simp) le_rfl
      · have hk := Finset.mem_range.mp k.prop
        have ha : b + z - k.val = b + (z - k.val) := by omega
        have hb : b + z - 1 - k.val + 1 = b + (z - k.val) := by omega
        have hh : b + z - (b + z - 1 - k.val) = k.val + 1 := by omega
        cases flip
        · exact hcont (L := [k.val + 1]) (R := [])
            (by simp [e, daughterOutcome, childLengths, ha]) rfl (by simp; omega) (by omega)
        · exact hcont (L := []) (R := [k.val + 1])
            (by simp [e, daughterOutcome, childLengths, hb, hh]) rfl (by simp; omega) (by omega)
      · let a : DaughterBranch p := .inr (.inr (k, flip))
        change μ (V a) * ENNReal.ofReal γ ≤ μ (V a ∩ E)
        have hk := Finset.mem_Ico.mp k.prop
        let child : ℕ := if flip then 1 else 0
        have hchild : (childLengths (b + z) (e a))[child]? = some (k.val + 1) := by
          cases flip
          · rfl
          · simp [child, e, a, daughterOutcome, childLengths,
              show b + z - (b + z - 1 - k.val) = k.val + 1 by omega]
        obtain ⟨y, hy⟩ := hstate.child_position (e a) hchild
        rw [← hcp a] at hy
        have hidx : i.val + child < (A.costPairs (W a) (n + 1)).length :=
          (List.getElem?_eq_some_iff.mp hy).choose
        let l : Fin (A.explore (W a) (n + 1)).holes.length :=
          ⟨i.val + child, (costPairs_length A (W a) (n + 1)) ▸ hidx⟩
        have hl : (A.explore (W a) (n + 1)).holes[l].length = k.val + 1 := by
          rw [← holeCostPair_fst]
          exact congrArg Prod.fst (Option.some.inj ((pair_at l).symm.trans hy))
        have hdif : l ≠ j a := by
          intro h
          have h' := congrArg Fin.val h
          rw [hj a] at h'
          cases flip <;> simp [l, child, off, a, daughterOutcome] at h'
        have hlocal := marked_boundary_volume_success A (W a) (n + 1) s r h (j a) l hdif U hU
          (by rw [hl]; exact hB _ (by omega) (by omega))
        have hbudget (x : ℕ × ℝ) (hx : x ∈ A.costPairs (W a) (n + 1)) :
            x.2 + 1 ≤ (r : ℝ) := by
          rw [hcp a] at hx
          have ht' : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
          apply (add_le_add_left (hstate.stop_cost hp (by omega) _ x hx) 1).trans
          refine le_trans ?_ hr
          rw [add_assoc]
          have hnum : 2 * (n : ℝ) + 16 * (p : ℝ) ≤ 2 * (N : ℝ) + 16 * (p : ℝ) :=
            by linarith
          have hden : 0 ≤ 16 * (p : ℝ) := by positivity
          rw [show (1 : ℝ) + 1 = 2 by norm_num]
          exact add_le_add_left (div_le_div_of_nonneg_right hnum hden) 2
        have hh := hlocal (fun V hV D hD => stopped_height
          (layersAlgorithm_isLayers reachableRegions (3 * (p : ℝ))) hV hbudget
          (List.mem_of_getElem? hD))
        simpa only [μ, V, E, hWp a] using hh
  have hq : 1 ≤ q₀ := by dsimp [q₀]; omega
  have : IsProbabilityMeasure μ := (hU _ hq).1
  have : IsProbabilityMeasure (boltzmann q₀) := boltzmannProbability _ hq
  obtain ⟨T, hT⟩ := (BoltzmannProbability.ae_finite_perimeter q₀).exists
  let i : Fin (A.explore T 0).holes.length := ⟨0, by simp [PeelingAlgorithm.explore, start]⟩
  let S := markedFillingEvent A T 0 i (fun _ => univ)
  have hS : ready N (32 * p) S := by
    refine ⟨T, 0, i, hT.2, by simp, ?_, rfl⟩
    change FrozenTrialState p b (32 * p) 0 0 [(T.boundary.length, 0)]
    rw [length_boundary, hT.2]
    exact frozenTrialState_start p b
  have hfull : μ S = 1 := by
    apply (mem_ae_iff_prob_eq_one₀ ?_).mp
    · filter_upwards [ae_exists_marked_history A 0 q₀ hq U hU] with V hV
      obtain ⟨x, j, hj⟩ := hV
      have hx : (Quotient.out x).val.perimeter = q₀ := (Quotient.out x).property.2
      have hs : (A.explore (Quotient.out x).val 0).Same (A.explore T 0) :=
        (start_same_iff _ _).mpr (hx.trans hT.2.symm)
      have hj₀ : j.val = i.val := by
        have hj' := j.isLt
        change j.val < 1 at hj'
        change j.val = 0
        omega
      change V ∈ markedFillingEvent A T 0 i (fun _ => univ)
      rw [← marked_filling_congr A hs hj₀]
      exact hj
    · simpa only [μ, S, hT.2] using marked_univ_null A T 0 i U hU
  have hh := daughter_history_lower (μ := μ) (E := E) (ENNReal.ofReal γ) ready hstep _ _ _ hS
  simpa only [hfull, one_mul, μ, E] using (hh.trans (measure_mono inter_subset_right))

end LemmaH2
end PlanarMapsGrowthFragmentations
