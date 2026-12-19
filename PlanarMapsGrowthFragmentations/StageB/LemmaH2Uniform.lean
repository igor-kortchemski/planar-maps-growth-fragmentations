/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2FrozenRun
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Radial

/-!
# A uniform volume trial from a fresh UIPT boundary
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Infinite Proposition3Finite WithHoles

/-- A test of the map in the marked hole on an otherwise unrestricted marked history. -/
def markedTest (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (C : Set Triangulation) : Set Triangulation :=
  markedFillingEvent A T n j (fun i => if i = j.val then C else univ)

theorem markedTest_mass (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (U : ℕ → Measure Triangulation)
    (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) {C : Set Triangulation} (hC : MeasurableSet C) :
    U T.perimeter (markedTest A T n j C) =
      U T.perimeter (markedFillingEvent A T n j (fun _ => univ)) *
        U (A.explore T n).holes[j].length C := by
  classical
  let B (i : ℕ) := if i = j.val then C else univ
  have hm (i : ℕ) : MeasurableSet (B i) := by
    unfold B
    split
    · exact hC
    · exact MeasurableSet.univ
  have hd := marked_filling_density A T n j U hU B hm
  rw [marked_filling_univ A T n j U hU]
  refine hd.trans ?_
  congr 1
  rw [Finset.prod_eq_single j]
  · simp [B]
  · intro i _ hi
    have hpos : 1 ≤ (A.explore T n).holes[i].length :=
      List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
        _ (List.getElem_mem i.isLt))
    have := boltzmannProbability _ hpos
    simp [B, hi, show i.val ≠ j.val from fun he => hi (Fin.ext he)]
  · simp

theorem markedTest_subset (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) {C D : Set Triangulation} (h : C ⊆ D) :
    markedTest A T n j C ⊆ markedTest A T n j D := by
  intro V hV
  refine ⟨hV.1, fun k b hb => ?_⟩
  obtain ⟨W, hW, hf⟩ := hV.2 k b hb
  refine ⟨W, ?_, hf⟩
  by_cases hk : k = j.val
  · simp only [hk, ite_true] at hW ⊢
    exact ⟨h hW.1, hW.2⟩
  · simpa only [ite_eq_right hk] using hW

theorem markedTest_univ (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) :
    markedTest A T n j univ = markedFillingEvent A T n j (fun _ => univ) := by
  unfold markedTest
  congr 1
  funext k
  split <;> rfl

theorem markedTest_null (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j : Fin (A.explore T n).holes.length) (U : ℕ → Measure Triangulation)
    (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) {C : Set Triangulation} (hC : MeasurableSet C) :
    NullMeasurableSet (markedTest A T n j C) (U T.perimeter) := by
  unfold markedTest markedFillingEvent
  apply nullMeasurableSet_uipt_fillingEvent A T n U hU
  intro i
  by_cases hi : i = j.val
  · simp only [hi, ite_true]
    exact hC.inter measurableSet_infiniteDarts
  · simp [hi]

theorem markedTest_filling {A : PeelingAlgorithm} {T V : Triangulation} {n : ℕ}
    {j : Fin (A.explore T n).holes.length} {C : Set Triangulation}
    (hV : V ∈ markedTest A T n j C) :
    ∃ b, (A.explore V n).holes[j.val]? = some b ∧
      ∃ W ∈ C, ¬ Finite W.Dart ∧ V.IsFilling b W := by
  have hj : j.val < (A.explore V n).holes.length := (same_hole_count hV.1) ▸ j.isLt
  have hb := List.getElem?_eq_getElem (l := (A.explore V n).holes) hj
  obtain ⟨W, hW, hf⟩ := hV.2 j.val _ hb
  simp only [ite_true, mem_inter_iff, mem_ofPred_eq] at hW
  exact ⟨_, hb, W, hW.1, hW.2, hf⟩

private theorem marked_large_boundary_volume (A : PeelingAlgorithm) (T : Triangulation)
    (n s r h : ℕ) (j : Fin (A.explore T n).holes.length)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    {a : ℝ≥0∞}
    (ha : a ≤ U (A.explore T n).holes[j].length (boundaryVolumeSmall h s)ᶜ)
    (hbound : ∀ V, (A.explore T n).Same (A.explore V n) →
      ∀ C : List V.Dart, (A.explore V n).holes[j.val]? = some C →
        ∀ d ∈ C, V.height (V.origin d) ≤ r) :
    let S := markedFillingEvent A T n j (fun _ => univ)
    U T.perimeter S * a ≤ U T.perimeter (S ∩ (boundaryVolumeSmall (r + h) s)ᶜ) := by
  intro S
  let C := (boundaryVolumeSmall h s)ᶜ
  have hS : S = markedTest A T n j univ := (markedTest_univ A T n j).symm
  conv_rhs => rw [hS]
  refine (mul_le_mul_right ha _).trans
    ((markedTest_mass A T n j U hU (measurableSet_boundaryVolumeSmall h s).compl).ge.trans
      (measure_mono ?_))
  intro V (hV : V ∈ markedTest A T n j C)
  refine ⟨markedTest_subset A T n j (subset_univ _) hV, fun hbad => ?_⟩
  obtain ⟨b, hb, W, hW, _, hf⟩ := markedTest_filling hV
  have hr := explore_reachable A V n
  obtain ⟨_, hR⟩ := reachableRegions V _ hr
  have he := hR.encloses (valid_of_reachable hr).external (List.mem_of_getElem? hb)
  exact hW ((filling_boundary_volume_le he hf (hbound V hV.1 b hb)).trans hbad)

private def ascentStop (A : PeelingAlgorithm) (r m : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  (∃ c ∈ (A.explore T n).holes, m ≤ c.length) ∧
    (∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, T.height (T.origin d) ≤ r) ∧
    ∀ j < n, (∀ c ∈ (A.explore T j).holes, c.length < m) ∧
      ¬ (∀ c ∈ (A.explore T j).holes, ∀ d ∈ c, r ≤ T.height (T.origin d))

private theorem ascentStop_transport {A : PeelingAlgorithm} (hA : A.IsLayers)
    {r m n : ℕ} {T V : Triangulation} (hs : (A.explore T n).Same (A.explore V n))
    (h : ascentStop A r m T n) : ascentStop A r m V n := by
  classical
  refine ⟨?_, frontier_heights_transport hA hs (P := (· ≤ r)) h.2.1, fun k hk => ?_⟩
  · obtain ⟨c, hc, hm⟩ := h.1
    obtain ⟨f, hf⟩ := hs
    exact ⟨c.map (across f), mapped_hole_mem hf hc, by simpa using hm⟩
  · have hs' := explore_same_of_le reachableRegions A hs k hk.le
    have hs'' := same_symm (valid_of_reachable (explore_reachable A T k))
      (valid_of_reachable (explore_reachable A V k)) hs'
    refine ⟨?_, fun hv => (h.2.2 k hk).2 (frontier_heights_transport hA hs'' hv)⟩
    obtain ⟨f, hf⟩ := hs''
    intro c hc
    simpa using (h.2.2 k hk).1 (c.map (across f)) (mapped_hole_mem hf hc)

theorem boundaryVolumeSmall_antitone (s : ℕ) : Antitone (boundaryVolumeSmall · s) := by
  intro r R hr T hT
  exact (Set.ncard_le_ncard (fun x hx => hx.trans hr) (finite_height_le T.perimeter_pos R)).trans hT

set_option maxHeartbeats 800000 in
/-- Uniform success of the stopped block under a UIPT of any positive perimeter. -/
theorem uniform_boundary_volume :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (U : ℕ → Measure Triangulation), (∀ p, 1 ≤ p → IsUIPT p (U p)) →
      ∀ p s : ℕ, 1 ≤ p → 1 ≤ s →
        U p (boundaryVolumeSmall (L * s) s) ≤ ENNReal.ofReal (1 - δ) := by
  classical
  obtain ⟨L, H, hL, hH, c, hc, hfill⟩ := largeFilling_probability
  obtain ⟨ε, K, hε, hK, hwalk⟩ := daughter_spine_horizon
  obtain ⟨J, hJ, hsearch⟩ := first_large_near_boundary_positive
  let B : ℕ := ⌈6 * J * (L : ℝ)⌉₊
  let D : ℕ := ⌈K * (L : ℝ) / 8 + 3⌉₊
  let β := min 1 (min c (ε * c))
  let δ := β / 2
  have hβ : 0 < β := lt_min (by norm_num) (lt_min hc (mul_pos hε hc))
  have hβ₁ : β ≤ 1 := min_le_left _ _
  refine ⟨B + D + 4 * H, by omega, δ, by dsimp [δ]; positivity, by dsimp [δ]; linarith,
    fun U hU p s hp hs => ?_⟩
  let A := layersAlgorithm reachableRegions 0
  have hA : A.IsLayers := layersAlgorithm_isLayers reachableRegions 0
  let l := L * s
  let x := l ^ 2
  let m := 32 * x
  let r := B * s
  let E := (boundaryVolumeSmall ((B + D + 4 * H) * s) s)ᶜ
  let G := firstLargeNearBoundary A r m
  have hl : 1 ≤ l := Nat.mul_pos hL hs
  have hx : 1 ≤ x := Nat.pow_pos hl
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hsc : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlc : (0 : ℝ) < l := by exact_mod_cast hl
  have hxc : (x : ℝ) = (l : ℝ) ^ 2 := by simp [x]
  have hmc : (m : ℝ) = 32 * (l : ℝ) ^ 2 := by simp [m, hxc]
  have hr : ⌈J * √(m : ℝ)⌉₊ ≤ r := by
    apply Nat.ceil_le.mpr
    rw [hmc, Real.sqrt_mul (by norm_num), Real.sqrt_sq hlc.le]
    have h6 : √(32 : ℝ) ≤ 6 := (Real.sqrt_le_iff).mpr (by norm_num)
    have hB := Nat.le_ceil (6 * J * (L : ℝ))
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hJ.le) hlc.le
    have h₂ := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ s)
    have he : J * 6 * (l : ℝ) = 6 * J * (L : ℝ) * s := by simp [l]; ring
    rw [he] at h₁
    calc
      J * (√(32 : ℝ) * (l : ℝ)) = J * √(32 : ℝ) * (l : ℝ) := by ring
      _ ≤ (B : ℝ) * s := h₁.trans h₂
      _ = (r : ℝ) := by simp [r]
  have hG : ENNReal.ofReal (1 / 2) ≤ U p G := by
    refine (hsearch A hA m p hm hp U hU).trans (measure_mono ?_)
    rintro T ⟨n, hb, hh, hpre⟩
    exact ⟨n, hb, fun c hc d hd => (hh c hc d hd).trans hr,
      fun k hk => ⟨(hpre k hk).1, fun hw => (hpre k hk).2
        (fun c hc d hd => hr.trans (hw c hc d hd))⟩⟩
  obtain ⟨N, hN, hw⟩ := hwalk x hx
  have hN' : (N : ℝ) ≤ K * (l : ℝ) ^ 3 := by
    rw [hxc, ← Real.rpow_natCast_mul hlc.le] at hN
    norm_num at hN
    exact hN
  have hd : (2 * (N : ℝ) + 16 * (x : ℝ)) / (16 * (x : ℝ)) + 2 ≤ (D * s : ℕ) := by
    have hpos : (0 : ℝ) < x := by exact_mod_cast hx
    have hden : 0 < 16 * (x : ℝ) := by positivity
    have he : (2 * (N : ℝ) + 16 * (x : ℝ)) / (16 * (x : ℝ)) ≤ K * l / 8 + 1 := by
      apply (div_le_iff₀ hden).mpr
      rw [hxc]
      nlinarith
    have hd' := mul_le_mul_of_nonneg_right (Nat.le_ceil (K * (L : ℝ) / 8 + 3))
      (show (0 : ℝ) ≤ s by positivity)
    push_cast
    refine (add_le_add_left he 2).trans ?_
    have hl' : (l : ℝ) = L * (s : ℝ) := by simp [l]
    rw [hl']
    nlinarith
  have hblock : U p G * ENNReal.ofReal β ≤ U p E := by
    refine marked_first_history_lower A p hp U hU
      (measurableSet_boundaryVolumeSmall _ _).compl.nullMeasurableSet
      _ (ascentStop A r m) (ae_of_all _ fun _ ht => ht)
      (fun _ _ _ hs => ascentStop_transport hA hs) ?_
    intro n history j ht _
    let T := (Quotient.out history).val
    have hTp : T.perimeter = p := (Quotient.out history).property.2
    let S := markedFillingEvent A T n j (fun _ => univ)
    change U p S * ENNReal.ofReal β ≤ U p (S ∩ E)
    obtain ⟨c₀, hc₀, hbig⟩ := ht.1
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc₀
    let i : Fin (A.explore T n).holes.length := ⟨k, hk⟩
    have hi : m ≤ (A.explore T n).holes[i].length := by
      change m ≤ (A.explore T n).holes[k].length
      exact hbig.trans_eq (congrArg List.length hkc.symm)
    have hh (V : Triangulation) (hv : (A.explore T n).Same (A.explore V n)) :=
      frontier_heights_transport hA hv (P := (· ≤ r)) ht.2.1
    by_cases hij : i = j
    · have hq : (A.explore T n).holes[j].length - m + 32 * x =
          (A.explore T n).holes[j].length := by
        have he := congrArg (fun k : Fin (A.explore T n).holes.length =>
          (A.explore T n).holes[k].length) hij
        exact Nat.sub_add_cancel (hi.trans_eq he)
      have hB : ∀ q : ℕ, x ≤ q → q ≤ 2 * x + 1 →
          ENNReal.ofReal c ≤ boltzmann q (largeFilling q (s ^ 4) (H * s)) :=
        fun q hq hq' => hfill s q hs hq (show q ≤ 3 * x by omega)
      have hdau := frozen_daughter_volume hx hd U hU (b := (A.explore T n).holes[j].length - m) hB
      rw [hq] at hdau
      have hlocal := marked_large_boundary_volume A T n s r (D * s + H * s) j U hU hdau
        (fun V hv C hC => hh V hv C (List.mem_of_getElem? hC))
      rw [hTp] at hlocal
      refine (mul_le_mul_right ?_ _).trans (hlocal.trans (measure_mono ?_))
      · calc
          ENNReal.ofReal β ≤ ENNReal.ofReal (ε * c) :=
            ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _) (min_le_right _ _))
          _ = ENNReal.ofReal ε * ENNReal.ofReal c := ENNReal.ofReal_mul hε.le
          _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw _)) _
      · exact inter_subset_inter_right _ (compl_subset_compl.mpr
          (boundaryVolumeSmall_antitone s (by dsimp [r]; ring_nf; omega)))
    · have hn : 0 < n := by
        by_contra! h
        have hn := Nat.eq_zero_of_le_zero h
        have hi' := i.isLt
        have hj' := j.isLt
        have hlen : (A.explore T n).holes.length = 1 := by
          simp [hn, PeelingAlgorithm.explore, start]
        change i.val < (A.explore T n).holes.length at hi'
        change j.val < (A.explore T n).holes.length at hj'
        have hi₀ := hi'.trans_le hlen.le
        have hj₀ := hj'.trans_le hlen.le
        exact hij (Fin.ext (by omega))
      have hstart : T.perimeter < m := by
        change ascentStop A r m T n at ht
        have hpre := (ht.2.2 0 hn).1 T.boundary (by simp [PeelingAlgorithm.explore, start])
        simpa [length_boundary] using hpre
      have hme : (A.explore T n).holes[i].length = m :=
        first_large_perimeter_eq A hstart (fun k hk => (ht.2.2 k hk).1)
          (List.getElem_mem i.isLt) hi
      have hb₁ : (L * (4 * s)) ^ 2 ≤ m := by dsimp [m, x, l]; ring_nf; omega
      have hb₂ : m ≤ 3 * (L * (4 * s)) ^ 2 := by dsimp [m, x, l]; ring_nf; omega
      have hb := hfill (4 * s) m (by omega) hb₁ hb₂
      have hc' : ENNReal.ofReal c ≤ boltzmann (A.explore T n).holes[i].length
            (largeFilling (A.explore T n).holes[i].length (s ^ 4) (4 * H * s)) := by
        rw [hme]
        refine hb.trans (measure_mono ?_)
        rintro V ⟨hf, hp, hn, hh⟩
        refine ⟨hf, hp, (Nat.pow_le_pow_left (show s ≤ 4 * s by omega) 4).trans_lt hn, ?_⟩
        simpa [mul_assoc, mul_comm, mul_left_comm] using hh
      have hlocal := marked_boundary_volume_success A T n s r (4 * H * s) j i hij U hU hc'
        (fun V hv C hC => hh V hv C (List.mem_of_getElem? hC))
      rw [hTp] at hlocal
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (le_trans (min_le_right _ _) (min_le_left _ _))) _).trans
        (hlocal.trans (measure_mono (inter_subset_inter_right _ (compl_subset_compl.mpr ?_))))
      exact boundaryVolumeSmall_antitone s (by dsimp [r]; ring_nf; omega)
  have hsuc : ENNReal.ofReal δ ≤ U p E := by
    have he : δ = (1 / 2 : ℝ) * β := by dsimp [δ]; ring
    rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_left hG _).trans hblock
  have := (hU p hp).1
  have hmeas := measurableSet_boundaryVolumeSmall ((B + D + 4 * H) * s) s
  have hsuc' := hsuc
  rw [show E = (boundaryVolumeSmall ((B + D + 4 * H) * s) s)ᶜ by rfl,
    prob_compl_eq_one_sub hmeas] at hsuc'
  rw [ENNReal.ofReal_sub 1 (by dsimp [δ]; positivity), ENNReal.ofReal_one]
  have hprob : U p (boundaryVolumeSmall ((B + D + 4 * H) * s) s) ≤ 1 := prob_le_one
  rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top hprob]
  exact tsub_le_tsub_left hsuc' 1

end LemmaH2
end PlanarMapsGrowthFragmentations
