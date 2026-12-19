/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessExtinction
public import PlanarMapsGrowthFragmentations.Limit.GenerationsExtinction

/-!
# Uniform remaining lifetimes of the early daughter families
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open Generations LampertiPath CellScale

/-- The sum of the generation bounds on the lifetimes in one daughter family. -/
noncomputable def familyAbsorptionBudget (A : Ulam → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  open Classical in
  ∑' n : ℕ, ⨆ u : generation n, if u.1.getLast? = some j then A u else 0

/-- At each positive threshold only finitely many daughter families can exceed the
corresponding duration budget. -/
theorem finite_large_familyBudget {A : Ulam → ℝ≥0∞}
    (hs : (∑' n, ⨆ u : generation n, A u) ≠ ⊤)
    (hf : ∀ n, (∑' u : generation n, A u ^ 5) ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    {j | ε ≤ familyAbsorptionBudget A j}.Finite := by
  classical
  let G (n : ℕ) := ⨆ u : generation n, A u
  obtain ⟨b, hb, hbε⟩ := exists_between hε
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hs)).2 b hb)
  let d : ℝ≥0∞ := (ε - b) / (S.card + 1)
  have hdpos : 0 < d := ENNReal.div_pos (tsub_pos_of_lt hbε).ne'
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  let L (n : ℕ) : Set (generation n) := {u | d ^ 5 ≤ A u ^ 5}
  have hL (n : ℕ) : (L n).Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hf n) (pow_ne_zero _ hdpos.ne')
  let F : Set (Option ℕ) := ⋃ n ∈ (S : Set ℕ), (fun u : generation n => u.1.getLast?) '' L n
  have hF : F.Finite := S.finite_toSet.biUnion fun n _ => (hL n).image _
  apply (hF.preimage (fun _ _ _ _ h => Option.some.inj h)).subset
  intro j hj
  by_contra hnot
  have hj' : some j ∉ F := hnot
  let B (n : ℕ) := ⨆ u : generation n, if u.1.getLast? = some j then A u else 0
  have hBG (n : ℕ) : B n ≤ G n := by
    refine iSup_le fun u => ?_
    split_ifs
    · exact le_iSup (fun u : generation n => A u) u
    · exact bot_le
  have hBd (n : ℕ) (hn : n ∈ S) : B n ≤ d := by
    refine iSup_le fun u => ?_
    split_ifs with he
    · have hnotL : u ∉ L n := fun hu => hj' (mem_iUnion₂.mpr ⟨n, hn, u, hu, he⟩)
      have hul : A u ^ 5 < d ^ 5 := lt_of_not_ge hnotL
      exact (le_of_not_gt fun h => hul.not_ge (pow_le_pow_left' h.le _))
    · exact bot_le
  have htail : (∑' n : ↥(↑S : Set ℕ)ᶜ, B n) < b :=
    (ENNReal.tsum_le_tsum (fun n : ↥(↑S : Set ℕ)ᶜ => hBG n)).trans_lt (hS S le_rfl)
  have hsum : (∑ n ∈ S, B n) ≤ ε - b := by
    calc
      _ ≤ ∑ _n ∈ S, d := Finset.sum_le_sum hBd
      _ = (S.card : ℝ≥0∞) * d := by simp
      _ ≤ (S.card + 1 : ℝ≥0∞) * d := by gcongr; exact le_self_add
      _ = ε - b := by
        dsimp only [d]
        rw [mul_comm, ENNReal.div_mul_cancel]
        · exact (by positivity : 0 < (S.card : ℝ≥0∞) + 1).ne'
        · exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
  change ε ≤ ∑' n, B n at hj
  rw [← ENNReal.sum_add_tsum_compl S B] at hj
  have hεtop : ε ≠ ⊤ := by
    apply ne_top_of_le_ne_top hs
    exact hj.trans ((le_of_eq (ENNReal.sum_add_tsum_compl S B)).trans
      (ENNReal.tsum_le_tsum hBG))
  have htotal : (∑ n ∈ S, B n) + (∑' n : ↥(↑S : Set ℕ)ᶜ, B n) < ε := by
    calc
      _ ≤ (ε - b) + (∑' n : ↥(↑S : Set ℕ)ᶜ, B n) := add_le_add_left hsum _
      _ < (ε - b) + b := ENNReal.add_lt_add_left (ne_top_of_le_ne_top hεtop tsub_le_self) htail
      _ = ε := tsub_add_cancel_of_le hbε.le
  exact htotal.not_ge hj

private theorem absorption_spec {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) :
    ∃ T : ℝ≥0, absorptionTime f = T ∧ (∀ t ≥ T, f t = 0) := by
  obtain ⟨T, -, hpos, hzero, -⟩ := hf.2.2.2.1
  refine ⟨T, ?_, hzero⟩
  rw [absorptionTime, show {t | f t = 0} = Ici T by
    ext t
    exact ⟨fun ht => le_of_not_gt (fun h => (hpos t h).ne' ht), fun ht => hzero t ht⟩,
    csInf_Ici]

private theorem jumpTime_le_absorption {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) (j : ℕ) :
    jumpTime f j ≤ ENNReal.ofReal (absorptionTime f) := by
  obtain ⟨T, hT, hzero⟩ := absorption_spec hf
  obtain ⟨t, ht⟩ := exists_isRankedJump hf.2.1 hzero hf.2.2.2.2.2 j
  rw [jumpTime_of_isRankedJump hf.2.1 hzero ht, hT, ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe]
  exact le_of_not_gt fun h => (drop_eq_zero_of_absorbed hzero h ▸ ht.1).false

private theorem death_le_familyBudget {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell γ c y u)) (j : ℕ) (v : Ulam) :
    let A (u : Ulam) := ENNReal.ofReal (absorptionTime (cell γ c y u))
    birthTime γ c y (v ++ [j]) + A (v ++ [j]) ≤
      jumpTime (cell γ c y []) j + familyAbsorptionBudget A j := by
  dsimp only
  classical
  let A (u : Ulam) := ENNReal.ofReal (absorptionTime (cell γ c y u))
  let B (n : ℕ) := ⨆ u : generation n, if u.1.getLast? = some j then A u else 0
  change birthTime γ c y (v ++ [j]) + A (v ++ [j]) ≤
    jumpTime (cell γ c y []) j + ∑' n, B n
  have hA (w : Ulam) : A (w ++ [j]) ≤ B (w.length + 1) := by
    simpa [List.getLast?_append] using
      (le_iSup (fun u : generation (w.length + 1) =>
        if u.1.getLast? = some j then A u else 0) ⟨w ++ [j], by simp⟩)
  have hprefix (w : Ulam) : birthTime γ c y (w ++ [j]) ≤
      jumpTime (cell γ c y []) j + ∑ n ∈ Finset.range (w.length + 1), B n := by
    induction w with
    | nil => simp [birthTime, birthAge]
    | cons i w ih =>
      rw [List.cons_append, birthTime, birthAge, List.length_cons, Finset.sum_range_succ,
        ← add_assoc]
      exact add_le_add ih ((jumpTime_le_absorption (hy (w ++ [j])) i).trans (hA w))
  calc
    _ ≤ (jumpTime (cell γ c y []) j + ∑ n ∈ Finset.range (v.length + 1), B n) +
        B (v.length + 1) := add_le_add (hprefix v) (hA v)
    _ ≤ _ := by
      rw [add_assoc, ← Finset.sum_range_succ]
      exact add_le_add_right (ENNReal.sum_le_tsum _) _

/-- A daughter family's birth time plus its remaining lifetime budget bounds the death
times of all its cells. -/
theorem cellAt_eq_zero_of_familyBudget {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell γ c y u)) (j : ℕ) (v : Ulam) {t : ℝ≥0}
    (ht : jumpTime (cell γ c y []) j + familyAbsorptionBudget
      (fun u => ENNReal.ofReal (absorptionTime (cell γ c y u))) j ≤ (t : ℝ≥0∞)) :
    cellAt γ c y (v ++ [j]) t = 0 := by
  classical
  let u := v ++ [j]
  have h := (death_le_familyBudget hy j v).trans ht
  change birthTime γ c y u + ENNReal.ofReal (absorptionTime (cell γ c y u)) ≤ (t : ℝ≥0∞) at h
  by_cases hb : birthTime γ c y u ≤ (t : ℝ≥0∞)
  · obtain ⟨T, hT, hzero⟩ := absorption_spec (hy u)
    have hfin : birthTime γ c y u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hage : T ≤ t - (birthTime γ c y u).toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_sub, ENNReal.coe_toNNReal hfin]
      apply ENNReal.le_sub_of_add_le_left hfin
      simpa only [hT, ENNReal.ofReal_coe_nnreal] using h
    exact (ite_eq_left hb).trans (hzero _ hage)
  · exact ite_eq_right hb

/-- The fifth powers of absorption times have finite sum in each generation almost surely. -/
theorem ae_finite_generation_absorptionFive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) (hgen : CellGenerationLaw μ ξ (1 / 2) c) :
    ∀ᵐ ω ∂μ, ∀ n, (∑' u : generation n, absorptionFiveMoment ξ (1 / 2) c u.1 ω) ≠ ⊤ := by
  rw [ae_all_iff]
  intro n
  have hm : AEMeasurable (fun ω => ∑' u : generation n,
      absorptionFiveMoment ξ (1 / 2) c u.1 ω) μ :=
    AEMeasurable.tsum fun u => hgen.aemeasurable_absorptionTime_five u.1
  apply (ae_lt_top' hm ?_).mono fun _ h => h.ne
  cases n with
  | zero =>
    rw [lintegral_absorptionFive_generation_zero hgen]
    exact (rootAbsorptionFiveMoment_lt_top hξ hc).ne
  | succ n =>
    rw [lintegral_absorptionFive_generation_succ hξ hgen n]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (rootAbsorptionFiveMoment_lt_top hξ hc).ne

end PlanarMapsGrowthFragmentations.TailAtomless
