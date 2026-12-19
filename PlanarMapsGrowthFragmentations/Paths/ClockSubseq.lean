/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockLocal

/-!
# The subsequence criterion for `J₁` convergence

The local defect is the infimum over clocks of the larger of two capped uniform errors. Caps make
all suprema bounded without assuming càdlàg paths. Vanishing defects recover clocks diagonally,
which proves that convergence of every subsequence along a further subsequence implies `J₁`
convergence of the original sequence.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

private noncomputable def cappedError {ι E : Type*} [PseudoMetricSpace E]
    (u v : ι → E) : ℝ := ⨆ x, min 1 (dist (u x) (v x))

private lemma bddAbove_cappedError {ι E : Type*} [PseudoMetricSpace E]
    (u v : ι → E) : BddAbove (Set.range fun x => min 1 (dist (u x) (v x))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact min_le_left _ _

private lemma cappedError_nonneg {ι E : Type*} [PseudoMetricSpace E] [Nonempty ι]
    (u v : ι → E) : 0 ≤ cappedError u v :=
  le_ciSup_of_le (bddAbove_cappedError u v) (Classical.arbitrary ι)
    (by positivity)

private lemma tendsto_cappedError {ι E : Type*} [PseudoMetricSpace E] [Nonempty ι]
    {F : ℕ → ι → E} {g : ι → E}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, dist (g x) (F n x) < ε) :
    Tendsto (fun n => cappedError (fun x => F n x) g) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  have hnonneg := cappedError_nonneg (fun x => F n x) g
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact (min_le_right _ _).trans (by simpa only [dist_comm] using (hn x).le)

/-- Capped local clock and path error for one choice of clock. -/
private noncomputable def localJ1Cost {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (n : ℕ) (T : ℝ≥0)
    (c : ℝ≥0 ≃o ℝ≥0) : ℝ :=
  max (cappedError (fun t : Iic T => c t) (fun t => t.1))
    (cappedError (fun t : Iic T => f n (c t)) (fun t => g t))

private lemma localJ1Cost_nonneg {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (n : ℕ) (T : ℝ≥0)
    (c : ℝ≥0 ≃o ℝ≥0) : 0 ≤ localJ1Cost f g n T c := by
  apply le_max_of_le_left
  exact cappedError_nonneg _ _

private noncomputable def localJ1Defect {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (n : ℕ) (T : ℝ≥0) : ℝ :=
  ⨅ c : ℝ≥0 ≃o ℝ≥0, localJ1Cost f g n T c

private lemma localJ1Defect_nonneg {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (n : ℕ) (T : ℝ≥0) :
    0 ≤ localJ1Defect f g n T :=
  le_ciInf fun c => localJ1Cost_nonneg f g n T c

private lemma localJ1Defect_le {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (n : ℕ) (T : ℝ≥0)
    (c : ℝ≥0 ≃o ℝ≥0) : localJ1Defect f g n T ≤ localJ1Cost f g n T c := by
  apply ciInf_le _ c
  exact ⟨0, by rintro _ ⟨d, rfl⟩; exact localJ1Cost_nonneg f g n T d⟩

private lemma j1Defect_tendsto {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) (T : ℝ≥0) :
    Tendsto (fun n => localJ1Defect f g n T) atTop (𝓝 0) := by
  obtain ⟨c, hc, hp⟩ := h
  have hclock : Tendsto (fun n => cappedError (fun t : Iic T => c n t)
      (fun t => t.1)) atTop (𝓝 0) := by
    apply tendsto_cappedError
    have hu : TendstoUniformlyOn (fun n t => c n t) id atTop (Iic T) :=
      hc.tendstoUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff] at hu
    intro ε hε
    filter_upwards [hu ε hε] with n hn t
    exact hn t t.2
  have hpath : Tendsto (fun n => cappedError (fun t : Iic T => f n (c n t))
      (fun t => g t)) atTop (𝓝 0) := by
    apply tendsto_cappedError
    have hu := hp T
    rw [Metric.tendstoUniformlyOn_iff] at hu
    intro ε hε
    filter_upwards [hu ε hε] with n hn t
    exact hn t t.2
  have hcost : Tendsto (fun n => localJ1Cost f g n T (c n)) atTop (𝓝 0) := by
    simpa only [localJ1Cost, max_self] using hclock.max hpath
  exact squeeze_zero (fun n => localJ1Defect_nonneg f g n T)
    (fun n => localJ1Defect_le f g n T (c n)) hcost


private lemma j1_of_eventually_exists_cost {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (h : ∀ ε > 0, ∀ T : ℝ≥0, ∀ᶠ n in atTop,
      ∃ c : ℝ≥0 ≃o ℝ≥0, localJ1Cost f g n T c < ε) :
    J1TendstoWithLocalClock f g := by
  classical
  let Q : ℕ → ℕ → Prop := fun n k => k = 0 ∨ ∃ c : ℝ≥0 ≃o ℝ≥0,
    localJ1Cost f g n (k : ℝ≥0) c < 1 / (k + 1 : ℝ)
  have hQzero (n : ℕ) : Q n 0 := Or.inl rfl
  have hQeventual : ∀ k : ℕ, ∀ᶠ n in atTop, Q n (k + 1) := by
    intro k
    apply (h (1 / (k + 1 + 1 : ℝ)) (by positivity) (k + 1 : ℝ≥0)).mono
    intro n hn
    exact Or.inr (by simpa only [Nat.cast_add, Nat.cast_one] using hn)
  let K : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  have hKspec (n : ℕ) : Q n (K n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (hQzero n)
  have hKtop : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro k
    by_cases hk : k = 0
    · exact Eventually.of_forall fun n => by simp [hk]
    · filter_upwards [hQeventual (k - 1), eventually_ge_atTop k] with n hn hkn
      have hn' : Q n k := by simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] using hn
      exact Nat.le_findGreatest hkn hn'
  let c : ℕ → ℝ≥0 ≃o ℝ≥0 := fun n =>
    if hn : ∃ d : ℝ≥0 ≃o ℝ≥0,
        localJ1Cost f g n (K n : ℝ≥0) d < 1 / (K n + 1 : ℝ)
    then Classical.choose hn else OrderIso.refl _
  have hcost (n : ℕ) (hn : 0 < K n) :
      localJ1Cost f g n (K n : ℝ≥0) (c n) < 1 / (K n + 1 : ℝ) := by
    have hex : ∃ d : ℝ≥0 ≃o ℝ≥0,
        localJ1Cost f g n (K n : ℝ≥0) d < 1 / (K n + 1 : ℝ) :=
      (hKspec n).resolve_left (Nat.pos_iff_ne_zero.mp hn)
    simp only [c, dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨c, ?_, ?_⟩ <;>
    intro T <;>
    rw [Metric.tendstoUniformlyOn_iff] <;>
    intro ε hε
  · have hrecip : Tendsto (fun n => 1 / (K n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hKtop
    have hKreal : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hKtop
    filter_upwards [Metric.tendsto_nhds.mp hrecip (min ε 1) (lt_min hε zero_lt_one),
      hKreal.eventually_ge_atTop ((T : ℝ) + 1)] with n hn hKT t ht
    have hKpos : 0 < K n := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
      have hreal : (1 : ℝ) ≤ (K n : ℝ) :=
        (by linarith : (1 : ℝ) ≤ (T : ℝ) + 1).trans hKT
      have hnat : 1 ≤ K n := by exact_mod_cast hreal
      omega
    have hTK : T ≤ (K n : ℝ≥0) := by
      exact_mod_cast (by linarith : (T : ℝ) ≤ (K n : ℝ))
    have hn' : 1 / (K n + 1 : ℝ) < min ε 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 1 / (K n + 1 : ℝ))] at hn
      exact hn
    have hcap : min 1 (dist (c n t) t) < 1 / (K n + 1 : ℝ) := by
      calc
        _ ≤ ⨆ x : Iic (K n : ℝ≥0), min 1 (dist (c n x) x.1) :=
          le_ciSup (bddAbove_cappedError _ _) ⟨t, Set.mem_Iic.mpr (Set.mem_Iic.mp ht |>.trans hTK)⟩
        _ ≤ localJ1Cost f g n (K n : ℝ≥0) (c n) := le_max_left _ _
        _ < 1 / (K n + 1 : ℝ) := hcost n hKpos
    have hdist1 : dist (c n t) t < 1 := by
      by_contra! hd
      rw [min_eq_left hd] at hcap
      exact (not_lt_of_ge (min_le_right ε 1)) (hcap.trans hn')
    have hraw : min 1 (dist (c n t) t) = dist (c n t) t := min_eq_right hdist1.le
    rw [hraw] at hcap
    exact (by simpa only [id_eq, dist_comm] using hcap.trans (hn'.trans_le (min_le_left _ _)))
  · have hrecip : Tendsto (fun n => 1 / (K n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hKtop
    have hKreal : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hKtop
    filter_upwards [Metric.tendsto_nhds.mp hrecip (min ε 1) (lt_min hε zero_lt_one),
      hKreal.eventually_ge_atTop ((T : ℝ) + 1)] with n hn hKT t ht
    have hKpos : 0 < K n := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
      have hreal : (1 : ℝ) ≤ (K n : ℝ) :=
        (by linarith : (1 : ℝ) ≤ (T : ℝ) + 1).trans hKT
      have hnat : 1 ≤ K n := by exact_mod_cast hreal
      omega
    have hTK : T ≤ (K n : ℝ≥0) := by
      exact_mod_cast (by linarith : (T : ℝ) ≤ (K n : ℝ))
    have hn' : 1 / (K n + 1 : ℝ) < min ε 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 1 / (K n + 1 : ℝ))] at hn
      exact hn
    have hcap : min 1 (dist (f n (c n t)) (g t)) < 1 / (K n + 1 : ℝ) := by
      calc
        _ ≤ ⨆ x : Iic (K n : ℝ≥0), min 1 (dist (f n (c n x)) (g x)) :=
          le_ciSup (bddAbove_cappedError _ _) ⟨t, Set.mem_Iic.mpr (Set.mem_Iic.mp ht |>.trans hTK)⟩
        _ ≤ localJ1Cost f g n (K n : ℝ≥0) (c n) := le_max_right _ _
        _ < 1 / (K n + 1 : ℝ) := hcost n hKpos
    have hdist1 : dist (f n (c n t)) (g t) < 1 := by
      by_contra! hd
      rw [min_eq_left hd] at hcap
      exact (not_lt_of_ge (min_le_right ε 1)) (hcap.trans hn')
    have hraw : min 1 (dist (f n (c n t)) (g t)) = dist (f n (c n t)) (g t) :=
      min_eq_right hdist1.le
    rw [hraw] at hcap
    exact (by simpa only [dist_comm] using hcap.trans (hn'.trans_le (min_le_left _ _)))

/-- Subsequential `J₁` convergence implies convergence of every local defect. -/
private lemma defect_tendsto_of_subseq {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      J1Tendsto (fun n => f (φ (ψ n))) g) (T : ℝ≥0) :
    Tendsto (fun n => localJ1Defect f g n T) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, hj⟩ := h (ns ∘ φ) hnsφ
  exact ⟨φ ∘ ψ, by simpa only [localJ1Defect, localJ1Cost, Function.comp_def] using
        j1Defect_tendsto hj T⟩

end PlanarMapsGrowthFragmentations.K4Clocks


namespace PlanarMapsGrowthFragmentations

/-- Recover `J₁` convergence from eventually existing clocks with uniform global displacement
and compact-window path error. This is a convenient constructive form of the defect argument. -/
theorem j1Tendsto_of_eventually_exists_clock {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (h : ∀ ε > 0, ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∃ c : ℝ≥0 ≃o ℝ≥0,
      (∀ t, dist t (c t) < ε) ∧ ∀ t ∈ Iic T, dist (g t) (f n (c t)) < ε) : J1Tendsto f g := by
  apply j1Tendsto_iff_withLocalClock.mpr
  apply K4Clocks.j1_of_eventually_exists_cost
  intro ε hε T
  let E := min ε 1
  have hE : 0 < E := lt_min hε zero_lt_one
  filter_upwards [h (E / 2) (half_pos hE) T] with n hn
  obtain ⟨c, hclock, hpath⟩ := hn
  refine ⟨c, ?_⟩
  have hc : K4Clocks.cappedError (fun t : Iic T => c t) (fun t => t.1) < E := by
    apply lt_of_le_of_lt _ (half_lt_self hE)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact (min_le_right _ _).trans (by
      simpa only [dist_comm] using (hclock t.1).le)
  have hp : K4Clocks.cappedError (fun t : Iic T => f n (c t)) (fun t => g t) < E := by
    apply lt_of_le_of_lt _ (half_lt_self hE)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact (min_le_right _ _).trans (by
      simpa only [dist_comm] using (hpath t.1 t.2).le)
  exact max_lt hc hp |>.trans_le (min_le_left _ _)

/-- Forward stability of `J₁` convergence under subsequences. -/
theorem J1Tendsto.subseq {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : J1Tendsto (fun n => f (φ n)) g := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨fun n => c (φ n), ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff] at hc ⊢
    intro ε hε
    filter_upwards [hφ.tendsto_atTop.eventually (hc ε hε)] with n hn t
    exact hn t
  · intro T
    have hu := hp T
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hφ.tendsto_atTop.eventually (hu ε hε)] with n hn t ht
    exact hn t ht

/-- The subsequence criterion for `J₁` convergence. Every strict subsequence must have a
further strict subsequence converging to the same path. -/
theorem j1Tendsto_iff_subseq {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} : J1Tendsto f g ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        J1Tendsto (fun n => f (φ (ψ n))) g := by
  constructor
  · intro h φ hφ
    exact ⟨id, strictMono_id, by simpa only [id_eq] using h.subseq hφ⟩
  · intro h
    apply j1Tendsto_iff_withLocalClock.mpr
    apply K4Clocks.j1_of_eventually_exists_cost
    intro ε hε T
    have hD := K4Clocks.defect_tendsto_of_subseq h T
    filter_upwards [hD.eventually (Iio_mem_nhds hε)] with n hn
    exact exists_lt_of_ciInf_lt hn

end PlanarMapsGrowthFragmentations
