/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockPartition

/-!
# Deterministic inverse sampling of an approximate clock

Partitions in peeling time are transported to the level axis by matching the discrete
activation level of every partition point. At a finite clock endpoint, a tail estimate
after small-size entrances controls the sampled values beyond the last transported cut.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.K4InverseSampling

/-- The peeling times before absorption. -/
def beforeAbsorption (ζ : ℝ≥0∞) : Set ℝ≥0 := {t | (t : ℝ≥0∞) < ζ}

/-- The limiting clock endpoint is the least upper bound of levels reached before absorption. -/
def IsClockEndpoint (ζ B : ℝ≥0∞) (b : ℝ≥0 → ℝ≥0) : Prop :=
  IsLUB ((fun t => (b t : ℝ≥0∞)) '' beforeAbsorption ζ) B

/-- Continuous absorption in the form used for the tail estimate, including at infinite time. -/
def SmallBeforeAbsorption (ζ : ℝ≥0∞) (x : ℝ≥0 → ℝ) : Prop :=
  ∀ ε > 0, ∃ T ∈ beforeAbsorption ζ, 0 < T ∧ ∀ t ≥ T, |x t| < ε

/-- Once a discrete path has entered the small-size region, all its later states are small. -/
def SmallAfterEntrance (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j → u n i ≤ ε → |u n j| ≤ δ

/-- The one-sided small-entrance estimate suffices for nonnegative size paths. -/
theorem SmallAfterEntrance.of_nonneg {u : ℕ → ℕ → ℝ} (hu : ∀ n j, 0 ≤ u n j)
    (h : ∀ δ > 0, ∃ ε > 0, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j → u n i ≤ ε → u n j ≤ δ) :
    SmallAfterEntrance u := by
  intro δ hδ
  obtain ⟨ε, hε, hstay⟩ := h δ hδ
  exact ⟨ε, hε, hstay.mono fun n hn i j hij hi => by
    rw [abs_of_nonneg (hu n j)]
    exact hn i j hij hi⟩

/-- An estimate from the first small index gives the estimate from every small index. -/
theorem SmallAfterEntrance.of_first {u : ℕ → ℕ → ℝ}
    (h : ∀ δ > 0, ∃ ε > 0, ∀ᶠ n in atTop, ∀ i : ℕ,
      IsLeast {k | u n k ≤ ε} i → ∀ j ≥ i, |u n j| ≤ δ) : SmallAfterEntrance u := by
  classical
  intro δ hδ
  obtain ⟨ε, hε, hstay⟩ := h δ hδ
  refine ⟨ε, hε, hstay.mono fun n hn i j hij hi => ?_⟩
  let hex : ∃ k, u n k ≤ ε := ⟨i, hi⟩
  have hleast : IsLeast {k | u n k ≤ ε} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩
  exact hn _ hleast j ((Nat.find_min' hex hi).trans hij)

/-- The limit in level time, extended by zero beyond the clock range. -/
noncomputable def inverseClockPath (ζ : ℝ≥0∞) (b : ℝ≥0 → ℝ≥0)
    (x : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ :=
  open Classical in
  if hr : ∃ t ∈ beforeAbsorption ζ, b t = r then x hr.choose else 0

/-- The inverse-clock path agrees with the peeling path at every reached level. -/
theorem inverseClockPath_apply {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hm : StrictMonoOn b (beforeAbsorption ζ)) {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) :
    inverseClockPath ζ b x (b t) = x t := by
  classical
  have he : ∃ s ∈ beforeAbsorption ζ, b s = b t := ⟨t, ht, rfl⟩
  rw [inverseClockPath, dite_eq_left he, hm.injOn he.choose_spec.1 ht he.choose_spec.2]

private theorem exists_later {ζ : ℝ≥0∞} {s : ℝ≥0} (hs : s ∈ beforeAbsorption ζ) :
    ∃ T ∈ beforeAbsorption ζ, s < T := by
  obtain ⟨t, ht, htζ⟩ := exists_between (show (s : ℝ≥0∞) < ζ from hs)
  have ht' : t ≠ ⊤ := ne_of_lt (htζ.trans_le le_top)
  exact ⟨t.toNNReal, by simpa [beforeAbsorption, ENNReal.coe_toNNReal ht'] using htζ,
    ENNReal.coe_lt_coe.mp (by simpa [ENNReal.coe_toNNReal ht'] using ht)⟩

/-- A monotone clock's left limit at the lifetime is its endpoint. The extended-real
formulation includes a limit at infinity. -/
theorem IsClockEndpoint.of_tendsto {ζ B : ℝ≥0∞} (hζ : 0 < ζ)
    {b : ℝ≥0 → ℝ≥0} (hm : MonotoneOn b (beforeAbsorption ζ))
    (hlim : Tendsto (fun t : ℝ≥0∞ => (b t.toNNReal : ℝ≥0∞)) (𝓝[<] ζ) (𝓝 B)) :
    IsClockEndpoint ζ B b := by
  let : (𝓝[<] ζ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hζ⟩
  have ht {t : ℝ≥0∞} (h : t < ζ) : t.toNNReal ∈ beforeAbsorption ζ := by
    change (t.toNNReal : ℝ≥0∞) < ζ
    rwa [ENNReal.coe_toNNReal (h.trans_le le_top).ne]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (show (s : ℝ≥0∞) < ζ from hs)] with t hst
    apply ENNReal.coe_le_coe.mpr (hm hs (ht hst.2) ?_)
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_toNNReal (hst.2.trans_le le_top).ne]
    exact hst.1.le
  · intro C hC
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact hC ⟨t.toNNReal, ht ht', rfl⟩

/-- A path tending to zero at its lifetime and zero afterwards satisfies the
small-size tail condition. -/
theorem SmallBeforeAbsorption.of_tendsto {ζ : ℝ≥0∞} (hζ : 0 < ζ)
    {x : ℝ≥0 → ℝ} (hlim : Tendsto (fun t : ℝ≥0∞ => x t.toNNReal) (𝓝[<] ζ) (𝓝 0))
    (hzero : ∀ t : ℝ≥0, ζ ≤ (t : ℝ≥0∞) → x t = 0) : SmallBeforeAbsorption ζ x := by
  intro ε hε
  have hev := Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hζ).mp hev
  obtain ⟨T, haT, hT⟩ := exists_between (mem_Iio.mp ha)
  have hTtop : T ≠ ⊤ := (hT.trans_le le_top).ne
  refine ⟨T.toNNReal, ?_, ?_, ?_⟩
  · change (T.toNNReal : ℝ≥0∞) < ζ
    rwa [ENNReal.coe_toNNReal hTtop]
  · apply ENNReal.coe_lt_coe.mp
    rw [ENNReal.coe_zero, ENNReal.coe_toNNReal hTtop]
    exact zero_le.trans_lt haT
  · intro t hTt
    by_cases ht : (t : ℝ≥0∞) < ζ
    · have hTt' := ENNReal.coe_le_coe.mpr hTt
      rw [ENNReal.coe_toNNReal hTtop] at hTt'
      have h := hsub (show (t : ℝ≥0∞) ∈ Ioo a ζ from ⟨haT.trans_le hTt', ht⟩)
      simpa [Real.dist_eq] using h
    · simpa [hzero t (le_of_not_gt ht)] using hε

private theorem iic_subset_alive {ζ : ℝ≥0∞} {T : ℝ≥0} (hT : T ∈ beforeAbsorption ζ) :
    Iic T ⊆ beforeAbsorption ζ :=
  fun _ hs => (ENNReal.coe_le_coe.mpr (mem_Iic.mp hs)).trans_lt hT

private theorem exists_clockTime_le {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    {T r : ℝ≥0} (hT : T ∈ beforeAbsorption ζ) (hr : r ≤ b T) :
    ∃ t ≤ T, b t = r := by
  have hs : Icc 0 T ⊆ beforeAbsorption ζ := fun _ h => iic_subset_alive hT h.2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le : 0 ≤ T) (hbc.mono hs)
    (show r ∈ Icc (b 0) (b T) from ⟨hb0.symm ▸ zero_le, hr⟩)
  exact ⟨t, ht.2, he⟩

/-- The reached levels are exactly those strictly below the clock endpoint. -/
theorem exists_clockTime_iff {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : IsClockEndpoint ζ B b) (hbc : ContinuousOn b (beforeAbsorption ζ))
    (hm : StrictMonoOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0) (r : ℝ≥0) :
    (∃ t ∈ beforeAbsorption ζ, b t = r) ↔ (r : ℝ≥0∞) < B := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨T, hT, htT⟩ := exists_later ht
    exact (ENNReal.coe_lt_coe.mpr (hm ht hT htT)).trans_le (hb.1 ⟨T, hT, rfl⟩)
  · intro hr
    have hex : ∃ T ∈ beforeAbsorption ζ, r < b T := by
      by_contra! hh
      exact hr.not_ge (hb.2 (by
        rintro _ ⟨T, hT, rfl⟩
        exact ENNReal.coe_le_coe.mpr (hh T hT)))
    obtain ⟨T, hT, hrT⟩ := hex
    obtain ⟨t, ht, he⟩ := exists_clockTime_le hbc hb0 hT hrT.le
    exact ⟨t, iic_subset_alive hT ht, he⟩

/-- The level-time limit vanishes at and after the clock endpoint. -/
theorem inverseClockPath_eq_zero {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hb : IsClockEndpoint ζ B b) (hbc : ContinuousOn b (beforeAbsorption ζ))
    (hm : StrictMonoOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    {r : ℝ≥0} (hr : B ≤ (r : ℝ≥0∞)) : inverseClockPath ζ b x r = 0 := by
  rw [inverseClockPath, dite_eq_right ((exists_clockTime_iff hb hbc hm hb0 r).not.mpr hr.not_gt)]

private theorem inverseClockPath_small {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hm : StrictMonoOn b (beforeAbsorption ζ)) {T r : ℝ≥0} (hT : T ∈ beforeAbsorption ζ)
    (hr : b T ≤ r) {ε : ℝ} (hε : 0 < ε) (hx : ∀ t ≥ T, |x t| < ε) :
    |inverseClockPath ζ b x r| < ε := by
  classical
  unfold inverseClockPath
  split
  · rename_i h
    apply hx
    by_contra! ht
    exact hr.not_gt (h.choose_spec.2 ▸ hm h.choose_spec.1 hT ht)
  · simpa

/-- The inverse-clock limit is continuous at every finite level at or above the endpoint. -/
theorem continuousAt_inverseClockPath_of_endpoint_le
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hB : IsClockEndpoint ζ B b) (hbc : ContinuousOn b (beforeAbsorption ζ))
    (hb0 : b 0 = 0) (hbm : StrictMonoOn b (beforeAbsorption ζ))
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x)
    {r : ℝ≥0} (hr : B ≤ (r : ℝ≥0∞)) : ContinuousAt (inverseClockPath ζ b x) r := by
  let y := inverseClockPath ζ b x
  have hr0 : y r = 0 := inverseClockPath_eq_zero hB hbc hbm hb0 hr
  change Tendsto y (𝓝 r) (𝓝 (y r))
  rw [hr0, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT, _, ht⟩ := hEnd (hr.trans_lt ENNReal.coe_lt_top) ε hε
  have hTr : b T < r := ENNReal.coe_lt_coe.mp
    (((exists_clockTime_iff hB hbc hbm hb0 (b T)).mp ⟨T, hT, rfl⟩).trans_le hr)
  filter_upwards [Ioi_mem_nhds hTr] with s hs
  simpa [y, Real.dist_eq] using inverseClockPath_small hbm hT hs.le hε ht

/-- Continuous absorption gives a càdlàg limit on the full level axis. -/
theorem isCadlag_inverseClockPath {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (hB : IsClockEndpoint ζ B b)
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ))
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x) : IsCadlag (inverseClockPath ζ b x) := by
  let y := inverseClockPath ζ b x
  have hafter {r : ℝ≥0} (hr : B ≤ (r : ℝ≥0∞)) : ContinuousAt y r :=
    continuousAt_inverseClockPath_of_endpoint_le hB hbc hb0 hbm hEnd hr
  have hbefore {r : ℝ≥0} (hr : (r : ℝ≥0∞) < B) :
      ContinuousWithinAt y (Ioi r) r ∧ ∃ q, Tendsto y (𝓝[<] r) (𝓝 q) := by
    obtain ⟨s, hs, he⟩ := (exists_clockTime_iff hB hbc hbm hb0 r).mpr hr
    obtain ⟨T, hT, hsT⟩ := exists_later hs
    have hrT : r < b T := he ▸ hbm hs hT hsT
    let f : Iic T → Iic (b T) := fun t =>
      ⟨b t, hbm.monotoneOn (iic_subset_alive hT t.2) hT t.2⟩
    have hf : StrictMono f := fun u v huv =>
      hbm (iic_subset_alive hT u.2) (iic_subset_alive hT v.2) huv
    have hsurj : Function.Surjective f := by
      intro v
      obtain ⟨t, ht, h⟩ := exists_clockTime_le hbc hb0 hT v.2
      exact ⟨⟨t, ht⟩, Subtype.ext h⟩
    let e := hf.orderIsoOfSurjective f hsurj
    let cut (t : ℝ≥0) : Iic (b T) := ⟨min t (b T), min_le_right _ _⟩
    let inv (t : ℝ≥0) : ℝ≥0 := (e.symm (cut t) : ℝ≥0)
    have hcut : Continuous cut :=
      (continuous_id.min continuous_const).subtype_mk fun _ => min_le_right _ _
    have hinv : Continuous inv :=
      continuous_subtype_val.comp (e.symm.continuous.comp hcut)
    have heval {t : ℝ≥0} (ht : t ≤ b T) : b (inv t) = t := by
      have hh := congrArg Subtype.val (e.apply_symm_apply (cut t))
      change b (inv t) = min t (b T) at hh
      simpa only [min_eq_left ht] using hh
    have hagree {t : ℝ≥0} (ht : t ≤ b T) : y t = x (inv t) := by
      change inverseClockPath ζ b x t = x (inv t)
      exact (congrArg y (heval ht).symm).trans
        (inverseClockPath_apply hbm (iic_subset_alive hT (e.symm (cut t)).2))
    have heq : y =ᶠ[𝓝 r] x ∘ inv := by
      filter_upwards [Iio_mem_nhds hrT] with t ht
      exact hagree (mem_Iio.mp ht).le
    have hright : MapsTo inv (Ioi r) (Ioi (inv r)) := by
      intro t ht
      apply e.symm.strictMono
      change min r (b T) < min t (b T)
      rw [min_eq_left hrT.le]
      exact lt_min (mem_Ioi.mp ht) hrT
    have hleft : MapsTo inv (Iio r) (Iio (inv r)) := by
      intro t ht
      apply e.symm.strictMono
      change min t (b T) < min r (b T)
      rw [min_eq_left hrT.le]
      exact (min_le_left _ _).trans_lt ht
    refine ⟨((hx.isRightContinuous (inv r)).comp (hinv.continuousAt.continuousWithinAt)
      hright).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) (hagree hrT.le), ?_⟩
    obtain ⟨q, hq⟩ := hx.tendsto_nhdsLT (inv r)
    refine ⟨q, (hq.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).congr'
      (heq.symm.filter_mono nhdsWithin_le_nhds)⟩
    · exact hinv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using hleft ht
  constructor
  · intro r
    by_cases hr : (r : ℝ≥0∞) < B
    · exact (hbefore hr).1
    · exact (hafter (le_of_not_gt hr)).continuousWithinAt
  · intro r
    by_cases hr : (r : ℝ≥0∞) < B
    · exact (hbefore hr).2
    · exact ⟨y r, (hafter (le_of_not_gt hr)).continuousWithinAt⟩

/-- Deterministic inverse sampling in `J₁`. The discrete clock and peeling path use the same
time mesh, while the level mesh may have a different rate. At an unbounded clock endpoint
each bounded level horizon is covered before absorption. At a bounded endpoint the
small-size tail hypotheses control all remaining levels. -/
theorem j1Tendsto_inverseSampling {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ T ∈ beforeAbsorption ζ,
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
        b atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance u)
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x) :
    J1Tendsto (fun n => sampledPath (c n) (h n) (u n)) (inverseClockPath ζ b x) := by
  classical
  obtain ⟨align, halign, hu⟩ := hu
  apply j1Tendsto_of_eventually_exists_clock
  intro ε hε R
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hstay⟩ := hsmall δ hδ
  obtain ⟨T, hT, hTpos, hcover⟩ :
      ∃ T ∈ beforeAbsorption ζ, 0 < T ∧
        (R < b T ∨ ∀ t ≥ T, |x t| < min δ (η / 2)) := by
    by_cases hfin : B < ⊤
    · obtain ⟨T, hT, hTpos, htail⟩ := hEnd hfin _ (lt_min hδ (half_pos hη))
      exact ⟨T, hT, hTpos, Or.inr htail⟩
    · have htop : B = ⊤ := le_antisymm le_top (le_of_not_gt hfin)
      obtain ⟨s, hs, he⟩ := (exists_clockTime_iff hB hbc hbm hb0 (R + 1)).mpr
        (htop ▸ ENNReal.coe_lt_top)
      obtain ⟨T, hT, hsT⟩ := exists_later hs
      exact ⟨T, hT, zero_le.trans_lt hsT, Or.inl (by
        have hlt := hbm hs hT hsT
        rw [he] at hlt
        exact (lt_add_of_pos_right R zero_lt_one).trans hlt)⟩
  obtain ⟨H, hH, hTH⟩ := exists_later hT
  obtain ⟨S, hS0, hST, hSTle, hosc⟩ := exists_oscillationCuts hx T hδ
  let I (n : ℕ) (s : ℝ≥0) : ℕ := ⌈a n * align n s⌉₊
  let A (n : ℕ) (s : ℝ≥0) : ℝ≥0 := activationLevel (c n) (h n) (I n s)
  have halign0 (n : ℕ) : align n 0 = 0 := (align n).map_bot
  have hI0 (n : ℕ) : I n 0 = 0 := by simp [I, halign0]
  have hA0 (n : ℕ) : A n 0 = 0 := by simp [A, activationLevel, hI0]
  have hlim (s : S) : Tendsto (fun n => A n s) atTop (𝓝 (b s)) := by
    by_cases hs : (s : ℝ≥0) = 0
    · simp [hs, hb0, hA0]
    · have hl := halign.tendsto_at s.1
      change Tendsto (fun n => align n s.1) atTop (𝓝 s.1) at hl
      exact tendsto_activationLevel ha hc hb (bot_lt_iff_ne_bot.mpr hs)
        ((hSTle s s.2).trans_lt hTH) hH (hbc.mono (iic_subset_alive hH))
        (tendsto_ceil_cut ha hl)
  have hinj : Function.Injective (fun s : S => b s) := fun s t he =>
    Subtype.ext (hbm.injOn (iic_subset_alive hT (hSTle s s.2))
      (iic_subset_alive hT (hSTle t t.2)) he)
  have hclock := eventually_exists_interpolatingClock hinj (⟨0, hS0⟩ : S) hb0 hA0 hlim hε
  have huclose := Metric.tendstoUniformlyOn_iff.mp (hu T) _ (lt_min hδ (half_pos hη))
  filter_upwards [hclock, huclose, hstay, ha.eventually_gt_atTop 0,
    hc.eventually_gt_atTop 0] with n hn hclose hstay han hcn
  obtain ⟨d, hd, hand⟩ := hn
  have hmatch (s : ℝ≥0) (hs : s ∈ S) : d (b s) = A n s := hand ⟨s, hs⟩
  refine ⟨d, hd, ?_⟩
  intro r hr
  by_cases hrT : r < b T
  · have hdT : d r < A n T := (d.strictMono hrT).trans_eq (hmatch T hST)
    have hex := attained_of_lt_activationLevel hcn hdT
    let j := firstGE (fun i => (h n i : ℝ≥0)) (⌊c n * d r⌋₊ : ℝ≥0)
    let v := (align n).symm ((j : ℝ≥0) / a n)
    have hcut (s : ℝ≥0) (hs : s ∈ S) : b s ≤ r ↔ s ≤ v := by
      rw [← (d.le_iff_le), hmatch s hs, activationLevel_le_iff hcn (hm n) hex]
      change ⌈a n * align n s⌉₊ ≤ j ↔ s ≤ v
      rw [ceil_cut_le_iff han]
      have he : align n v = (j : ℝ≥0) / a n := (align n).apply_symm_apply _
      rw [← he, (align n).le_iff_le]
    have hv : v < T := lt_of_not_ge (fun hv => hrT.not_ge ((hcut T hST).mpr hv))
    obtain ⟨s, hs, he⟩ := exists_clockTime_le hbc hb0 hT hrT.le
    have hp : dist (x s) (x v) < δ :=
      hosc s v hs hv.le (fun t ht => by rw [← hcut t ht, ← he, hbm.le_iff_le
        (iic_subset_alive hT (hSTle t ht)) (iic_subset_alive hT hs)])
    have hvclose := hclose v hv.le
    change dist (x v) (meshPath (a n) (u n) (align n v)) < _ at hvclose
    rw [show align n v = (j : ℝ≥0) / a n from (align n).apply_symm_apply _, meshPath_index han]
      at hvclose
    rw [← he, inverseClockPath_apply hbm (iic_subset_alive hT hs), he, sampledPath, ite_eq_left hex]
    change dist (x s) (u n j) < ε
    have hpv := hvclose.trans_le (min_le_left δ (η / 2))
    exact (dist_triangle _ (x v) _).trans_lt (by dsimp [δ] at hp hpv; linarith)
  · have htail := hcover.resolve_left (fun h => hrT (hr.trans_lt h))
    have hrT' : b T ≤ r := le_of_not_gt hrT
    have hg := inverseClockPath_small hbm hT hrT' (lt_min hδ (half_pos hη)) htail
    have htarget : |inverseClockPath ζ b x r| < δ := hg.trans_le (min_le_left _ _)
    have hsample : |sampledPath (c n) (h n) (u n) (d r)| ≤ δ := by
      unfold sampledPath
      split
      · rename_i hex
        have hle : A n T ≤ d r := (hmatch T hST).symm.le.trans (d.monotone hrT')
        have hidx := (activationLevel_le_iff hcn (hm n) hex (I n T)).mp hle
        have hfloor : ⌊a n * align n T⌋₊ ≤ I n T := Nat.floor_le_ceil _
        apply hstay _ _ (hfloor.trans hidx)
        have hcloseT := hclose T le_rfl
        change dist (x T) (u n ⌊a n * align n T⌋₊) < _ at hcloseT
        rw [Real.dist_eq, abs_lt] at hcloseT
        have hxT := (abs_lt.mp (htail T le_rfl)).2
        linarith [min_le_right δ (η / 2)]
      · simpa using hδ.le
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans_lt (by dsimp [δ] at htarget hsample; linarith)

/-- Finite ranked marks may be transported jointly with the path. Each provided transition
index is the state immediately after the corresponding marked peeling transition. -/
theorem j1Tendsto_inverseSampling_with_marks {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ T ∈ beforeAbsorption ζ,
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
        b atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance u)
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x)
    {J : Type*} {s : J → ℝ≥0} {i : ℕ → J → ℕ}
    (hs : ∀ j, 0 < s j ∧ s j ∈ beforeAbsorption ζ)
    (hi : ∀ j, Tendsto (fun n => (i n j : ℝ≥0) / a n) atTop (𝓝 (s j))) :
    J1Tendsto (fun n => sampledPath (c n) (h n) (u n)) (inverseClockPath ζ b x) ∧
      Tendsto (fun n j => activationLevel (c n) (h n) (i n j)) atTop (𝓝 (fun j => b (s j))) := by
  refine ⟨j1Tendsto_inverseSampling ha hc hm hx hu hb hbc hb0 hbm hB hsmall hEnd, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨T, hT, hsT⟩ := exists_later (hs j).2
  exact tendsto_activationLevel ha hc hb (hs j).1 hsT hT
    (hbc.mono (iic_subset_alive hT)) (hi j)

end PlanarMapsGrowthFragmentations.K4InverseSampling
