/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic
public import BGW.Skorokhod.StepApprox

/-!
# Finite partitions and interpolation for inverse sampling
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4InverseSampling

/-- A finite collection of cuts separates any two times at which the path differs by at least
the prescribed tolerance. The right endpoint is included as a cut. -/
theorem exists_oscillationCuts {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℝ≥0, 0 ∈ S ∧ T ∈ S ∧ (∀ s ∈ S, s ≤ T) ∧
      ∀ a b : ℝ≥0, a ≤ T → b ≤ T →
        (∀ s ∈ S, s ≤ a ↔ s ≤ b) → dist (x a) (x b) < ε := by
  classical
  obtain ⟨p, hp0, _, ⟨m, hm⟩, hosc⟩ :=
    BGW.Skorokhod.exists_small_oscillation_partition
      (K4Clocks.cadlagRestrict (T : ℝ) x hx) T.2 hε
  let v (k : ℕ) : ℝ≥0 := ⟨p k, (p k).2.1⟩
  let S := (Finset.range (m + 1)).image v
  have hv0 : v 0 = 0 := NNReal.eq
    (congrArg (fun t : Icc (0 : ℝ) (T : ℝ) => (t : ℝ)) hp0)
  have hvm : v m = T := NNReal.eq (hm m le_rfl)
  have hin (k : ℕ) (hk : k ≤ m) : v k ∈ S :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨S, hv0 ▸ hin 0 (Nat.zero_le _), hvm ▸ hin m le_rfl, ?_, ?_⟩
  · intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact (p k).2.2
  have haux (a b : ℝ≥0) (hab : a < b) (hb : b ≤ T)
      (hs : ∀ s ∈ S, s ≤ a ↔ s ≤ b) : dist (x a) (x b) < ε := by
    let hex : ∃ k, a < v k := ⟨m, hvm ▸ hab.trans_le hb⟩
    let k := Nat.find hex
    have hk : a < v k := Nat.find_spec hex
    have hkm : k ≤ m := Nat.find_min' hex (hvm ▸ hab.trans_le hb)
    have hk0 : k ≠ 0 := by
      intro he
      rw [he, hv0] at hk
      exact hk.not_ge zero_le
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hja : v j ≤ a := le_of_not_gt (Nat.find_min hex (by omega : j < k))
    have hbk : b < v k := lt_of_not_ge fun h => hk.not_ge ((hs _ (hin k hkm)).mpr h)
    rw [hj] at hbk
    exact hosc j ⟨a, a.2, hab.le.trans hb⟩ ⟨b, b.2, hb⟩
      hja (hab.trans hbk) (hja.trans hab.le) hbk
  intro a b ha hb hs
  rcases lt_trichotomy a b with hl | rfl | hl
  · exact haux a b hl hb hs
  · simpa using hε
  · rw [dist_comm]
    exact haux b a hl ha fun s h => (hs s h).symm

/-- Finite prescriptions converging to distinct source nodes extend to clocks with arbitrarily
small global displacement. The source and target both fix zero. -/
theorem eventually_exists_interpolatingClock {ι : Type*} [Fintype ι]
    {p : ι → ℝ≥0} (hp : Function.Injective p) (o : ι) (ho : p o = 0)
    {q : ℕ → ι → ℝ≥0} (hq0 : ∀ n, q n o = 0)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (p i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ d : ℝ≥0 ≃o ℝ≥0,
      (∀ t, dist t (d t) < ε) ∧ ∀ i, d (p i) = q n i := by
  classical
  obtain ⟨M, hM⟩ := (Set.finite_range p).bddAbove
  let H : ℝ≥0 := M + 1
  have hpH (i : ι) : p i < H := (hM ⟨i, rfl⟩).trans_lt (by simp [H])
  have hqH : ∀ᶠ n in atTop, ∀ i, q n i ≤ H := by
    rw [Filter.eventually_all]
    exact fun i => (hq i).eventually_le_const (hpH i)
  let P : Option ι → ℝ≥0 := fun i => i.elim H p
  let Q : ℕ → Option ι → ℝ≥0 := fun n i => i.elim H (q n)
  have hinj : Function.Injective P := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · exact (hpH _).ne hij.symm |>.elim
    · exact (hpH _).ne hij |>.elim
    · exact congrArg some (hp hij)
  have hlim (i : Option ι) : Tendsto (fun n => (Q n i : ℝ)) atTop (𝓝 (P i : ℝ)) := by
    cases i with
    | none => exact tendsto_const_nhds
    | some i => exact NNReal.tendsto_coe.mpr (hq i)
  let e : ℝ := min (1 / 2) (ε / ((H : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have heH : e * (H : ℝ) < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < (H : ℝ) + 1)).mp (min_le_right
      (1 / 2 : ℝ) (ε / ((H : ℝ) + 1)))
    change e * ((H : ℝ) + 1) ≤ ε at hh
    linarith
  have hsec : ∀ᶠ n in atTop, ∀ i j : Option ι, P i ≤ P j →
      (1 - e) * ((P j : ℝ) - P i) ≤ (Q n j : ℝ) - Q n i ∧
        (Q n j : ℝ) - Q n i ≤ (1 + e) * ((P j : ℝ) - P i) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : P i < P j
    · have hpos : 0 < (P j : ℝ) - P i := sub_pos.mpr hij
      have hh := (hlim j).sub (hlim i)
      filter_upwards [Metric.tendsto_nhds.mp hh _ (mul_pos he hpos)] with n hn _
      rw [Real.dist_eq, abs_lt] at hn
      constructor <;> linarith
    · refine Eventually.of_forall fun n hle => ?_
      obtain rfl := hinj (hle.antisymm (le_of_not_gt hij))
      simp
  filter_upwards [hqH, hsec] with n hn hs
  let x (i : Option ι) : Icc (0 : ℝ) (H : ℝ) :=
    ⟨P i, (P i).2, by cases i; exacts [le_rfl, (hpH _).le]⟩
  let y (i : Option ι) : Icc (0 : ℝ) (H : ℝ) :=
    ⟨Q n i, (Q n i).2, by cases i; exacts [le_rfl, hn _]⟩
  obtain ⟨σ, hnode, hbound⟩ := BGW.Skorokhod.exists_timeChange_of_finite_secant_bounds
    x y (some o) none (by simpa [x, P] using congrArg NNReal.toReal ho) rfl
    (by simpa [y, Q] using congrArg NNReal.toReal (hq0 n)) rfl
    (by linarith : 0 < 1 - e) (by linarith : 1 - e ≤ 1 + e) hs
  refine ⟨K4Clocks.extendCommonClock (R := H) le_rfl σ, ?_, ?_⟩
  · apply K4Clocks.dist_extendCommonClock le_rfl σ
    intro t ht
    let z : Icc (0 : ℝ) (H : ℝ) := ⟨t, t.2, ht⟩
    have hx0 : (x (some o) : ℝ) = 0 := by simp [x, P, ho]
    have hy0 : (σ (x (some o)) : ℝ) = 0 := by simp [hnode, y, Q, hq0]
    obtain ⟨hl, hu⟩ := hbound (x (some o)) z (show (x (some o) : ℝ) ≤ t by rw [hx0]; exact t.2)
    rw [hx0, hy0, sub_zero, sub_zero] at hl hu
    have het : e * (t : ℝ) ≤ e * (H : ℝ) := mul_le_mul_of_nonneg_left ht he.le
    rw [NNReal.dist_eq]
    change |(σ z : ℝ) - (t : ℝ)| < ε
    rw [abs_lt]
    constructor <;> linarith
  · intro i
    rw [K4Clocks.extendCommonClock_apply, K4Clocks.extendCommonFun_of_le _ _ (hpH i).le]
    apply NNReal.eq
    change (σ (x (some i)) : ℝ) = (y (some i) : ℝ)
    exact congrArg Subtype.val (hnode (some i))

end PlanarMapsGrowthFragmentations.K4InverseSampling
