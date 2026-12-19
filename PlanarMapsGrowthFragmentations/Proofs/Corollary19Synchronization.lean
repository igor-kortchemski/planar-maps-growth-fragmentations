/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.RankedJumps
public import PlanarMapsGrowthFragmentations.Paths.ClockProduct
public import BGW.Skorokhod.JumpDetection

/-!
# Exact matching of the jumps used by the common clock
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- The drop at a time matched by a Skorokhod clock converges to the limiting drop. -/
theorem tendsto_drop_of_clock {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hpath : ∀ R : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic R))
    {s : ℝ≥0} {z : ℕ → ℝ≥0} (hz : ∀ᶠ n in atTop, c n s = z n) :
    Tendsto (fun n => drop (f n) (z n)) atTop (𝓝 (drop g s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz, Metric.tendstoUniformlyOn_iff.mp
    (hpath s) (ε / 4) (by positivity)] with n hn hp
  have hd := K11RankedJumps.aligned_drop_dist_le (hf n) hg (c n) (le_refl s)
    (fun t ht => by simpa only [dist_comm] using (hp t ht).le)
  rw [hn] at hd
  rw [Real.dist_eq]
  linarith

/-- A convergent sequence of macroscopic sampled jumps approaching a given time must be placed
there by every Skorokhod clock witnessing convergence. -/
theorem eventually_clock_eq_of_jump {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hpath : ∀ R : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic R))
    {s : ℝ≥0} {z : ℕ → ℝ≥0} (hz : Tendsto z atTop (𝓝 s))
    {ε : ℝ} (hε : 0 < ε) (hjump : ∀ᶠ n in atTop, ε < |drop (f n) (z n)|) :
    ∀ᶠ n in atTop, c n s = z n := by
  let R := s + 1
  let v (n : ℕ) := (c n).symm (z n)
  have hv : Tendsto v atTop (𝓝 s) := by
    have hu := Metric.tendstoUniformly_iff.mp
      (K4Clocks.tendstoUniformly_orderIso_symm hc)
    rw [Metric.tendsto_nhds] at hz ⊢
    intro η hη
    filter_upwards [hu (η / 2) (half_pos hη), hz (η / 2) (half_pos hη)] with n hn hzn
    exact (dist_triangle (v n) (z n) s).trans_lt (by
      have hd : dist (v n) (z n) < η / 2 := by
        simpa [v, dist_comm] using hn (z n)
      linarith)
  have hvR : ∀ᶠ n in atTop, v n ≤ R :=
    (hv.eventually_lt_const (lt_add_of_pos_right s zero_lt_one)).mono fun _ h => h.le
  let S := {t : ℝ≥0 | t ≤ R ∧ ε / 2 < |drop g t|}
  have hS : S.Finite := by
    simpa [S, BGW.Skorokhod.jumpSize, drop, abs_sub_comm] using
      BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg (half_pos hε) R
  have hvS : ∀ᶠ n in atTop, v n ∈ S := by
    filter_upwards [hvR, hjump, Metric.tendstoUniformlyOn_iff.mp
      (hpath R) (ε / 4) (by positivity)] with n hn hj hp
    have hd := K11RankedJumps.aligned_drop_dist_le (hf n) hg (c n) hn
      (fun t ht => by simpa only [dist_comm] using (hp t ht).le)
    have he : c n (v n) = z n := (c n).apply_symm_apply _
    rw [he] at hd
    have hb : |drop (f n) (z n)| ≤ |drop (f n) (z n) - drop g (v n)| + |drop g (v n)| := by
      simpa only [sub_add_cancel] using abs_add_le
        (drop (f n) (z n) - drop g (v n)) (drop g (v n))
    exact ⟨hn, by linarith⟩
  have hskip : IsOpen ((S \ {s})ᶜ) := (hS.subset sdiff_subset).isClosed.isOpen_compl
  filter_upwards [hvS, hv.eventually (hskip.mem_nhds (by simp))] with n hn hs
  have he : v n = s := by
    by_contra he
    exact hs ⟨hn, by simpa using he⟩
  rw [← he]
  exact (c n).apply_symm_apply _

/-- Common absolute jumps can be synchronized using one discrete activation time per common jump. -/
theorem j1Tendsto_pi_of_shared_activation
    {I : Type*} [Fintype I] [Nonempty I] {f : I → ℕ → ℝ≥0 → ℝ}
    {g : I → ℝ≥0 → ℝ} (hf : ∀ i n, IsCadlag (f i n)) (hg : ∀ i, IsCadlag (g i))
    (h : ∀ i, J1Tendsto (f i) (g i))
    (hshared : ∀ (i j : I) (s : ℝ≥0), i ≠ j → drop (g i) s ≠ 0 → drop (g j) s ≠ 0 →
      ∃ (z : ℕ → ℝ≥0) (ε : ℝ), 0 < ε ∧ Tendsto z atTop (𝓝 s) ∧
        ∀ᶠ n in atTop, ε < |drop (f i n) (z n)| ∧ ε < |drop (f j n) (z n)|) :
    J1Tendsto (fun n t i => f i n t) (fun t i => g i t) := by
  apply K4Clocks.j1Tendsto_pi_of_common_clock_matching h hg
  intro i j s hi hj
  by_cases hij : i = j
  · subst j
    exact Eventually.of_forall fun _ => rfl
  have hi' : drop (g i) s ≠ 0 := fun he => hi (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)
  have hj' : drop (g j) s ≠ 0 := fun he => hj (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)
  obtain ⟨z, ε, hε, hz, hlarge⟩ := hshared i j s hij hi' hj'
  have hi := eventually_clock_eq_of_jump (hf i) (hg i)
    (Classical.choose_spec (h i)).1 (Classical.choose_spec (h i)).2 hz hε
    (hlarge.mono fun _ hn => hn.1)
  have hj := eventually_clock_eq_of_jump (hf j) (hg j)
    (Classical.choose_spec (h j)).1 (Classical.choose_spec (h j)).2 hz hε
    (hlarge.mono fun _ hn => hn.2)
  filter_upwards [hi, hj] with n hi hj
  exact hi.trans hj.symm

end PlanarMapsGrowthFragmentations.Corollary19Node
