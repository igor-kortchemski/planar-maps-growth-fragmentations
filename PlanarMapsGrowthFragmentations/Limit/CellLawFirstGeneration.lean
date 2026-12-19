/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawBranching
public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving

/-!
# First-generation cell systems

Positive affine time and space changes preserve ranks of jumps. This is the deterministic input
for decomposing a cell system at its first generation.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.FirstGeneration

open LampertiPath CellLaw.Measurable CellLaw.Driving CellLaw.Branching

private noncomputable def scaledPath (x : ℝ) (d : ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  x * f (d * t)

private theorem isCadlag_comp {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {d : ℝ≥0} (hd : 0 < d) :
    IsCadlag (fun t => f (d * t)) := by
  have hcont : Continuous (fun t : ℝ≥0 => d * t) := continuous_const.mul continuous_id
  have hmono : StrictMono (fun t : ℝ≥0 => d * t) :=
    fun _ _ hab => mul_lt_mul_of_pos_left hab hd
  constructor
  · intro t
    exact (hf.isRightContinuous (d * t)).comp hcont.continuousAt.continuousWithinAt
      (fun _ hu => mul_lt_mul_of_pos_left hu hd)
  · intro t
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (d * t)
    refine ⟨l, hl.comp ?_⟩
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt,
      by filter_upwards [self_mem_nhdsWithin] with u hu using mul_lt_mul_of_pos_left hu hd⟩

private theorem leftLim_comp {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {d : ℝ≥0}
    (hd : 0 < d) (t : ℝ≥0) :
    Function.leftLim (fun s => f (d * s)) t = Function.leftLim f (d * t) := by
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    apply leftLim_eq_of_tendsto
    apply (hf.tendsto_nhdsLT_leftLim (d * t)).comp
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id).continuousAt,
      by filter_upwards [self_mem_nhdsWithin] with u hu using mul_lt_mul_of_pos_left hu hd⟩

private theorem leftLim_const_mul {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (x : ℝ)
    (t : ℝ≥0) : Function.leftLim (fun s => x * f s) t = x * Function.leftLim f t := by
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).const_mul x)

private theorem isCadlag_scaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {x : ℝ} {d : ℝ≥0} (hd : 0 < d) : IsCadlag (scaledPath x d f) := by
  have hc := isCadlag_comp hf hd
  constructor
  · intro t
    exact (hc.isRightContinuous t).const_mul x
  · intro t
    obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT t
    exact ⟨x * l, hl.const_mul x⟩

private theorem drop_scaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {x : ℝ} {d : ℝ≥0} (hd : 0 < d) (t : ℝ≥0) :
    drop (scaledPath x d f) t = x * drop f (d * t) := by
  change Function.leftLim (fun s => x * f (d * s)) t - x * f (d * t) = _
  rw [leftLim_const_mul (isCadlag_comp hf hd), leftLim_comp hf hd]
  change x * Function.leftLim f (d * t) - x * f (d * t) =
    x * (Function.leftLim f (d * t) - f (d * t))
  rw [mul_sub]

private theorem scaled_absorption {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {x : ℝ} {d : ℝ≥0} (hd : 0 < d) :
    ∀ t ≥ T / d, scaledPath x d f t = 0 := by
  intro t ht
  rw [scaledPath, habs, mul_zero]
  change T ≤ d * t
  simpa only [mul_comm] using (div_le_iff₀ hd).mp ht

private theorem isRankedJump_scaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {x : ℝ} (hx : 0 < x) {d : ℝ≥0} (hd : 0 < d) (j : ℕ) (t : ℝ≥0) :
    IsRankedJump (scaledPath x d f) j t ↔ IsRankedJump f j (d * t) := by
  have hpos : 0 < drop (scaledPath x d f) t ↔ 0 < drop f (d * t) := by
    rw [drop_scaledPath hf hd]
    exact mul_pos_iff_of_pos_left hx
  have hset : {s : ℝ≥0 | drop f (d * t) < drop f s ∨
      (drop f s = drop f (d * t) ∧ s < d * t)} =
      (fun s : ℝ≥0 => d * s) '' {s : ℝ≥0 | drop (scaledPath x d f) t <
        drop (scaledPath x d f) s ∨
        (drop (scaledPath x d f) s = drop (scaledPath x d f) t ∧ s < t)} := by
    ext r
    constructor
    · intro hr
      refine ⟨r / d, ?_, mul_div_cancel₀ _ hd.ne'⟩
      change drop (scaledPath x d f) t < drop (scaledPath x d f) (r / d) ∨
        (drop (scaledPath x d f) (r / d) = drop (scaledPath x d f) t ∧ r / d < t)
      rw [drop_scaledPath hf hd, drop_scaledPath hf hd, mul_div_cancel₀ _ hd.ne']
      rcases hr with h | h
      · exact Or.inl (by exact mul_lt_mul_of_pos_left h hx)
      · apply Or.inr
        refine ⟨congrArg (fun z : ℝ => x * z) h.1, (div_lt_iff₀ hd).mpr ?_⟩
        simpa only [mul_comm] using h.2
    · rintro ⟨s, hs, rfl⟩
      change drop f (d * t) < drop f (d * s) ∨
        (drop f (d * s) = drop f (d * t) ∧ d * s < d * t)
      change drop (scaledPath x d f) t < drop (scaledPath x d f) s ∨
        (drop (scaledPath x d f) s = drop (scaledPath x d f) t ∧ s < t) at hs
      rw [drop_scaledPath hf hd, drop_scaledPath hf hd] at hs
      rcases hs with h | h
      · exact Or.inl (by nlinarith [h])
      · exact Or.inr ⟨(mul_left_cancel₀ hx.ne' h.1), mul_lt_mul_of_pos_left h.2 hd⟩
  have hinj : Injective (fun s : ℝ≥0 => d * s) := fun _ _ h =>
    (mul_left_cancel₀ hd.ne' h)
  constructor
  · intro h
    refine ⟨hpos.mp h.1, ?_⟩
    rw [hset, hinj.encard_image]
    exact h.2
  · intro h
    refine ⟨hpos.mpr h.1, ?_⟩
    have hc := h.2
    rw [hset, hinj.encard_image] at hc
    exact hc

private theorem jumpTime_scaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {x : ℝ} (hx : 0 < x) {d : ℝ≥0} (hd : 0 < d)
    (j : ℕ) : jumpTime (scaledPath x d f) j = jumpTime f j / (d : ℝ≥0∞) := by
  have hg := isCadlag_scaledPath hf (x := x) hd
  have hgabs := scaled_absorption habs hd (x := x)
  by_cases h : ∃ t, IsRankedJump f j t
  · obtain ⟨t, ht⟩ := h
    have htg : IsRankedJump (scaledPath x d f) j (t / d) := by
      apply (isRankedJump_scaledPath hf hx hd j (t / d)).mpr
      simpa only [mul_div_cancel₀ _ hd.ne'] using ht
    rw [jumpTime_of_isRankedJump hg hgabs htg, jumpTime_of_isRankedJump hf habs ht]
    exact ENNReal.coe_div hd.ne'
  · have hn : ∀ t, ¬ IsRankedJump (scaledPath x d f) j t := by
      intro t ht
      exact h ⟨d * t, (isRankedJump_scaledPath hf hx hd j t).mp ht⟩
    have htop (g : ℝ≥0 → ℝ) (hg : ∀ t, ¬ IsRankedJump g j t) : jumpTime g j = ⊤ := by
      rw [jumpTime, iInf_eq_top]
      intro t
      rw [iInf_eq_top]
      intro ht
      exact (hg t ht).elim
    rw [htop _ hn, htop _ (not_exists.mp h)]
    simp

private theorem jumpSize_scaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {x : ℝ} (hx : 0 < x) {d : ℝ≥0} (hd : 0 < d)
    (j : ℕ) : jumpSize (scaledPath x d f) j = x * jumpSize f j := by
  have hg := isCadlag_scaledPath hf (x := x) hd
  have hgabs := scaled_absorption habs hd (x := x)
  by_cases h : ∃ t, IsRankedJump f j t
  · obtain ⟨t, ht⟩ := h
    have htg : IsRankedJump (scaledPath x d f) j (t / d) := by
      apply (isRankedJump_scaledPath hf hx hd j (t / d)).mpr
      simpa only [mul_div_cancel₀ _ hd.ne'] using ht
    rw [jumpSize_of_isRankedJump hg hgabs htg, jumpSize_of_isRankedJump hf habs ht,
      drop_scaledPath hf hd, mul_div_cancel₀ _ hd.ne']
  · have hn : ∀ t, ¬ IsRankedJump (scaledPath x d f) j t := by
      intro t ht
      exact h ⟨d * t, (isRankedJump_scaledPath hf hx hd j t).mp ht⟩
    have htop (g : ℝ≥0 → ℝ) (hg : ∀ t, ¬ IsRankedJump g j t) : jumpTime g j = ⊤ := by
      rw [jumpTime, iInf_eq_top]
      intro t
      rw [iInf_eq_top]
      intro ht
      exact (hg t ht).elim
    change drop (scaledPath x d f) (jumpTime (scaledPath x d f) j).toNNReal =
      x * drop f (jumpTime f j).toNNReal
    rw [htop _ hn, htop _ (not_exists.mp h)]
    simp [drop, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero]

private theorem regular_shift {γ : ℝ} {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers γ y) (j : ℕ) :
    RegularCellDrivers γ (fun w => y (w ++ [j])) :=
  ⟨fun u => hy.cadlag (u ++ [j]), fun u => hy.zero (u ++ [j]),
    fun u => hy.decay (u ++ [j]), fun u => hy.lifetime (u ++ [j]),
    fun u => hy.nonneg (u ++ [j]), fun u => hy.infinite (u ++ [j]),
    fun u => hy.ties (u ++ [j])⟩

private theorem cell_cadlag {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) :
    IsCadlag (cell γ c y u) :=
  (cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
    hy.nonneg hy.infinite hy.ties u).2.1

private theorem cell_absorbed {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) :
    ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c y u t = 0 := by
  obtain ⟨T, -, -, habs, -⟩ := (cell_regularity_of_regular_drivers hc
    hy.cadlag hy.zero hy.decay hy.lifetime hy.nonneg hy.infinite hy.ties u).2.2.2.1
  exact ⟨T, habs⟩

private theorem cell_jumpSize_pos {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) (j : ℕ) :
    0 < jumpSize (cell γ c y u) j := by
  have hr := cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
    hy.nonneg hy.infinite hy.ties u
  obtain ⟨T, habs⟩ := cell_absorbed hc hy u
  obtain ⟨t, ht⟩ := exists_isRankedJump (cell_cadlag hc hy u) habs hr.2.2.2.2.2 j
  rw [jumpSize_of_isRankedJump (cell_cadlag hc hy u) habs ht]
  exact ht.1

/-- The cell systems on a daughter subtree are obtained by the positive initial-size and time
changes of the cell at that daughter's rank. -/
theorem cell_append_singleton {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (j : ℕ) (v : Ulam) (t : ℝ≥0) :
    cell γ c y (v ++ [j]) t = jumpSize (cell γ c y []) j *
      cell γ c (fun w => y (w ++ [j])) v ((jumpSize (cell γ c y []) j).toNNReal ^ (-γ) * t) := by
  let z : Ulam → ℝ≥0 → ℝ := fun w => y (w ++ [j])
  let X := jumpSize (cell γ c y []) j
  let d := X.toNNReal ^ (-γ)
  change cell γ c y (v ++ [j]) t = X * cell γ c z v (d * t)
  have hz : RegularCellDrivers γ z := regular_shift hy j
  have hX : 0 < X := cell_jumpSize_pos hc hy [] j
  have hX0 : 0 ≤ X := hX.le
  have hd : 0 < d := NNReal.rpow_pos (Real.toNNReal_pos.mpr hX)
  induction v generalizing t with
  | nil =>
      simp only [List.nil_append, cell, z, X, d]
      ac_rfl
  | cons k u ih =>
      let F := cell γ c z u
      let G := cell γ c y (u ++ [j])
      obtain ⟨T, hFabs⟩ := cell_absorbed hc hz u
      have hG : ∀ s, G s = scaledPath X d F s := fun s => ih s
      have hs : jumpSize G k = X * jumpSize F k := by
        rw [show G = scaledPath X d F from funext hG]
        exact jumpSize_scaledPath (cell_cadlag hc hz u) hFabs hX hd k
      change jumpSize G k * lamperti γ (y ((k :: u) ++ [j]))
          ((jumpSize G k).toNNReal ^ (-γ) * (c * t)) =
        X * (jumpSize F k * lamperti γ (z (k :: u))
          ((jumpSize F k).toNNReal ^ (-γ) * (c * (d * t))))
      have hclock : d * (jumpSize F k).toNNReal ^ (-γ) * (c * t) =
          (jumpSize F k).toNNReal ^ (-γ) * (c * (d * t)) := by ac_rfl
      rw [hs, Real.toNNReal_mul hX0, NNReal.mul_rpow, hclock]
      simp only [z, List.cons_append]
      ac_rfl

/-- Birth times in a daughter subtree are obtained by the inverse of the time change used for
cell ages. All times are extended nonnegative reals, so unborn subtrees are included. -/
theorem birthTime_append_singleton {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (j : ℕ) (v : Ulam) :
    birthTime γ c y (v ++ [j]) = jumpTime (cell γ c y []) j +
      ((jumpSize (cell γ c y []) j).toNNReal ^ γ : ℝ≥0) *
        birthTime γ c (fun w => y (w ++ [j])) v := by
  let z : Ulam → ℝ≥0 → ℝ := fun w => y (w ++ [j])
  let X := jumpSize (cell γ c y []) j
  let R := jumpTime (cell γ c y []) j
  let Q := X.toNNReal ^ γ
  let d := X.toNNReal ^ (-γ)
  change birthTime γ c y (v ++ [j]) = R + (Q : ℝ≥0∞) * birthTime γ c z v
  have hz : RegularCellDrivers γ z := regular_shift hy j
  have hX : 0 < X := cell_jumpSize_pos hc hy [] j
  have hd : 0 < d := NNReal.rpow_pos (Real.toNNReal_pos.mpr hX)
  have hQ : Q = d⁻¹ := by
    dsimp only [Q, d]
    rw [NNReal.rpow_neg, inv_inv]
  induction v with
  | nil => simp [birthTime, birthAge, R]
  | cons k u ih =>
      let F := cell γ c z u
      let G := cell γ c y (u ++ [j])
      obtain ⟨T, hFabs⟩ := cell_absorbed hc hz u
      have hG : G = scaledPath X d F := funext fun t => cell_append_singleton hc hy j u t
      have ht0 : jumpTime G k = jumpTime F k / (d : ℝ≥0∞) := by
        rw [show G = scaledPath X d F from hG]
        exact jumpTime_scaledPath (cell_cadlag hc hz u) hFabs hX hd k
      have ht : jumpTime G k = (Q : ℝ≥0∞) * jumpTime F k := by
        rw [ht0, ENNReal.div_eq_inv_mul]
        have hcoe : ((d : ℝ≥0) : ℝ≥0∞)⁻¹ = Q := by
          rw [hQ]
          exact (ENNReal.coe_inv hd.ne').symm
        rw [hcoe]
      change birthTime γ c y (u ++ [j]) + jumpTime G k =
        R + (Q : ℝ≥0∞) * (birthTime γ c z u + jumpTime F k)
      rw [ih, ht, mul_add]
      ac_rfl

/-- Absolute-time cells on a daughter subtree. The explicit gate at `jumpTime` also covers
times before the daughter is born; unborn subtrees have zero contribution. -/
theorem cellAt_append_singleton {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (j : ℕ) (v : Ulam) (t : ℝ≥0) :
    cellAt γ c y (v ++ [j]) t =
      if jumpTime (cell γ c y []) j ≤ (t : ℝ≥0∞) then
        jumpSize (cell γ c y []) j * cellAt γ c (fun w => y (w ++ [j])) v
          ((jumpSize (cell γ c y []) j).toNNReal ^ (-γ) *
            (t - (jumpTime (cell γ c y []) j).toNNReal))
      else 0 := by
  let z : Ulam → ℝ≥0 → ℝ := fun w => y (w ++ [j])
  let X := jumpSize (cell γ c y []) j
  let R := jumpTime (cell γ c y []) j
  let Q := X.toNNReal ^ γ
  let d := X.toNNReal ^ (-γ)
  let B := birthTime γ c z v
  change cellAt γ c y (v ++ [j]) t =
    if R ≤ (t : ℝ≥0∞) then X * cellAt γ c z v (d * (t - R.toNNReal)) else 0
  have hz : RegularCellDrivers γ z := regular_shift hy j
  have hX : 0 < X := cell_jumpSize_pos hc hy [] j
  have hd : 0 < d := NNReal.rpow_pos (Real.toNNReal_pos.mpr hX)
  have hQ : 0 < Q := NNReal.rpow_pos (Real.toNNReal_pos.mpr hX)
  have hdq : Q * d = 1 := by
    dsimp only [Q, d]
    rw [NNReal.rpow_neg]
    exact mul_inv_cancel₀ (NNReal.rpow_pos (Real.toNNReal_pos.mpr hX)).ne'
  obtain ⟨T, hrootAbs⟩ := cell_absorbed hc hy []
  obtain ⟨r, hr⟩ := exists_isRankedJump (cell_cadlag hc hy []) hrootAbs
    (cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
      hy.nonneg hy.infinite hy.ties []).2.2.2.2.2 j
  have htime := jumpTime_of_isRankedJump (cell_cadlag hc hy []) hrootAbs hr
  have hR : R ≠ ⊤ := by
    dsimp only [R]
    rw [htime]
    exact ENNReal.coe_ne_top
  have hRe : R = (R.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hR).symm
  have hborn : birthTime γ c y (v ++ [j]) = R + (Q : ℝ≥0∞) * B :=
    birthTime_append_singleton hc hy j v
  by_cases hroot : R ≤ (t : ℝ≥0∞)
  · by_cases hb : B = ⊤
    · rw [hb, ENNReal.mul_top (by exact_mod_cast hQ.ne'), add_top] at hborn
      have hdne : (d : ℝ≥0∞) * ((t : ℝ≥0∞) - R.toNNReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sub_ne_top ENNReal.coe_ne_top)
      simp [cellAt, hborn, hb, hroot, B, hdne]
    · let b := B.toNNReal
      have hbe : B = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hb).symm
      have hcompare : R + (Q : ℝ≥0∞) * B ≤ (t : ℝ≥0∞) ↔
          B ≤ (d * (t - R.toNNReal) : ℝ≥0) := by
        rw [hbe, hRe, ENNReal.toNNReal_coe]
        have hscale : b ≤ d * (t - R.toNNReal) ↔ Q * b ≤ t - R.toNNReal := by
          constructor
          · intro h
            have hm := mul_le_mul_of_nonneg_left h hQ.le
            simpa only [← mul_assoc, hdq, one_mul] using hm
          · intro h
            apply le_of_mul_le_mul_left _ hQ
            simpa only [← mul_assoc, hdq, one_mul] using h
        have hsum : R.toNNReal + Q * b ≤ t ↔ Q * b ≤ t - R.toNNReal := by
          rw [add_comm (R.toNNReal) (Q * b)]
          have hroot' : R.toNNReal ≤ t := by
            rw [hRe] at hroot
            exact_mod_cast hroot
          exact (le_tsub_iff_right hroot').symm
        norm_cast
        exact hsum.trans hscale.symm
      have htotalNN : (R + (Q : ℝ≥0∞) * B).toNNReal = R.toNNReal + Q * b := by
        rw [hbe, hRe]
        exact_mod_cast rfl
      rw [cellAt, hborn]
      by_cases hbirth : B ≤ (d * (t - R.toNNReal) : ℝ≥0)
      · have hbirth' : B ≤ (d * (t - R.toNNReal) : ℝ≥0) := hbirth
        have hclock : d * (t - (R + (Q : ℝ≥0∞) * B).toNNReal) =
            d * (t - R.toNNReal) - b := by
          rw [htotalNN, tsub_add_eq_tsub_tsub]
          apply mul_left_cancel₀ hQ.ne'
          symm
          calc
            Q * (d * (t - R.toNNReal) - b) = Q * d * (t - R.toNNReal) - Q * b :=
              by rw [mul_assoc, mul_tsub]
            _ = (Q * d) * (t - R.toNNReal) - Q * b := by rw [mul_assoc]
            _ = 1 * (t - R.toNNReal) - Q * b := by rw [hdq]
            _ = t - R.toNNReal - Q * b := by rw [one_mul]
          all_goals rw [← mul_assoc, hdq, one_mul]
        rw [ite_eq_left (hcompare.mpr hbirth), ite_eq_left hroot, cellAt,
          ite_eq_left hbirth]
        rw [cell_append_singleton hc hy j v, hclock]
      · have hbirth' : ¬ B ≤ (d : ℝ≥0∞) * ((t : ℝ≥0∞) - R.toNNReal) := by
          exact_mod_cast hbirth
        have hfalse : ¬ R + (Q : ℝ≥0∞) * B ≤ (t : ℝ≥0∞) := by
          exact fun hle => hbirth (hcompare.mp hle)
        rw [ite_eq_right hfalse, ite_eq_left hroot, cellAt, ite_eq_right hbirth, mul_zero]
  · have hnot : ¬ R + (Q : ℝ≥0∞) * B ≤ (t : ℝ≥0∞) := by
      intro hle
      exact hroot ((self_le_add_right R _).trans hle)
    simp [cellAt, hborn, hnot, hroot]

/-- Almost-sure first-generation decomposition for a random driving system. -/
theorem firstGeneration_append_singleton_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (j : ℕ) (v : Ulam) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ,
      (cell γ c (ξ ω) (v ++ [j]) t = jumpSize (cell γ c (ξ ω) []) j *
          cell γ c (shiftDrivers j ξ ω) v ((jumpSize (cell γ c (ξ ω) []) j).toNNReal ^ (-γ) * t) ∧
        birthTime γ c (ξ ω) (v ++ [j]) = jumpTime (cell γ c (ξ ω) []) j +
          ((jumpSize (cell γ c (ξ ω) []) j).toNNReal ^ γ : ℝ≥0) *
            birthTime γ c (shiftDrivers j ξ ω) v) ∧
      (cellAt γ c (ξ ω) (v ++ [j]) t =
        if jumpTime (cell γ c (ξ ω) []) j ≤ (t : ℝ≥0∞) then
          jumpSize (cell γ c (ξ ω) []) j * cellAt γ c (shiftDrivers j ξ ω) v
            ((jumpSize (cell γ c (ξ ω) []) j).toNNReal ^ (-γ) *
              (t - (jumpTime (cell γ c (ξ ω) []) j).toNNReal))
        else 0) := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  filter_upwards [heq] with ω hω
  have heq' : η ω = ξ ω := by funext u t; exact hω u t
  have hshift : shiftDrivers j ξ ω = fun w => ξ ω (w ++ [j]) := rfl
  exact ⟨⟨by simpa only [heq', hshift] using cell_append_singleton hc (hreg ω) j v t,
    by simpa only [heq', hshift] using birthTime_append_singleton hc (hreg ω) j v⟩,
    by simpa only [heq', hshift] using cellAt_append_singleton hc (hreg ω) j v t⟩

end PlanarMapsGrowthFragmentations.CellLaw.FirstGeneration
