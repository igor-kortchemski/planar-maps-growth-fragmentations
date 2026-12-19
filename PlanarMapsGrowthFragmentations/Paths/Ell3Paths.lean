/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Contraction

/-!
# Ranked paths: the càdlàg property and `J₁` convergence

Let `x j : ℝ≥0 → ℝ`, `j ∈ J`, be nonnegative paths whose tails `∑_{j ∉ F} x_j(t)³` are small,
uniformly on compact time intervals, when the finite set `F` is large.

* `isCadlag_ranked`: if every `x j` is càdlàg, so is `t ↦ ranked (x · t)`.
* `dist_ranked_path_cube_le`: the deterministic bound, for one time change, of the distance of two
  ranked paths by their distance on `F` and the two tails.
* `exists_timeChange_ranked`: the same bound in the form of the criterion `j1Tendsto_iff`.
* `j1Tendsto_ranked`: `J₁` convergence on all finite sets and small tails give `J₁` convergence of
  the ranked paths.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal Uniformity

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

variable {J : Type*}

/-! ## A criterion for `J₁` convergence -/

private theorem exists_diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, P (κ n) n := by
  choose N hN using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => N k ≤ n) n, tendsto_atTop.2 fun K => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max K (N K))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ _ (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn)

/-- **Criterion for `J₁` convergence.** The time change may depend on the horizon `T` and on the
precision `ε`. -/
theorem j1Tendsto_iff {E : Type*} [PseudoMetricSpace E] {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} :
    J1Tendsto f g ↔ ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∃ c : ℝ≥0 ≃o ℝ≥0,
      (∀ t, dist (c t) t ≤ ε) ∧ ∀ t ≤ T, dist (f n (c t)) (g t) ≤ ε := by
  classical
  constructor
  · rintro ⟨c, hc, hf⟩ T ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hc ε hε,
      Metric.tendstoUniformlyOn_iff.1 (hf T) ε hε] with n h₁ h₂
    refine ⟨c n, fun t => ?_, fun t ht => ?_⟩
    · rw [dist_comm]
      exact (h₁ t).le
    · rw [dist_comm]
      exact (h₂ t ht).le
  · intro h
    let P : ℕ → ℕ → Prop := fun k n => ∃ c : ℝ≥0 ≃o ℝ≥0,
      (∀ t, dist (c t) t ≤ 1 / ((k : ℝ) + 1)) ∧
        ∀ t ≤ (k : ℝ≥0), dist (f n (c t)) (g t) ≤ 1 / ((k : ℝ) + 1)
    obtain ⟨κ, hκ, hP⟩ := exists_diagonal (P := P) fun k => h k _ (by positivity)
    have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, 1 / ((κ n : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ).eventually (gt_mem_nhds hε)
    let c : ℕ → ℝ≥0 ≃o ℝ≥0 := fun n => if h : P (κ n) n then h.choose else OrderIso.refl _
    have hc (n : ℕ) (hn : P (κ n) n) : (∀ t, dist (c n t) t ≤ 1 / ((κ n : ℝ) + 1)) ∧
        ∀ t ≤ (κ n : ℝ≥0), dist (f n (c n t)) (g t) ≤ 1 / ((κ n : ℝ) + 1) := by
      have heq : c n = hn.choose := dite_eq_left hn
      rw [heq]
      exact hn.choose_spec
    refine ⟨c, Metric.tendstoUniformly_iff.2 fun ε hε => ?_, fun T =>
      Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
    · filter_upwards [hP, hsmall ε hε] with n hn hnε t
      rw [dist_comm]
      exact ((hc n hn).1 t).trans_lt hnε
    · obtain ⟨K, hK⟩ := exists_nat_ge T
      filter_upwards [hP, hsmall ε hε, hκ.eventually (eventually_ge_atTop K)] with n hn hnε hnK t ht
      rw [dist_comm]
      refine ((hc n hn).2 t ?_).trans_lt hnε
      exact (mem_Iic.1 ht).trans (hK.trans (by exact_mod_cast hnK))

/-- `J₁` convergence is preserved by Lipschitz maps, with the same time changes. -/
theorem J1Tendsto.comp_lipschitz {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) {K : ℝ≥0} {Φ : E → E'}
    (hΦ : LipschitzWith K Φ) : J1Tendsto (fun n t => Φ (f n t)) fun t => Φ (g t) := by
  obtain ⟨c, hc, hf⟩ := h
  exact ⟨c, hc, fun T => hΦ.uniformContinuous.comp_tendstoUniformlyOn (hf T)⟩

/-! ## Finite families -/

/-- Ranking is Lipschitz on finite families, for the maximum distance. -/
theorem lipschitzWith_ranked [Fintype J] :
    LipschitzWith (Fintype.card J + 1) (ranked : (J → ℝ) → Ell3Dec) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have hN : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  have h := dist_ranked_cube_le_fintype (fun j => max (x j) 0) (fun j => max (y j) 0)
    (fun j => le_max_right _ _) fun j => le_max_right _ _
  rw [ranked_max_zero, ranked_max_zero] at h
  have hsum : ∑ j, |max (x j) 0 - max (y j) 0| ^ 3 ≤ ∑ _j : J, dist x y ^ 3 := by
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) ?_ 3
    exact (abs_max_sub_max_le_abs (x j) (y j) 0).trans (dist_le_pi_dist x y j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card J : ℝ) ≤ ((Fintype.card J : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hN 3, pow_nonneg hN 2]
  calc
    dist (ranked x) (ranked y) ^ 3 ≤ (Fintype.card J : ℝ) * dist x y ^ 3 := h.trans hsum
    _ ≤ ((Fintype.card J : ℝ) + 1) ^ 3 * dist x y ^ 3 := by gcongr
    _ = (((Fintype.card J + 1 : ℝ≥0) : ℝ) * dist x y) ^ 3 := by push_cast; ring

/-- `J₁` convergence of finite families of paths implies that of the ranked paths. -/
theorem j1Tendsto_ranked_fintype [Fintype J] {f : ℕ → ℝ≥0 → J → ℝ} {g : ℝ≥0 → J → ℝ}
    (h : J1Tendsto f g) : J1Tendsto (fun n t => ranked (f n t)) fun t => ranked (g t) :=
  J1Tendsto.comp_lipschitz h lipschitzWith_ranked

/-! ## The càdlàg property -/

private theorem tendsto_dist_ranked {ι : Type*} {m : Filter ι} {u v : ι → ℝ≥0} {T : ℝ≥0}
    (x : J → ℝ≥0 → ℝ) (hx : ∀ j t, 0 ≤ x j t)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ F : Finset J, ∀ t ≤ T,
      cubeTail F (fun j => x j t) ≤ ENNReal.ofReal ε)
    (hu : ∀ᶠ i in m, u i ≤ T) (hv : ∀ᶠ i in m, v i ≤ T)
    (huv : ∀ j, Tendsto (fun i => x j (u i) - x j (v i)) m (𝓝 0)) :
    Tendsto (fun i => dist (ranked fun j => x j (u i)) (ranked fun j => x j (v i))) m (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε ^ 3 / 3 := by positivity
  obtain ⟨F, hF⟩ := htail _ he
  have hsum : Tendsto (fun i => ∑ j ∈ F, |x j (u i) - x j (v i)| ^ 3) m (𝓝 0) := by
    have h := tendsto_finsetSum F fun j _ => ((huv j).abs.pow 3)
    simpa using h
  filter_upwards [hu, hv, hsum.eventually (gt_mem_nhds he)] with i hui hvi hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have h := dist_ranked_cube_le_of_cubeTail_le F _ _ (fun j => hx j (u i)) (fun j => hx j (v i))
    he.le he.le (hF _ hui) (hF _ hvi)
  exact lt_of_pow_lt_pow_left₀ 3 hε.le (by linarith)

/-- **Ranked paths are càdlàg** when the coordinates are, and the tails are uniformly small on
compact time intervals. -/
theorem isCadlag_ranked (x : J → ℝ≥0 → ℝ) (hx : ∀ j t, 0 ≤ x j t) (hc : ∀ j, IsCadlag (x j))
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ F : Finset J, ∀ t ≤ T,
      cubeTail F (fun j => x j t) ≤ ENNReal.ofReal ε) :
    IsCadlag fun t => ranked fun j => x j t where
  isRightContinuous t := by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine tendsto_dist_ranked (u := fun s => s) (v := fun _ => t) (T := t + 1) x hx
      (htail (t + 1)) ?_ (Eventually.of_forall fun _ => le_self_add) fun j => ?_
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))
    · simpa using ((hc j).isRightContinuous t).tendsto.sub_const (x j t)
  tendsto_nhdsLT t := by
    rcases (𝓝[<] t).eq_or_neBot with hbot | hne
    · exact ⟨0, by rw [hbot]; exact tendsto_bot⟩
    · rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff]
      refine ⟨hne, tendsto_uniformity_iff_dist_tendsto_zero.2 ?_⟩
      have hle : ∀ᶠ s in 𝓝[<] t, s ≤ t := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (mem_Iio.1 hs).le
      refine tendsto_dist_ranked (u := fun p : ℝ≥0 × ℝ≥0 => p.1) (v := fun p => p.2) (T := t)
        x hx (htail t) (tendsto_fst.eventually hle) (tendsto_snd.eventually hle) fun j => ?_
      obtain ⟨l, hl⟩ := (hc j).tendsto_nhdsLT t
      simpa using (hl.comp tendsto_fst).sub (hl.comp tendsto_snd)

/-! ## Truncation -/

/-- **Quantitative truncation for paths.** After the time change `c`, the cubed distance of the
ranked paths on `[0, T]` is at most `|F| η³ + ε + δ`, where `η` bounds the distance on the finite
set `F` and `ε`, `δ` bound the tails outside `F`. -/
theorem dist_ranked_path_cube_le (F : Finset J) (x y : J → ℝ≥0 → ℝ)
    (hx : ∀ j t, 0 ≤ x j t) (hy : ∀ j t, 0 ≤ y j t) (c : ℝ≥0 → ℝ≥0) {T T' : ℝ≥0}
    (hc : ∀ t ≤ T, c t ≤ T') {η ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hF : ∀ t ≤ T, dist (fun j : F => y j (c t)) (fun j : F => x j t) ≤ η)
    (htx : ∀ t ≤ T, cubeTail F (fun j => x j t) ≤ ENNReal.ofReal ε)
    (hty : ∀ t ≤ T', cubeTail F (fun j => y j t) ≤ ENNReal.ofReal δ) {t : ℝ≥0} (ht : t ≤ T) :
    dist (ranked fun j => y j (c t)) (ranked fun j => x j t) ^ 3 ≤ F.card * η ^ 3 + ε + δ := by
  have h := dist_ranked_cube_le_of_cubeTail_le F _ _ (fun j => hy j (c t)) (fun j => hx j t)
    hδ hε (hty _ (hc t ht)) (htx t ht)
  have hsum : ∑ j ∈ F, |y j (c t) - x j t| ^ 3 ≤ F.card * η ^ 3 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul F _ _ fun j hj => pow_le_pow_left₀ (abs_nonneg _) ?_ 3
    exact (dist_le_pi_dist (fun j : F => y j (c t)) (fun j : F => x j t) ⟨j, hj⟩).trans (hF t ht)
  linarith

/-- For every finite set `F` and every precision `ε` there is `η > 0` such that: if a time change
moves times by at most `η` and brings the two families within `η` of each other on `F` and on
`[0, T]`, and if both tails outside `F` are at most `ε³ / 3` on `[0, T + 1]`, then the same time
change moves times by at most `ε` and brings the ranked paths within `ε` on `[0, T]`. The number `η`
depends only on `ε` and on the cardinality of `F`, hence neither on `T` nor on the paths. -/
theorem exists_timeChange_ranked (F : Finset J) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (x y : J → ℝ≥0 → ℝ), (∀ j t, 0 ≤ x j t) → (∀ j t, 0 ≤ y j t) →
      ∀ (T : ℝ≥0) (c : ℝ≥0 ≃o ℝ≥0), (∀ t, dist (c t) t ≤ η) →
      (∀ t ≤ T, dist (fun j : F => y j (c t)) (fun j : F => x j t) ≤ η) →
      (∀ t ≤ T + 1, cubeTail F (fun j => x j t) ≤ ENNReal.ofReal (ε ^ 3 / 3)) →
      (∀ t ≤ T + 1, cubeTail F (fun j => y j t) ≤ ENNReal.ofReal (ε ^ 3 / 3)) →
      (∀ t, dist (c t) t ≤ ε) ∧
        ∀ t ≤ T, dist (ranked fun j => y j (c t)) (ranked fun j => x j t) ≤ ε := by
  have he : 0 < ε ^ 3 / 3 := by positivity
  have hN : (0 : ℝ) < F.card + 1 := by positivity
  refine ⟨min (min ε 1) (ε ^ 3 / 3 / (F.card + 1)), by positivity, ?_⟩
  set η := min (min ε 1) (ε ^ 3 / 3 / (F.card + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hηN : η * (F.card + 1) ≤ ε ^ 3 / 3 := (le_div_iff₀ hN).1 (min_le_right _ _)
  intro x y hx hy T c hc hF htx hty
  refine ⟨fun t => (hc t).trans hηε, fun t ht => ?_⟩
  have hcT (t : ℝ≥0) (ht : t ≤ T) : c t ≤ T + 1 := by
    have h := (abs_le.1 ((NNReal.dist_eq _ _).symm.le.trans (hc t))).2
    have ht' : (t : ℝ) ≤ T := ht
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  have h := dist_ranked_path_cube_le F x y hx hy c hcT he.le he.le hF
    (fun t ht => htx t (ht.trans le_self_add)) hty ht
  have hcube : η ^ 3 ≤ η := pow_le_of_le_one hη0.le hη1 (by norm_num)
  have hcard : (F.card : ℝ) * η ^ 3 ≤ ε ^ 3 / 3 := by
    calc
      (F.card : ℝ) * η ^ 3 ≤ F.card * η := by gcongr
      _ ≤ η * (F.card + 1) := by linarith
      _ ≤ ε ^ 3 / 3 := hηN
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hε.le (by linarith)

/-- **Truncation lemma** for paths, followed by the ranking. Assume that on every finite
set `F` the paths `(xn n j)_{j ∈ F}` converge to `(x j)_{j ∈ F}` for `J₁`, with one time
change for all coordinates, and that on every `[0, T]` the tails of the limit, and those of `xn n`
for `n` large, are small outside some finite set. Then the ranked paths converge for `J₁`. -/
theorem j1Tendsto_ranked (xn : ℕ → J → ℝ≥0 → ℝ) (x : J → ℝ≥0 → ℝ)
    (hxn : ∀ n j t, 0 ≤ xn n j t) (hx : ∀ j t, 0 ≤ x j t)
    (hfin : ∀ F : Finset J, J1Tendsto (fun n t (j : F) => xn n j t) fun t (j : F) => x j t)
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ F : Finset J,
      (∀ t ≤ T, cubeTail F (fun j => x j t) ≤ ENNReal.ofReal ε) ∧
        ∀ᶠ n in atTop, ∀ t ≤ T, cubeTail F (fun j => xn n j t) ≤ ENNReal.ofReal ε) :
    J1Tendsto (fun n t => ranked fun j => xn n j t) fun t => ranked fun j => x j t := by
  refine j1Tendsto_iff.2 fun T ε hε => ?_
  obtain ⟨F, hF, hFn⟩ := htail (T + 1) (ε ^ 3 / 3) (by positivity)
  obtain ⟨η, hη, H⟩ := exists_timeChange_ranked F hε
  filter_upwards [hFn, j1Tendsto_iff.1 (hfin F) T η hη] with n hn ⟨c, hc, hcF⟩
  exact ⟨c, H x (xn n) hx (hxn n) T c hc hcF hF hn⟩

/-- The truncation lemma with the tails of `xn n` controlled by an upper limit of suprema. -/
theorem j1Tendsto_ranked_of_limsup (xn : ℕ → J → ℝ≥0 → ℝ) (x : J → ℝ≥0 → ℝ)
    (hxn : ∀ n j t, 0 ≤ xn n j t) (hx : ∀ j t, 0 ≤ x j t)
    (hfin : ∀ F : Finset J, J1Tendsto (fun n t (j : F) => xn n j t) fun t (j : F) => x j t)
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ F : Finset J,
      (⨆ t ∈ Iic T, cubeTail F (fun j => x j t)) ≤ ENNReal.ofReal ε ∧
        limsup (fun n => ⨆ t ∈ Iic T, cubeTail F (fun j => xn n j t)) atTop ≤ ENNReal.ofReal ε) :
    J1Tendsto (fun n t => ranked fun j => xn n j t) fun t => ranked fun j => x j t := by
  refine j1Tendsto_ranked xn x hxn hx hfin fun T ε hε => ?_
  obtain ⟨F, hF, hFn⟩ := htail T (ε / 2) (half_pos hε)
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
  refine ⟨F, fun t ht => ?_, ?_⟩
  · exact (le_iSup₂ (f := fun t (_ : t ∈ Iic T) => cubeTail F fun j => x j t) t ht).trans
      (hF.trans hlt.le)
  · filter_upwards [eventually_lt_of_limsup_lt (hFn.trans_lt hlt)] with n hn t ht
    exact (le_iSup₂ (f := fun t (_ : t ∈ Iic T) => cubeTail F fun j => xn n j t) t ht).trans hn.le

end NodeB2

end PlanarMapsGrowthFragmentations
