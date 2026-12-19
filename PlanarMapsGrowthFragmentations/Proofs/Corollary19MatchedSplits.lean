/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Synchronization
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGenealogy
public import PlanarMapsGrowthFragmentations.Paths.RankedJumpsMarked
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemBirth
public import PlanarMapsGrowthFragmentations.Twigs.Minima

/-!
# Matching an actual marked split with a peeling clock
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node K4InverseSampling

private theorem floor_drop_at_index {a : ℝ≥0} (ha : 0 < a) (w : ℕ → ℝ) (k : ℕ) :
    drop (meshPath a w) ((k + 1 : ℝ≥0) / a) = w k - w (k + 1) := by
  let t : ℝ≥0 := (k + 1 : ℝ≥0) / a
  let l : ℝ≥0 := (k : ℝ≥0) / a
  have hlt : l < t := by dsimp [l, t]; gcongr; exact lt_add_one _
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨l, hlt⟩
  have he : Function.leftLim (meshPath a w) t = w k := by
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hlt)]
      with s hs hl
    have hlow : k ≤ ⌊a * s⌋₊ := by
      apply (Nat.le_floor_iff zero_le).mpr
      rw [mul_comm, ← div_le_iff₀ ha]
      exact hl
    have hh : ⌊a * s⌋₊ < k + 1 := by
      rw [Nat.floor_lt zero_le, Nat.cast_add, Nat.cast_one, mul_comm, ← lt_div_iff₀ ha]
      exact hs
    have hf : ⌊a * s⌋₊ = k := by omega
    rw [meshPath, hf]
  have hw : meshPath a w t = w (k + 1) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using meshPath_index ha w (k + 1)
  exact congrArg₂ (· - ·) he hw

/-- If the macroscopic daughter mark at a matched split tends to its limiting drop,
the discrete post-split index is the right-hand mesh cut selected by any converging
peeling clock. -/
theorem eventually_ceil_eq_of_matched_split {p k : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n) {w : ℕ → ℕ → ℕ × ℕ} {x : ℝ≥0 → ℝ}
    (hx : IsCadlag x) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hpath : ∀ R : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (fun i => ((w n i).1 : ℝ) / p n) (align n t)) x atTop (Iic R))
    {s : ℝ≥0} (hs : 0 < drop x s)
    (hmark : Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 (drop x s)))
    (htime : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / a n) atTop (𝓝 s))
    (hlegal : ∀ᶠ n in atTop, LegalMark (w n (k n)).1 (w n (k n + 1)).1 (w n (k n)).2) :
    ∀ᶠ n in atTop, ⌈a n * align n s⌉₊ = k n + 1 := by
  let f (n : ℕ) := meshPath (a n) (fun i => ((w n i).1 : ℝ) / p n)
  let z (n : ℕ) := ((k n + 1 : ℕ) : ℝ≥0) / a n
  let δ := drop x s / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hrec : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hp
  have hjump : ∀ᶠ n in atTop, δ < |drop (f n) (z n)| := by
    filter_upwards [hlegal, hmark.eventually_const_lt (by dsimp [δ]; linarith : 2 * δ < drop x s),
      hrec.eventually_lt_const hδ, hp.eventually_gt_atTop 0] with n hn hm hr hpn
    have hpos : 0 < (w n (k n)).2 := by
      by_contra! h
      simp only [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hm
      linarith
    have hsplit : (w n (k n)).1 + 1 = (w n (k n + 1)).1 + (w n (k n)).2 := by
      rcases hn with h | h | h | h
      · omega
      · omega
      · omega
      · exact h.2.2.2.symm
    change δ < |drop (meshPath (a n) (fun i => ((w n i).1 : ℝ) / p n)) (z n)|
    simp only [z, Nat.cast_add, Nat.cast_one, floor_drop_at_index (ha n)]
    have heq : ((w n (k n)).1 : ℝ) / p n - ((w n (k n + 1)).1 : ℝ) / p n =
        ((w n (k n)).2 : ℝ) / p n - 1 / p n := by
      have he : ((w n (k n)).1 : ℝ) + 1 = (w n (k n + 1)).1 + (w n (k n)).2 := by
        exact_mod_cast hsplit
      field_simp
      linarith
    rw [heq]
    exact (by linarith : δ < ((w n (k n)).2 : ℝ) / p n - 1 / p n).trans_le (le_abs_self _)
  have he := eventually_clock_eq_of_jump
    (fun n => isCadlag_sampledFloor n) hx halign hpath htime hδ hjump
  filter_upwards [he] with n hn
  rw [hn]
  rw [mul_comm, div_mul_cancel₀ _ (ha n).ne', Nat.ceil_natCast]

where
  isCadlag_sampledFloor (n : ℕ) : IsCadlag (meshPath (a n) (fun i => ((w n i).1 : ℝ) / p n)) :=
    K4Clocks.isCadlag_natFloorPath _ (a n).2 (fun i => ((w n i).1 : ℝ) / p n)

/-- When the matched positive mark has a unique perimeter in the discrete career, its
index is the actual split index of the ranked daughter in the triangulation. -/
theorem bornAt_of_unique_rankedMark {A : PeelingAlgorithm} {T : Triangulation}
    (hE : Twigs.Ends A T) {u : Ulam} {j k : ℕ}
    (hk : IsRankedMark (fun i => ((A.cycle T u i).length, A.daughterSize T u i)) j k)
    (hu : ∀ i, A.daughterSize T u i = A.daughterSize T u k → i = k) :
    Twigs.BornAt A T u j k := by
  have he : (A.cycle T (j :: u) 0).length = A.daughterSize T u k :=
    (twig_birth_eq_rankedDaughter hE u j).trans (rankedDaughter_eq_of_isRankedMark hk)
  have hn : A.twigStart T (j :: u) ≠ none := by
    intro h
    have hz : (A.cycle T (j :: u) 0).length = 0 := by simp [PeelingAlgorithm.cycle, h]
    exact hk.1.ne' (he.symm.trans hz)
  obtain ⟨i, hi⟩ := Twigs.exists_bornAt hn
  rwa [hu i (hi.daughterSize_eq.trans he)] at hi

private theorem arrival_unit (k : ℕ) : twigArrival (fun _ => 1) k = k := by
  simp [twigArrival]

private theorem poissonCareer_unit (p : ℕ) (w : ℕ → ℕ × ℕ) :
    poissonCareer p (w, fun _ => 1) =
      meshPath (twigRate p) (fun k => ((w k).1 : ℝ) / p) := by
  funext t
  change ((w (holdingIndex (fun _ => 1) (twigRate p * t))).1 : ℝ) / p =
    ((w ⌊twigRate p * t⌋₊).1 : ℝ) / p
  have h : holdingIndex (fun _ => 1) (twigRate p * t) = ⌊((twigRate p * t : ℝ≥0) : ℝ)⌋₊ := by
    apply holdingIndex_eq (fun _ => zero_lt_one)
    · rw [arrival_unit]
      exact Nat.floor_le (by positivity)
    · rw [arrival_unit, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
  rw [h]
  rfl

private theorem eventually_unique_mark_of_mesh {p k : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (htop : Tendsto p atTop atTop) {w : ℕ → ℕ → ℕ × ℕ}
    (hlegal : ∀ n i, LegalMark (w n i).1 (w n (i + 1)).1 (w n i).2)
    {x : ℝ≥0 → ℝ} (hx : LampertiPath.CellPathRegularity x)
    (hpath : J1Tendsto (fun n => meshPath (twigRate (p n))
      (fun i => ((w n i).1 : ℝ) / p n)) x)
    (htail : ∀ δ > (0 : ℝ), ∃ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ T,
      |meshPath (twigRate (p n)) (fun i => ((w n i).1 : ℝ) / p n) t| ≤ δ)
    {s : ℝ≥0} (hs : 0 < drop x s)
    (hm : Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 (drop x s))) :
    ∀ᶠ n in atTop, ∀ i, (w n i).2 = (w n (k n)).2 → i = k n := by
  let d := drop x s
  let f (n : ℕ) := meshPath (twigRate (p n)) (fun i => ((w n i).1 : ℝ) / p n)
  let a (n : ℕ) (i : ℕ) : ℝ≥0 := ((i + 1 : ℕ) : ℝ≥0) / twigRate (p n)
  obtain ⟨_, hcx, _, ⟨T, _, _, h0, _⟩, hinj, _⟩ := hx
  obtain ⟨c, hc, hcomp⟩ := hpath
  have hcad n : IsCadlag (f n) :=
    K4Clocks.isCadlag_natFloorPath _ (twigRate (p n)).2 (fun i => ((w n i).1 : ℝ) / p n)
  have herror : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, dist (f n (c n t)) (x t) ≤ ε := by
    intro ε hε
    obtain ⟨V, hV⟩ := htail ε hε
    let R := max (V + 1) T
    filter_upwards [hV, Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp (hcomp R) ε hε] with n hn hcn hval t
    rcases le_or_gt t R with h | h
    · exact (dist_comm _ _).trans_le (hval t h).le
    · have hnear := hcn t
      rw [id_eq, NNReal.dist_eq] at hnear
      have hh : (V : ℝ) + 1 < t := by exact_mod_cast (le_max_left (V + 1) T).trans_lt h
      have hVt : V ≤ c n t := by
        exact_mod_cast (show (V : ℝ) ≤ (c n t : ℝ) by linarith [(abs_lt.mp hnear).2])
      rw [h0 t ((le_max_right _ _).trans h.le), Real.dist_eq, sub_zero]
      exact hn _ hVt
  have hmark : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
      |((w n i).2 : ℝ) / p n - max (drop x ((c n).symm (a n i))) 0| ≤ ε := by
    intro ε hε
    have hr := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp htop
    filter_upwards [herror (ε / 4) (by positivity), hr.eventually_lt_const (half_pos hε)]
      with n h hn i
    let t := (c n).symm (a n i)
    have hdrop := K11RankedJumps.aligned_drop_dist_le (hcad n) hcx (c n) (le_refl t)
      (fun v _ => h v)
    rw [show c n t = a n i from (c n).apply_symm_apply _] at hdrop
    have hpos : (0 : ℝ) < p n := by exact_mod_cast hp n
    have hlocal :
        |((w n i).2 : ℝ) / p n - max (drop (f n) (a n i)) 0| ≤ 2 / p n := by
      simp only [a, Nat.cast_add, Nat.cast_one, f]
      rw [floor_drop_at_index (twigRate_pos _), ← sub_div, show (0 : ℝ) = 0 / p n by simp,
        max_div_div_right hpos.le, ← sub_div, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (hlegal n i).abs_mark_sub_drop_le hpos.le
    have hmax := abs_max_sub_max_le_abs (drop (f n) (a n i)) (drop x t) 0
    change (2 : ℝ) / p n < ε / 2 at hn
    exact (abs_sub_le _ (max (drop (f n) (a n i)) 0) _).trans (by linarith)
  let S := {t : ℝ≥0 | t ≤ T ∧ d / 2 < drop x t ∧ t ≠ s}
  have hSf : S.Finite := by
    apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hcx (half_pos hs) T).subset
    intro t ht
    exact ⟨ht.1, by
      rw [BGW.Skorokhod.jumpSize, abs_sub_comm, ← drop]
      exact ht.2.1.trans_le (le_abs_self _)⟩
  have hS : d ∈ (drop x '' S)ᶜ := by
    rintro ⟨t, ⟨_, ht, hne⟩, he⟩
    exact hne (hinj ((half_pos hs).trans ht) hs he)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (hSf.image (drop x)).isClosed.isOpen_compl d hS
  let η := min (e / 4) (d / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [hmark η hη, Metric.tendsto_nhds.mp hm η hη] with n hn hk i hi
  have hclose (l : ℕ) (hl : (w n l).2 = (w n (k n)).2) :
      (c n).symm (a n l) = s := by
    let t := (c n).symm (a n l)
    have hdist : |max (drop x t) 0 - d| < 2 * η := by
      have he := hn l
      rw [hl, abs_sub_comm] at he
      rw [Real.dist_eq] at hk
      exact (abs_sub_le _ _ _).trans_lt (by linarith)
    have hηd := min_le_right (e / 4) (d / 8)
    have hηe := min_le_left (e / 4) (d / 8)
    have hbig : d / 2 < drop x t := by
      by_contra! h
      have hmax := max_le h (half_pos hs).le
      linarith [(abs_lt.mp hdist).1]
    have htT : t ≤ T := by
      by_contra! hh
      have hz : drop x t = 0 := by
        rw [drop, h0 _ hh.le, sub_zero]
        have hleft := hcx.tendsto_nhdsLT_leftLim t
        have hzero : x =ᶠ[𝓝[<] t] fun _ => 0 :=
          Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hh))
            (fun u hu => h0 u hu.le)
        let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, hh⟩
        exact tendsto_nhds_unique hleft (tendsto_const_nhds.congr' hzero.symm)
      rw [hz] at hbig
      exact (half_pos hs).not_gt hbig
    by_contra hne
    rw [max_eq_left ((half_pos hs).trans hbig).le] at hdist
    exact (hball (show drop x t ∈ Metric.ball d e by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith)) ⟨t, ⟨htT, hbig, hne⟩, rfl⟩
  have hei := hclose i hi
  have hek := hclose (k n) rfl
  have ha := (c n).symm.injective (hei.trans hek.symm)
  have he : (((i + 1 : ℕ) : ℝ≥0) / twigRate (p n)) =
      ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n) := ha
  rw [div_eq_div_iff (twigRate_pos (p n)).ne' (twigRate_pos (p n)).ne'] at he
  exact Nat.succ.inj (Nat.cast_injective (R := ℝ≥0)
    (mul_right_cancel₀ (twigRate_pos (p n)).ne' he))

/-- On deterministic peeling meshes, ranked discrete marks converge in size and
their post-split mesh times converge to the corresponding limiting split age. -/
theorem exists_ranked_split_of_mesh {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (htop : Tendsto p atTop atTop) {w : ℕ → ℕ → ℕ × ℕ}
    (hlegal : ∀ n k, LegalMark (w n k).1 (w n (k + 1)).1 (w n k).2)
    {x : ℝ≥0 → ℝ} (hx : LampertiPath.CellPathRegularity x)
    (hpath : J1Tendsto (fun n => meshPath (twigRate (p n))
      (fun k => ((w n k).1 : ℝ) / p n)) x)
    (htail : ∀ δ > (0 : ℝ), ∃ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ T,
      |meshPath (twigRate (p n)) (fun k => ((w n k).1 : ℝ) / p n) t| ≤ δ)
    {j : ℕ} {s : ℝ≥0} (hs : IsRankedJump x j s) :
    ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, IsRankedMark (w n) j (k n) ∧
      ∀ i, (w n i).2 = (w n (k n)).2 → i = k n) ∧
      Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 (drop x s)) ∧
      Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n)) atTop (𝓝 s) := by
  have hdiv : Tendsto (twigArrival (fun _ => 1)) atTop atTop := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).congr fun k => (arrival_unit k).symm
  have hcad n := isCadlag_poissonCareer_of_good (p := p n) (w n) (fun _ => zero_lt_one) hdiv
  obtain ⟨k, hk, hm, ht⟩ := ranked_birth_size_and_age_of_poissonCareer
    markedRankMatching hp htop hlegal (fun _ _ => zero_lt_one) (fun _ => hdiv)
    hx hcad (by simpa only [poissonCareer_unit] using hpath)
    (by simpa only [poissonCareer_unit] using htail) j
  obtain ⟨T, _, _, h0, _⟩ := hx.2.2.2.1
  have hc := hx.2.1
  rw [LampertiPath.jumpSize_of_isRankedJump hc h0 hs] at hm
  rw [LampertiPath.jumpTime_of_isRankedJump hc h0 hs, ENNReal.toNNReal_coe] at ht
  have ha (n : ℕ) : scaledArrival (fun _ => 1) (twigRate (p n)) (k n + 1) =
      ((k n + 1 : ℕ) : ℝ≥0) / twigRate (p n) := by
    apply NNReal.coe_injective
    simp only [scaledArrival, arrival_unit, NNReal.coe_div, NNReal.coe_natCast]
    exact Real.coe_toNNReal _ (by positivity)
  have hm' : Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 (drop x s)) := by
    apply hm.congr'
    filter_upwards [hk] with n hn
    rw [rankedDaughter_eq_of_isRankedMark hn]
  have hu := eventually_unique_mark_of_mesh hp htop hlegal hx hpath htail hs.1 hm'
  exact ⟨k, hk.and hu, hm', by simpa only [ha] using ht⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
