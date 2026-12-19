/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockFiniteJumps
public import PlanarMapsGrowthFragmentations.Paths.ClockReparamLocal
public import BGW.Skorokhod.CompleteMetricInterpolation

/-!
# Common clocks by matching finitely many large jumps

For a positive jump threshold on a finite type of real càdlàg paths, finite interpolation produces
one near-identity clock compatible with all coordinate clocks. Exact clock agreement at shared
nonzero jumps is the required consistency hypothesis. A restricted fixed-large-jump estimate then
controls the coordinatewise reparametrized limits.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal BigOperators

namespace PlanarMapsGrowthFragmentations.K4Clocks

private lemma value_leftLim_or_value_nn {Z : ℝ≥0 → ℝ} (hZ : IsCadlag Z)
    {u : ℕ → ℝ≥0} {s : ℝ≥0} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q)) :
    q = Function.leftLim Z s ∨ q = Z s := by
  by_cases hleft : ∃ᶠ n in atTop, u n < s
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hleft
    apply Or.inl
    apply tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    have ht : Tendsto (u ∘ φ) atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    simpa only [Function.comp_def] using hZ.tendsto_nhdsLT_leftLim s |>.comp ht
  by_cases hright : ∃ᶠ n in atTop, s < u n
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hright
    apply Or.inr
    apply tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    have ht : Tendsto (u ∘ φ) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    simpa only [Function.comp_def] using hZ.isRightContinuous s |>.tendsto.comp ht
  apply Or.inr
  have hge : ∀ᶠ n in atTop, s ≤ u n := by simpa only [not_frequently, not_lt] using hleft
  have hle : ∀ᶠ n in atTop, u n ≤ s := by simpa only [not_frequently, not_lt] using hright
  have heq : ∀ᶠ n in atTop, u n = s := hge.and hle |>.mono fun n hn => le_antisymm hn.2 hn.1
  have hlim : Tendsto (fun n => Z (u n)) atTop (𝓝 (Z s)) :=
    tendsto_const_nhds.congr' (heq.mono fun n hn => by
      change Z s = Z (u n)
      rw [hn])
  exact tendsto_nhds_unique hq hlim

private lemma eventually_lt_of_ne_value_nn {Z : ℝ≥0 → ℝ} (hZ : IsCadlag Z)
    {u : ℕ → ℝ≥0} {s : ℝ≥0} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q)) (hne : q ≠ Z s) :
    ∀ᶠ n in atTop, u n < s := by
  by_contra! hf
  by_cases hright : ∃ᶠ n in atTop, s < u n
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hright
    have ht : Tendsto (u ∘ φ) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
      (by simpa only [Function.comp_def] using hZ.isRightContinuous s |>.tendsto.comp ht))
  have hle : ∀ᶠ n in atTop, u n ≤ s := by simpa only [not_frequently, not_lt] using hright
  have heq : ∃ᶠ n in atTop, u n = s := (hf.and_eventually hle).mono fun n hn =>
    le_antisymm hn.2 hn.1
  obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop heq
  have hlim : Tendsto (fun n => Z (u (φ n))) atTop (𝓝 (Z s)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      change Z s = Z (u (φ n))
      rw [hside n])
  exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop) hlim)

private lemma not_frequently_lt_of_ne_leftLim_nn {Z : ℝ≥0 → ℝ} (hZ : IsCadlag Z)
    {u : ℕ → ℝ≥0} {s : ℝ≥0} (hu : Tendsto u atTop (𝓝 s))
    {q : ℝ} (hq : Tendsto (fun n => Z (u n)) atTop (𝓝 q))
    (hne : q ≠ Function.leftLim Z s) : ¬ ∃ᶠ n in atTop, u n < s := by
  intro hleft
  obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hleft
  have ht : Tendsto (u ∘ φ) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
  exact hne (tendsto_nhds_unique (hq.comp hφ.tendsto_atTop)
    (by simpa only [Function.comp_def] using hZ.tendsto_nhdsLT_leftLim s |>.comp ht))

private lemma tendsto_of_uniformOn_clock {R : ℝ≥0} {σ : ℕ → ℝ≥0 → ℝ≥0}
    (hσ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Iic R, dist (σ n t) t < ε)
    {u : ℕ → ℝ≥0} {s : ℝ≥0} (hu : Tendsto u atTop (𝓝 s))
    (huR : ∀ᶠ n in atTop, u n ∈ Iic R) :
    Tendsto (fun n => σ n (u n)) atTop (𝓝 s) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  filter_upwards [hσ (ε / 2) (half_pos hε), hu (ε / 2) (half_pos hε), huR] with n hn hnu huR'
  calc
    dist (σ n (u n)) s ≤ dist (σ n (u n)) (u n) + dist (u n) s := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn (u n) huR') hnu
    _ = ε := add_halves ε

/-- The fixed-large-jump estimate on `Iic R`, with all moved times bounded by `H`. -/
theorem eventually_dist_comp_lt_of_fixed_large_jumps_on {R H : ℝ≥0}
    (hRH : R ≤ H) {Z : ℝ≥0 → ℝ} (hZ : IsCadlag Z) {ε : ℝ} (hε : 0 < ε)
    {σ : ℕ → ℝ≥0 → ℝ≥0}
    (hσ : ∀ ε' > 0, ∀ᶠ n in atTop, ∀ t ∈ Iic R, dist (σ n t) t < ε')
    (hstrict : ∀ n, StrictMonoOn (σ n) (Iic R))
    (hbound : ∀ᶠ n in atTop, ∀ t ∈ Iic R, σ n t ∈ Iic H)
    (hfix : ∀ t, t ∈ Iic R → ε < |Z t - Function.leftLim Z t| →
      ∀ᶠ n in atTop, σ n t = t)
    {δ : ℝ} (hδ : ε < δ) : ∀ᶠ n in atTop, ∀ t ∈ Iic R, |Z (σ n t) - Z t| < δ := by
  by_contra! hbad
  obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop (hbound.and_frequently hbad)
  choose a haR hbadEval using fun n => (hbadφ n).2
  have hboundφ (n : ℕ) := (hbadφ n).1
  have hcompact : IsCompact (Iic R) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  obtain ⟨s, hsR, ψ, hψ, ha⟩ := hcompact.tendsto_subseq (fun n => haR n)
  let b : ℕ → ℝ≥0 := fun n => σ (φ (ψ n)) (a (ψ n))
  have haNN : Tendsto (fun n => a (ψ n)) atTop (𝓝 s) := by
    simpa only [Function.comp_def] using ha
  have hb : Tendsto b atTop (𝓝 (s : ℝ≥0)) := tendsto_of_uniformOn_clock
    (fun ε' hε' => (hφ.comp hψ).tendsto_atTop.eventually (hσ ε' hε')) haNN
    (Eventually.of_forall fun n => haR (ψ n))
  have hK := isCompact_closure_image_Iic hZ H
  obtain ⟨q₁, -, χ, hχ, hq₁⟩ := hK.isSeqCompact
    (fun n => subset_closure ⟨a (ψ n), Set.mem_Iic.mpr ((Set.mem_Iic.mp (haR (ψ n))).trans hRH), rfl⟩)
  obtain ⟨q₂, -, ξ, hξ, hq₂⟩ := hK.isSeqCompact
    (fun n => subset_closure ⟨b (χ n), hboundφ (ψ (χ n)) (a (ψ (χ n))) (haR (ψ (χ n))), rfl⟩)
  let A : ℕ → ℝ≥0 := fun n => a (ψ (χ (ξ n)))
  let B : ℕ → ℝ≥0 := fun n => b (χ (ξ n))
  have hA : Tendsto A atTop (𝓝 (s : ℝ≥0)) := haNN.comp (hχ.comp hξ).tendsto_atTop
  have hB : Tendsto B atTop (𝓝 (s : ℝ≥0)) := hb.comp (hχ.comp hξ).tendsto_atTop
  have hQA : Tendsto (fun n => Z (A n)) atTop (𝓝 q₁) := hq₁.comp hξ.tendsto_atTop
  have hQB : Tendsto (fun n => Z (B n)) atTop (𝓝 q₂) := hq₂
  have hq₁' := value_leftLim_or_value_nn hZ hA hQA
  have hq₂' := value_leftLim_or_value_nn hZ hB hQB
  have hbad' (n : ℕ) : δ ≤ |Z (B n) - Z (A n)| := hbadEval (ψ (χ (ξ n)))
  have hdiff : Tendsto (fun n => |Z (B n) - Z (A n)|) atTop (𝓝 |q₂ - q₁|) :=
    (hQB.sub hQA).abs
  have hboundlim : δ ≤ |q₂ - q₁| := ge_of_tendsto hdiff (Eventually.of_forall hbad')
  by_cases hne : q₁ = q₂
  · rw [← hne] at hboundlim
    simp only [sub_self, abs_zero] at hboundlim
    linarith
  rcases hq₁' with hq1 | hq1 <;> rcases hq₂' with hq2 | hq2
  · exact hne (hq1.trans hq2.symm)
  · have hq1v : q₁ ≠ Z s := fun hv => hne (hv.trans hq2.symm)
    have hq2l : q₂ ≠ Function.leftLim Z s := fun hl => hne (hq1.trans hl.symm)
    have hjump : ε < |(Z s - Function.leftLim Z s)| := by
      rw [hq1, hq2] at hboundlim
      exact hδ.trans_le hboundlim
    have hfix_event := ((hφ.comp hψ).comp hχ |>.comp hξ).tendsto_atTop.eventually
      (hfix s hsR hjump)
    have hleftA := eventually_lt_of_ne_value_nn hZ hA hQA hq1v
    have hnotleftB := not_frequently_lt_of_ne_leftLim_nn hZ hB hQB hq2l
    refine hnotleftB (Eventually.frequently ?_)
    filter_upwards [hfix_event, hleftA] with n hfixn hn
    change σ (φ (ψ (χ (ξ n)))) (A n) < s
    calc
      _ < σ (φ (ψ (χ (ξ n)))) s := hstrict _ (haR _) hsR hn
      _ = s := hfixn
  · have hq2v : q₂ ≠ Z s := fun hv => hne (hq1.trans hv.symm)
    have hq1l : q₁ ≠ Function.leftLim Z s := fun hl => hne (hl.trans hq2.symm)
    have hjump : ε < |(Z s - Function.leftLim Z s)| := by
      rw [hq1, hq2, abs_sub_comm] at hboundlim
      exact hδ.trans_le hboundlim
    have hfix_event := ((hφ.comp hψ).comp hχ |>.comp hξ).tendsto_atTop.eventually
      (hfix s hsR hjump)
    have hleftB := eventually_lt_of_ne_value_nn hZ hB hQB hq2v
    have hnotleftA := not_frequently_lt_of_ne_leftLim_nn hZ hA hQA hq1l
    refine hnotleftA (Eventually.frequently ?_)
    filter_upwards [hfix_event, hleftB] with n hfixn hn
    by_contra! hnot
    have hnle : s ≤ B n := by
      change s ≤ σ (φ (ψ (χ (ξ n)))) (A n)
      calc
        s = σ (φ (ψ (χ (ξ n)))) s := (hfixn).symm
        _ ≤ σ (φ (ψ (χ (ξ n)))) (A n) := (hstrict _).monotoneOn hsR (haR _) hnot
    exact (not_le_of_gt hn) hnle
  · exact hne (hq1.trans hq2.symm)




/-- Evaluation of a time change in its nonnegative-time coercion. -/
noncomputable def commonEval {H : ℝ≥0} (σ : BGW.Skorokhod.TimeChange (H : ℝ))
    (t : ℝ≥0) (ht : t ≤ H) : ℝ≥0 :=
  ⟨(σ ⟨t, t.2, ht⟩ : ℝ), (σ ⟨t, t.2, ht⟩).2.1⟩

/-- Finite interpolation gives a common clock matching every large jump on `Iic R`. -/
theorem eventually_exists_common_clock_matching
    {ι : Type*} [Fintype ι] [Nonempty ι] {G : ι → ℝ≥0 → ℝ}
    (hG : ∀ i, IsCadlag (G i)) {C : ι → ℕ → ℝ≥0 ≃o ℝ≥0}
    (hC : ∀ i, TendstoUniformly (fun n t => C i n t) id atTop)
    (hmatch : ∀ (i j : ι) (t : ℝ≥0), G i t - Function.leftLim (G i) t ≠ 0 →
      G j t - Function.leftLim (G j) t ≠ 0 → ∀ᶠ n in atTop, C i n t = C j n t)
    {R : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ σ : BGW.Skorokhod.TimeChange ((R + 2 : ℝ≥0) : ℝ),
      (∀ (t : ℝ≥0) (ht : t ∈ Iic R),
        dist (commonEval σ t ((Set.mem_Iic.mp ht).trans
          (le_add_of_nonneg_right zero_le_two))) t < ε) ∧
      ∀ i, ∀ (t : ℝ≥0) (ht : t ∈ Iic R), ε < |G i t - Function.leftLim (G i) t| →
        (C i n).symm (commonEval σ t ((Set.mem_Iic.mp ht).trans
          (le_add_of_nonneg_right zero_le_two))) = t := by
  classical
  let H : ℝ≥0 := R + 2
  have hRH : R ≤ H := by dsimp [H]; exact le_add_of_nonneg_right zero_le_two
  have hH : 0 < H := by dsimp [H]; positivity
  let q : ℝ := min (ε / (2 * ((R : ℝ) + 1))) (1 / 4)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hRpos : (0 : ℝ) ≤ (R : ℝ) := R.2
  have hqR : q * (R : ℝ) < ε := by
    have hle : q * (R : ℝ) ≤ (ε / (2 * ((R : ℝ) + 1))) * (R : ℝ) := by
      apply mul_le_mul_of_nonneg_right (min_le_left _ _) hRpos
    have hcalc : (ε / (2 * ((R : ℝ) + 1))) * (R : ℝ) ≤ ε / 2 := by
      field_simp
      nlinarith
    exact hle.trans_lt (hcalc.trans_lt (half_lt_self hε))
  let jumps : ι → Finset ℝ≥0 := fun i =>
    (finite_largeJumps (hG i) (R := R) hε).toFinset.image (fun t : Iic R => t.1)
  let nodes : Finset ℝ≥0 := insert 0 (insert H (Finset.univ.biUnion jumps))
  have hnodes_le : ∀ r ∈ nodes, r ≤ H := by
    intro r hr
    simp only [nodes, Finset.mem_insert, Finset.mem_biUnion] at hr
    rcases hr with rfl | rfl | hr
    · exact bot_le
    · exact le_rfl
    · obtain ⟨i, hi, hr⟩ := hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      exact (Set.mem_Iic.mp u.2).trans hRH
  let rep : nodes → ι := fun r =>
    if hr : ∃ i, r.1 ∈ jumps i then Classical.choose hr else Classical.arbitrary ι
  have rep_mem {r : nodes} (hr : ∃ i, r.1 ∈ jumps i) : r.1 ∈ jumps (rep r) := by
    dsimp [rep]
    rw [dite_eq_left hr]
    exact Classical.choose_spec hr
  have large_of_mem {i : ι} {r : ℝ≥0} (hr : r ∈ jumps i) :
      ε < |G i r - Function.leftLim (G i) r| := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact (finite_largeJumps (hG i) (R := R) hε).mem_toFinset.mp hu
  let x : nodes → Set.Icc (0 : ℝ) (H : ℝ) := fun r => ⟨r.1, r.1.2, hnodes_le r.1 r.2⟩
  let yn : ℕ → nodes → Set.Icc (0 : ℝ) (H : ℝ) := fun n r =>
    if r.1 = 0 then ⟨0, le_rfl, hH.le⟩ else
      if r.1 = H then ⟨H, hH.le, le_rfl⟩ else
        ⟨min (C (rep r) n r) H, (min (C (rep r) n r) H).2, min_le_right _ _⟩
  have hclose (r : nodes) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop,
      ((r.1 ≠ 0 ∧ r.1 ≠ H) → C (rep r) n r ≤ H) ∧ |(yn n r : ℝ) - (x r : ℝ)| < δ := by
    by_cases hr0 : r.1 = 0
    · refine Eventually.of_forall fun n => ⟨?_, ?_⟩
      · intro h
        exact (h.1 hr0).elim
      · have heq : yn n r = x r := by
          apply Subtype.ext
          simp [yn, x, hr0]
        rw [heq]
        simpa using hδ
    by_cases hrH : r.1 = H
    · refine Eventually.of_forall fun n => ⟨?_, ?_⟩
      · intro h
        exact (h.2 hrH).elim
      · have heq : yn n r = x r := by
          apply Subtype.ext
          simp [yn, x, hrH, hH.ne']
        rw [heq]
        simpa using hδ
    have hrHlt : r.1 < H := lt_of_le_of_ne (hnodes_le r.1 r.2) hrH
    let δ' := min δ ((H : ℝ) - (r.1 : ℝ))
    have hδ' : 0 < δ' := by
      apply lt_min hδ
      exact sub_pos.mpr hrHlt
    have hc := hC (rep r)
    rw [Metric.tendstoUniformly_iff] at hc
    filter_upwards [hc δ' hδ'] with n hn
    have hdist : dist r.1 (C (rep r) n r.1) < δ' := by simpa only [id_eq] using hn r.1
    have hbound : C (rep r) n r.1 ≤ H := by
      rw [NNReal.dist_eq, abs_lt] at hdist
      have hupper := hdist.2
      have hle : δ' ≤ (H : ℝ) - (r.1 : ℝ) := min_le_right _ _
      rw [← NNReal.coe_le_coe]
      dsimp only [δ'] at hle
      linarith
    refine ⟨fun _ => hbound, ?_⟩
    have hboundR : (C (rep r) n r.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbound
    simp only [yn, x, hr0, hrH, ↓reduceIte, Subtype.coe_mk, min_eq_left hboundR]
    rw [← NNReal.dist_eq, dist_comm]
    exact hdist.trans_le (min_le_left _ _)
  have hSec : ∀ᶠ n in atTop, ∀ r s : nodes, x r ≤ x s →
      (1 - q) * ((x s : ℝ) - (x r : ℝ)) ≤ (yn n s : ℝ) - (yn n r : ℝ) ∧
        (yn n s : ℝ) - (yn n r : ℝ) ≤ (1 + q) * ((x s : ℝ) - (x r : ℝ)) := by
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    intro s
    by_cases hrs : x r = x s
    · have hv : (r.1 : ℝ) = (s.1 : ℝ) :=
        congrArg (fun z : Set.Icc (0 : ℝ) (H : ℝ) => (z : ℝ)) hrs
      have hrs' : r = s := Subtype.ext (NNReal.eq hv)
      subst s
      exact Eventually.of_forall fun n _ => by simp
    by_cases hle : x r ≤ x s
    · have hd : 0 < (x s : ℝ) - (x r : ℝ) := by
        apply sub_pos.mpr
        exact_mod_cast (lt_of_le_of_ne hle hrs)
      let d := q * ((x s : ℝ) - (x r : ℝ)) / 4
      have hdpos : 0 < d := by dsimp [d]; positivity
      filter_upwards [hclose r hdpos, hclose s hdpos] with n hr hs _
      have h1 := abs_lt.mp hr.2
      have h2 := abs_lt.mp hs.2
      dsimp only [d] at h1 h2
      constructor <;> nlinarith
    · exact Eventually.of_forall fun n hn => (hle hn).elim
  have hMatch : ∀ᶠ n in atTop, ∀ i, ∀ r : nodes, r.1 ∈ jumps i →
      C i n r.1 = C (rep r) n r.1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro r
    by_cases hr : r.1 ∈ jumps i
    · have hre : ∃ j, r.1 ∈ jumps j := ⟨i, hr⟩
      have hrm := rep_mem hre
      have hnei : G i r.1 - Function.leftLim (G i) r.1 ≠ 0 :=
        abs_pos.mp (hε.trans (large_of_mem hr))
      have hnep : G (rep r) r.1 - Function.leftLim (G (rep r)) r.1 ≠ 0 :=
        abs_pos.mp (hε.trans (large_of_mem hrm))
      exact (hmatch i (rep r) r.1 hnei hnep).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n hn => (hr hn).elim
  have hValues : ∀ᶠ n in atTop, ∀ r : nodes, r.1 ≠ 0 → r.1 ≠ H → C (rep r) n r.1 ≤ H := by
    rw [Filter.eventually_all]
    intro r
    exact (hclose r zero_lt_one).mono fun n hn hr0 hrH => hn.1 ⟨hr0, hrH⟩
  filter_upwards [hSec, hMatch, hValues] with n hsec hmn hvn
  let n0 : nodes := ⟨0, by simp [nodes]⟩
  let nH : nodes := ⟨H, by simp [nodes]⟩
  let _ : Nonempty nodes := ⟨n0⟩
  obtain ⟨σ, hnode, hb⟩ := BGW.Skorokhod.exists_timeChange_of_finite_secant_bounds
    x (yn n) n0 nH (by simp [x, n0]) (by simp [x, nH]) (by simp [yn, n0])
    (by simp [yn, nH, hH.ne']) (by linarith) (by linarith) hsec
  refine ⟨σ, ?_, ?_⟩
  · intro t ht
    let tr : Set.Icc (0 : ℝ) (H : ℝ) := ⟨t, t.2, (Set.mem_Iic.mp ht).trans hRH⟩
    have htr0 : (0 : ℝ) ≤ (tr : ℝ) := tr.2.1
    have htrR : (tr : ℝ) ≤ (R : ℝ) := by exact_mod_cast Set.mem_Iic.mp ht
    have hlo := (hb (x n0) tr (by
      change (x n0 : ℝ) ≤ (tr : ℝ)
      simp [x, n0, tr])).1
    have hhi := (hb (x n0) tr (by
      change (x n0 : ℝ) ≤ (tr : ℝ)
      simp [x, n0, tr])).2
    have hzero : (σ (x n0) : ℝ) = 0 := by
      have hh := hnode n0
      rw [hh]
      simp [yn, n0]
    rw [hzero] at hlo hhi
    have hx0 : (x n0 : ℝ) = 0 := by simp [x, n0]
    rw [hx0] at hlo hhi
    have hqt : q * (tr : ℝ) ≤ q * (R : ℝ) :=
      mul_le_mul_of_nonneg_left htrR hq.le
    rw [NNReal.dist_eq]
    change |(σ tr : ℝ) - (t : ℝ)| < ε
    rw [abs_lt]
    constructor <;> nlinarith
  · intro i t ht hjt
    let r : nodes := ⟨t, by
      simp only [nodes, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨i, Finset.mem_univ _, by
        apply Finset.mem_image.mpr
        exact ⟨⟨t, ht⟩, (finite_largeJumps (hG i) (R := R) hε).mem_toFinset.mpr hjt, rfl⟩⟩)⟩
    have hr0 : r.1 ≠ 0 := by
      intro hzero
      have ht0 : t = 0 := hzero
      subst t
      rw [leftLim_eq_of_isBot (f := G i) (a := (0 : ℝ≥0)) (by intro b; exact b.2)] at hjt
      simp only [sub_self, abs_zero] at hjt
      exact (not_le_of_gt hε) hjt.le
    have hrH : r.1 ≠ H := by
      exact ne_of_lt ((Set.mem_Iic.mp ht).trans_lt (lt_add_of_pos_right _ (by norm_num)))
    have hri : r.1 ∈ jumps i := by
      apply Finset.mem_image.mpr
      exact ⟨⟨t, ht⟩, (finite_largeJumps (hG i) (R := R) hε).mem_toFinset.mpr hjt, rfl⟩
    have hnodeR : commonEval σ t ((Set.mem_Iic.mp ht).trans hRH) = C (rep r) n t := by
      change (⟨(σ ⟨t, t.2, (Set.mem_Iic.mp ht).trans hRH⟩ : ℝ), _⟩ : ℝ≥0) = _
      apply NNReal.eq
      have hh := hnode r
      change (σ (x r) : ℝ) = (C (rep r) n r.1 : ℝ)
      rw [hh]
      have hboundR : (C (rep r) n r.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hvn r hr0 hrH
      simp only [yn, hr0, hrH, ↓reduceIte, min_eq_left hboundR, Subtype.coe_mk]
    change (C i n).symm (commonEval σ t ((Set.mem_Iic.mp ht).trans hRH)) = t
    have heq : C i n t = C (rep r) n t := by simpa only [] using hmn i r hri
    rw [hnodeR, ← heq]
    exact (C i n).symm_apply_apply t

end PlanarMapsGrowthFragmentations.K4Clocks
