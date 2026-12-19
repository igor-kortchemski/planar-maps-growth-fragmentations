/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Probability laws on countable inverse sequences

The trajectory construction is adapted from the pinned
`PercolationLooptrees.Proofs.Shared.LocalSpaceExtension` module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Preorder
open scoped ENNReal Topology ProbabilityTheory Classical

namespace PlanarMapsGrowthFragmentations.UIPT

universe u

variable {X : ℕ → Type u} [∀ r, Countable (X r)] [∀ r, MeasurableSpace (X r)]
  [∀ r, DiscreteMeasurableSpace (X r)] [∀ r, Nonempty (X r)]
  (parent : ∀ r, X (r + 1) → X r)

omit [∀ r, MeasurableSpace (X r)] [∀ r, Countable (X r)]
  [∀ r, DiscreteMeasurableSpace (X r)] [∀ r, Nonempty (X r)] in
private theorem mass_ne_top {p : ∀ n, X n → ℝ≥0∞}
    (hmass : ∀ r, ∑' b, p r b = 1) (r : ℕ) (b : X r) : p r b ≠ ∞ := by
  apply ENNReal.ne_top_of_tsum_ne_top _ b
  rw [hmass r]
  exact ENNReal.one_ne_top

private def law (p : ∀ n, X n → ℝ≥0∞) (r : ℕ) : Measure (X r) :=
  Measure.sum fun b => p r b • Measure.dirac b

omit [∀ r, Nonempty (X r)] in
private lemma law_apply (p : ∀ n, X n → ℝ≥0∞) (r : ℕ) (S : Set (X r)) :
    law p r S = ∑' b, S.indicator (p r) b := by
  simp only [law, Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro b
  by_cases hb : b ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb]

omit [∀ r, Nonempty (X r)] in
private lemma law_singleton (p : ∀ n, X n → ℝ≥0∞) (r : ℕ) (b : X r) :
    law p r {b} = p r b := by
  rw [law_apply]
  simp only [Set.indicator]
  refine (tsum_eq_single b ?_).trans (by simp)
  intro b' hb'
  exact ite_eq_right hb'

omit [∀ r, Nonempty (X r)] in
private lemma lintegral_law (p : ∀ n, X n → ℝ≥0∞) (r : ℕ)
    (f : X r → ℝ≥0∞) : ∫⁻ b, f b ∂law p r = ∑' b, p r b * f b := by
  rw [law, lintegral_sum_measure]
  apply tsum_congr
  intro b
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [∀ r, MeasurableSpace (X r)] [∀ r, Countable (X r)]
  [∀ r, DiscreteMeasurableSpace (X r)] [∀ r, Nonempty (X r)] in
private lemma tsum_truncate_indicator (p : ∀ n, X n → ℝ≥0∞) (r : ℕ)
    (b' : X (r + 1)) :
    (∑' b, {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') =
      p (r + 1) b' := by
  refine (tsum_eq_single (parent r b') ?_).trans ?_
  · intro b hb
    simp only [Set.indicator]
    exact ite_eq_right (Ne.symm hb)
  · simp [Set.indicator]

omit [∀ r, Nonempty (X r)] in
private theorem law_isProbability {p : ∀ n, X n → ℝ≥0∞}
    (hmass : ∀ r, ∑' b, p r b = 1) (r : ℕ) : IsProbabilityMeasure (law p r) := by
  refine ⟨?_⟩
  rw [law_apply]
  simpa only [Set.indicator_univ] using hmass r

/-- The one-step law extending a given ball of radius `r`. -/
private def stepLaw (p : ∀ n, X n → ℝ≥0∞) (r : ℕ) (b : X r) :
    Measure (X (r + 1)) :=
  if p r b = 0 then Measure.dirac (Classical.arbitrary (X (r + 1))) else
    Measure.sum fun b' =>
      ({b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b' / p r b) •
        Measure.dirac b'

private lemma stepLaw_apply {p : ∀ n, X n → ℝ≥0∞} (r : ℕ) (b : X r)
    (hb : p r b ≠ 0) (S : Set (X (r + 1))) :
    stepLaw parent p r b S = ∑' b', S.indicator (fun b' =>
      {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b' / p r b) b' := by
  rw [stepLaw, ite_eq_right hb]
  simp only [Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro b'
  by_cases hb' : b' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb']

private theorem stepLaw_isProbability {p : ∀ n, X n → ℝ≥0∞} (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b')
    (r : ℕ) (b : X r) : IsProbabilityMeasure (stepLaw parent p r b) := by
  by_cases hb : p r b = 0
  · rw [stepLaw, ite_eq_left hb]
    infer_instance
  · refine ⟨?_⟩
    rw [stepLaw_apply parent r b hb]
    simp only [Set.indicator_univ]
    rw [show (∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b' / p r b) =
        (∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') / p r b by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]]
    rw [← hc r b, ENNReal.div_self hb (mass_ne_top hmass r b)]

private def stepKernel (p : ∀ n, X n → ℝ≥0∞) (r : ℕ) :
    ProbabilityTheory.Kernel (Π j : Finset.Iic r, X j) (X (r + 1)) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x =>
    stepLaw parent p r (x ⟨r, Finset.mem_Iic.mpr le_rfl⟩)

private theorem stepKernel_isMarkov {p : ∀ n, X n → ℝ≥0∞} (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b')
    (r : ℕ) : ProbabilityTheory.IsMarkovKernel (stepKernel parent p r) :=
  ⟨fun x => stepLaw_isProbability parent hmass hc r (x ⟨r, Finset.mem_Iic.mpr le_rfl⟩)⟩

private def pathLaw {p : ∀ n, X n → ℝ≥0∞} (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') :
    Measure (∀ n, X n) := by
  let _ := fun r => stepKernel_isMarkov parent hmass hc r
  let _ := law_isProbability hmass 0
  exact ProbabilityTheory.Kernel.trajMeasure (law p 0) (stepKernel parent p)

private lemma pathLaw_isProbability {p : ∀ n, X n → ℝ≥0∞} (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') :
    IsProbabilityMeasure (pathLaw parent hmass hc) := by
  let _ := fun r => stepKernel_isMarkov parent hmass hc r
  let _ := law_isProbability hmass 0
  unfold pathLaw
  infer_instance

private lemma stepLaw_singleton {p : ∀ n, X n → ℝ≥0∞} (r : ℕ) (b : X r) (b' : X (r + 1))
    (hb : p r b ≠ 0) : stepLaw parent p r b {b'} =
      {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b' / p r b := by
  rw [stepLaw_apply parent r b hb]
  simp only [Set.indicator]
  refine (tsum_eq_single b' ?_).trans (by simp)
  intro c hc
  exact ite_eq_right hc

private lemma map_eval_pathLaw {p : ∀ n, X n → ℝ≥0∞} (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') :
    ∀ r, (pathLaw parent hmass hc).map (fun x => x r) = law p r := by
  let _ := fun r => stepKernel_isMarkov parent hmass hc r
  let _ := law_isProbability hmass 0
  let P := pathLaw parent hmass hc
  have hpre : P.map (frestrictLe 0) =
      (law p 0).map (MeasurableEquiv.piUnique _).symm := by
    change (ProbabilityTheory.Kernel.trajMeasure (X := X)
      (law p 0) (stepKernel parent p)).map
      (frestrictLe 0) = _
    rw [ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe _),
      ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_self]
    simp
  intro r
  induction r with
  | zero =>
      let e := MeasurableEquiv.piUnique (fun j : Finset.Iic (0 : ℕ) => X j)
      calc
        P.map (fun x => x 0) = (P.map (frestrictLe 0)).map e := by
          rw [Measure.map_map e.measurable (measurable_frestrictLe _)]
          rfl
        _ = ((law p 0).map e.symm).map e := by rw [hpre]
        _ = law p 0 := e.map_map_symm
  | succ r ihr =>
      let i : Finset.Iic r := ⟨r, Finset.mem_Iic.mpr le_rfl⟩
      have hrec (b' : X (r + 1)) : P.map (fun x => x (r + 1)) {b'} = p (r + 1) b' := by
        have hP := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := X) (μ₀ := law p 0) (κ := stepKernel parent p) (a := r)
        change (P.map (frestrictLe r)) ⊗ₘ stepKernel parent p r =
          P.map (fun x => (frestrictLe r x, x (r + 1))) at hP
        have hright : P.map (fun x => (frestrictLe r x, x (r + 1)))
            (Set.univ ×ˢ {b'}) = P.map (fun x => x (r + 1)) {b'} := by
          calc
            _ = P ((fun x => (frestrictLe r x, x (r + 1))) ⁻¹'
                (Set.univ ×ˢ {b'})) := Measure.map_apply
                  ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
                  (MeasurableSet.univ.prod (measurableSet_singleton b'))
            _ = P ((fun x => x (r + 1)) ⁻¹' {b'}) := by
              congr 1
              ext x
              simp
            _ = _ := (Measure.map_apply (measurable_pi_apply (r + 1))
              (measurableSet_singleton b')).symm
        rw [← hright, ← hP, Measure.compProd_apply_prod (s := Set.univ) (t := {b'})
          MeasurableSet.univ (measurableSet_singleton b'),
          Measure.restrict_univ]
        have hfun : (fun x : Π j : Finset.Iic r, X j => stepKernel parent p r x {b'}) =
            (fun x => stepLaw parent p r (x i) {b'}) := rfl
        have hpreEval : (P.map (frestrictLe r)).map (fun x => x i) = law p r := by
          calc
            _ = P.map ((fun x : Π j : Finset.Iic r, X j => x i) ∘ frestrictLe r) :=
              Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe r)
            _ = P.map (fun x => x r) := by rfl
            _ = law p r := ihr
        rw [hfun, ← lintegral_map
          (f := fun b : X r => stepLaw parent p r b {b'})
          (g := fun x : Π j : Finset.Iic r, X j => x i)
          (measurable_of_countable _) (measurable_pi_apply i), hpreEval, lintegral_law]
        calc
          ∑' b, p r b * stepLaw parent p r b {b'} =
              ∑' b, {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b' := by
            apply tsum_congr
            intro b
            by_cases hb : p r b = 0
            · have hz := hc r b
              rw [hb] at hz
              have hi := ENNReal.tsum_eq_zero.mp hz.symm b'
              simpa [hb] using hi.symm
            · rw [stepLaw_singleton parent r b b' hb]
              by_cases hbb : parent r b' = b
              · simp only [Set.indicator, Set.mem_ofPred_eq, hbb, ite_true]
                exact ENNReal.mul_div_cancel hb (mass_ne_top hmass r b)
              · simp [Set.indicator, hbb]
          _ = p (r + 1) b' := tsum_truncate_indicator parent p r b'
      apply Measure.ext_of_singleton
      intro b
      rw [hrec, law_singleton]

private lemma pathLaw_null_incoherent {p : ∀ n, X n → ℝ≥0∞}
    (hmass : ∀ r, ∑' b, p r b = 1) (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b')
    (r : ℕ) : pathLaw parent hmass hc {x | x r ≠ parent r (x (r + 1))} = 0 := by
  let _ := fun r => stepKernel_isMarkov parent hmass hc r
  let _ := law_isProbability hmass 0
  let P := pathLaw parent hmass hc
  let i : Finset.Iic r := ⟨r, Finset.mem_Iic.mpr le_rfl⟩
  let F : (∀ n, X n) → (Π j : Finset.Iic r, X j) × X (r + 1) :=
    fun x => (frestrictLe r x, x (r + 1))
  let E : Set ((Π j : Finset.Iic r, X j) × X (r + 1)) :=
    {z | z.1 i ≠ parent r z.2}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_of_countable (parent r)).comp measurable_snd)).compl
  have hpair : P.map F E = P {x | x r ≠ parent r (x (r + 1))} := by
    rw [Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _)) hE]
    rfl
  have hP := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := X) (μ₀ := law p 0) (κ := stepKernel parent p) (a := r)
  change (P.map (frestrictLe r)) ⊗ₘ stepKernel parent p r = P.map F at hP
  have hpreEval : (P.map (frestrictLe r)).map (fun x => x i) = law p r := by
    calc
      _ = P.map ((fun x : Π j : Finset.Iic r, X j => x i) ∘ frestrictLe r) :=
        Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe r)
      _ = P.map (fun x => x r) := by rfl
      _ = law p r := map_eval_pathLaw parent hmass hc r
  rw [← hpair, ← hP, Measure.compProd_apply hE]
  have hfun : (fun x : Π j : Finset.Iic r, X j =>
      stepKernel parent p r x (Prod.mk x ⁻¹' E)) =
      (fun x => stepLaw parent p r (x i) {b' | x i ≠ parent r b'}) := rfl
  rw [hfun, ← lintegral_map
    (f := fun b : X r => stepLaw parent p r b {b' | b ≠ parent r b'})
    (g := fun x : Π j : Finset.Iic r, X j => x i)
    (measurable_of_countable _) (measurable_pi_apply i), hpreEval, lintegral_law]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  by_cases hb : p r b = 0
  · simp [hb]
  · suffices stepLaw parent p r b {b' | b ≠ parent r b'} = 0 by simp [this]
    rw [stepLaw_apply parent r b hb]
    apply ENNReal.tsum_eq_zero.mpr
    intro b'
    by_cases hbb : parent r b' = b <;> simp [Set.indicator, hbb]

private lemma ae_coherent_pathLaw {p : ∀ n, X n → ℝ≥0∞}
    (hmass : ∀ r, ∑' b, p r b = 1) (hc : ∀ r b, p r b =
      ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') :
    ∀ᵐ x ∂pathLaw parent hmass hc, ∀ r, x r = parent r (x (r + 1)) := by
  rw [ae_all_iff]
  intro r
  exact ae_iff.mpr (pathLaw_null_incoherent parent hmass hc r)


/-- Compatible probability masses on countable levels extend to a law on coherent paths. -/
theorem exists_measure_of_consistent (p : ∀ r, X r → ℝ≥0∞)
    (hmass : ∀ r, ∑' b, p r b = 1)
    (hc : ∀ r b, p r b = ∑' b', {b' : X (r + 1) | parent r b' = b}.indicator (p (r + 1)) b') :
    ∃ ν : Measure {x : ∀ r, X r // ∀ r, parent r (x (r + 1)) = x r},
      IsProbabilityMeasure ν ∧ ∀ r b, ν {x | x.val r = b} = p r b := by
  let P := pathLaw parent hmass hc
  have := pathLaw_isProbability parent hmass hc
  let S : Set (∀ r, X r) := {x | ∀ r, parent r (x (r + 1)) = x r}
  have hS : MeasurableSet S := by
    have he : S = ⋂ r, {x : ∀ r, X r | parent r (x (r + 1)) = x r} := by
      ext x
      simp [S]
    rw [he]
    exact MeasurableSet.iInter fun r => measurableSet_eq_fun
      ((measurable_of_countable (parent r)).comp (measurable_pi_apply (r + 1)))
      (measurable_pi_apply r)
  have hSae : ∀ᵐ x ∂P, x ∈ S := by
    filter_upwards [ae_coherent_pathLaw parent hmass hc] with x hx using fun r => (hx r).symm
  let ν : Measure S := P.comap Subtype.val
  have hν (A : Set S) (hA : MeasurableSet A) : ν A = P (Subtype.val '' A) :=
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hA => (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hA) P hA
  refine ⟨ν, ⟨?_⟩, ?_⟩
  · change ν (univ : Set S) = 1
    have himage : Subtype.val '' (univ : Set S) = S := by simp
    rw [hν _ MeasurableSet.univ, himage]
    exact (mem_ae_iff_prob_eq_one hS).mp hSae
  · intro r b
    change ν {x : S | x.val r = b} = p r b
    have hA : MeasurableSet {x : S | x.val r = b} :=
      ((measurable_pi_apply r).comp measurable_subtype_coe) (measurableSet_singleton b)
    rw [hν _ hA]
    have he : Subtype.val '' {x : S | x.val r = b} = S ∩ (fun x => x r) ⁻¹' {b} := by
      ext x
      exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ ⟨y.property, hy⟩,
        fun ⟨hx, hx'⟩ => ⟨⟨x, hx⟩, hx', rfl⟩⟩
    rw [he, inter_comm, measure_inter_conull (ae_iff.mp hSae)]
    rw [← Measure.map_apply (measurable_pi_apply r) (measurableSet_singleton b)]
    change (pathLaw parent hmass hc).map (fun x => x r) {b} = p r b
    rw [map_eval_pathLaw, law_singleton]

omit [∀ r, MeasurableSpace (X r)] [∀ r, Countable (X r)]
  [∀ r, DiscreteMeasurableSpace (X r)] [∀ r, Nonempty (X r)] in
/-- Scheffé's lemma for masses bounded by one on a countable type. -/
theorem tendsto_tsum_indicator_of_tendsto {ι : Type u} [Countable ι]
    (p : ℕ → ι → ℝ≥0∞) (q : ι → ℝ≥0∞) (hp : ∀ n, ∑' i, p n i ≤ 1)
    (hq : ∑' i, q i = 1) (h : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (q i)))
    (S : Set ι) :
    Tendsto (fun n => ∑' i, S.indicator (p n) i) atTop (𝓝 (∑' i, S.indicator q i)) := by
  let A : ℕ → ℝ≥0∞ := fun n => ∑' i, S.indicator (p n) i
  let B : ℕ → ℝ≥0∞ := fun n => ∑' i, Sᶜ.indicator (p n) i
  have h_lower (T : Set ι) :
      (∑' i, T.indicator q i) ≤ liminf (fun n => ∑' i, T.indicator (p n) i) atTop := by
    let _ : MeasurableSpace ι := ⊤
    let _ : DiscreteMeasurableSpace ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have hf := lintegral_liminf_le (μ := Measure.count)
      (f := fun n i => T.indicator (p n) i) (u := atTop) (fun n => measurable_of_countable _)
    have hlim (i : ι) : liminf (fun n => T.indicator (p n) i) atTop = T.indicator q i := by
      by_cases hi : i ∈ T
      · simpa only [Set.indicator_of_mem hi] using (h i).liminf_eq
      · simp [Set.indicator_of_notMem hi]
    simp_rw [hlim, lintegral_count] at hf
    exact hf
  have h_sum (n : ℕ) : A n + B n ≤ 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [show ∀ i, S.indicator (p n) i + Sᶜ.indicator (p n) i = p n i by
      intro i
      by_cases hi : i ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]]
    exact hp n
  have h_target_sum : (∑' i, S.indicator q i) + (∑' i, Sᶜ.indicator q i) = 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [show ∀ i, S.indicator q i + Sᶜ.indicator q i = q i by
      intro i
      by_cases hi : i ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]]
    exact hq
  apply tendsto_of_le_liminf_of_limsup_le (h_lower S)
  have hA_sub (n : ℕ) : A n ≤ 1 - B n := by
    apply ENNReal.le_sub_of_add_le_right _ (h_sum n)
    exact ne_top_of_le_ne_top (by simp) ((self_le_add_left _ _).trans (h_sum n))
  have hlimA : limsup A atTop ≤ limsup (fun n => 1 - B n) atTop :=
    limsup_le_limsup (.of_forall hA_sub)
  have key := antitone_const_tsub.map_liminf_of_continuousAt (F := atTop) B
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt
  have hq_sub : (∑' i, S.indicator q i) = 1 - (∑' i, Sᶜ.indicator q i) :=
    ENNReal.eq_sub_of_add_eq' (by simp) h_target_sum
  calc
    limsup A atTop ≤ limsup (fun n => 1 - B n) atTop := hlimA
    _ = 1 - liminf B atTop := by simpa only [Function.comp_def] using key.symm
    _ ≤ 1 - (∑' i, Sᶜ.indicator q i) := antitone_const_tsub (h_lower Sᶜ)
    _ = ∑' i, S.indicator q i := hq_sub.symm

end PlanarMapsGrowthFragmentations.UIPT
