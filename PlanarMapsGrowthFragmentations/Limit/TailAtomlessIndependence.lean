/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.IdentDistribIndep

/-!
# Independence under a random injection of a product system

A injection determined by an independent random variable preserves the law of an independent,
identically distributed tuple and remains independent of that tuple after reindexing.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u v w

namespace PlanarMapsGrowthFragmentations.TailAtomless

/-- Auxiliary paired law and independence statement for a random injection. -/
private theorem random_embedding_aux {Ω : Type u} {A : Type v} {ι E : Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → A} {Y : Ω → ι → E}
    (hZ : Measurable Z) (hY : ∀ i, Measurable fun ω => Y ω i)
    (hZY : IndepFun Z (fun ω i => Y ω i) μ)
    (hYind : iIndepFun (fun i ω => Y ω i) μ)
    (hYlaw : ∀ i j, μ.map (fun ω => Y ω i) = μ.map (fun ω => Y ω j))
    (σ : A → ι ↪ ι)
    (hR : Measurable fun p : A × (ι → E) => fun i => p.2 (σ p.1 i)) :
    μ.map (fun ω i => Y ω (σ (Z ω) i)) = μ.map (fun ω i => Y ω i) ∧
      IndepFun Z (fun ω i => Y ω (σ (Z ω) i)) μ := by
  let R : A × (ι → E) → ι → E := fun p i => p.2 (σ p.1 i)
  let Y' : Ω → ι → E := fun ω i => Y ω (σ (Z ω) i)
  let J : A × (ι → E) → A × (ι → E) := fun p => (p.1, R p)
  have hYall : Measurable (fun ω i => Y ω i) := measurable_pi_iff.2 hY
  have hpair : Measurable (fun ω => (Z ω, fun i => Y ω i)) := hZ.prodMk hYall
  have hY'meas : Measurable Y' := hR.comp hpair
  have hpair' : Measurable (fun ω => (Z ω, Y' ω)) := hZ.prodMk hY'meas
  have hRz (z : A) : Measurable (fun y : ι → E => R (z, y)) :=
    hR.comp (measurable_const.prodMk measurable_id)
  have hfixed (z : A) : μ.map (fun ω i => Y ω (σ z i)) = μ.map (fun ω i => Y ω i) := by
    have hreind : iIndepFun (fun i ω => Y ω (σ z i)) μ :=
      hYind.precomp (σ z).injective
    have hid (i : ι) : IdentDistrib (fun ω => Y ω i) (fun ω => Y ω (σ z i)) μ μ :=
      ⟨(hY i).aemeasurable, (hY (σ z i)).aemeasurable, hYlaw i (σ z i)⟩
    exact (IdentDistrib.pi hid hYind hreind).map_eq.symm
  have hJ : Measurable J := measurable_fst.prodMk hR
  have hmap : μ.map (fun ω => (Z ω, Y' ω)) =
      (μ.map Z).prod (μ.map (fun ω i => Y ω i)) := by
    apply Measure.ext_prod
    intro U V hU hV
    rw [Measure.prod_prod]
    change μ.map (fun ω => J (Z ω, fun i => Y ω i)) (U ×ˢ V) = _
    rw [← Function.comp_def, ← Measure.map_map hJ hpair,
      hZY.map_prod_eq_prod_map_map hZ.aemeasurable hYall.aemeasurable,
      Measure.map_apply hJ (hU.prod hV), Measure.prod_apply (hJ (hU.prod hV))]
    calc
      _ = ∫⁻ z, U.indicator (fun _ => μ.map (fun ω i => Y ω i) V) z ∂μ.map Z := by
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ U
        · have hset : (Prod.mk z ⁻¹' (J ⁻¹' (U ×ˢ V))) =
              (fun y : ι → E => R (z, y)) ⁻¹' V := by
            ext y
            simp only [mem_preimage, J, mem_prod, hz, true_and]
          rw [hset, ← Measure.map_apply (hRz z) hV, Measure.map_map (hRz z) hYall]
          change μ.map (fun ω i => Y ω (σ z i)) V = _
          rw [hfixed z]
          simp [indicator_of_mem hz]
        · have hset : (Prod.mk z ⁻¹' (J ⁻¹' (U ×ˢ V))) = ∅ := by
            ext y
            simp [J, hz]
          simp [hset, hz]
      _ = _ := by
        rw [lintegral_indicator hU]
        simp [mul_comm]
  have hY'law : μ.map Y' = μ.map (fun ω i => Y ω i) := by
    have hcomp := congrArg (fun m => m.map Prod.snd) hmap
    rw [Measure.map_map measurable_snd hpair', Measure.map_snd_prod] at hcomp
    simpa only [Function.comp_def, measure_univ, one_smul] using hcomp
  refine ⟨hY'law, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hY'meas.aemeasurable, hY'law]
  exact hmap

/-- Reindexing an independent, identically distributed tuple by a injection determined by an
independent random variable preserves its independence from that variable. -/
theorem indepFun_random_embedding {Ω : Type u} {A : Type v} {ι E : Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → A} {Y : Ω → ι → E}
    (hZ : Measurable Z) (hY : ∀ i, Measurable fun ω => Y ω i)
    (hZY : IndepFun Z (fun ω i => Y ω i) μ)
    (hYind : iIndepFun (fun i ω => Y ω i) μ)
    (hYlaw : ∀ i j, μ.map (fun ω => Y ω i) = μ.map (fun ω => Y ω j))
    (σ : A → ι ↪ ι)
    (hR : Measurable fun p : A × (ι → E) => fun i => p.2 (σ p.1 i)) :
    IndepFun Z (fun ω i => Y ω (σ (Z ω) i)) μ :=
  (random_embedding_aux hZ hY hZY hYind hYlaw σ hR).2

/-- The joint pair determining a random injection remains independent of the reindexed tuple. -/
theorem indepFun_random_embedding_of_pair {Ω : Type u} {A W : Type v} {ι E : Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace E]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → A} {Wz : Ω → W} {Y : Ω → ι → E}
    (hZ : Measurable Z) (hW : Measurable Wz) (hY : ∀ i, Measurable fun ω => Y ω i)
    (hWZY : IndepFun (fun ω => (Wz ω, Z ω)) (fun ω i => Y ω i) μ)
    (hYind : iIndepFun (fun i ω => Y ω i) μ)
    (hYlaw : ∀ i j, μ.map (fun ω => Y ω i) = μ.map (fun ω => Y ω j))
    (σ : A → ι ↪ ι)
    (hR : Measurable fun p : A × (ι → E) => fun i => p.2 (σ p.1 i)) :
    IndepFun (fun ω => (Wz ω, Z ω)) (fun ω i => Y ω (σ (Z ω) i)) μ := by
  let σ' : W × A → ι ↪ ι := fun p => σ p.2
  have hR' : Measurable fun p : (W × A) × (ι → E) => fun i => p.2 (σ' p.1 i) := by
    change Measurable ((fun p : A × (ι → E) => fun i => p.2 (σ p.1 i)) ∘
      fun p : (W × A) × (ι → E) => (p.1.2, p.2))
    apply hR.comp
    exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact indepFun_random_embedding (hW.prodMk hZ) hY hWZY hYind hYlaw σ' hR'

/-- The marginal after a random injection is the original tuple law. -/
theorem map_random_embedding {Ω : Type u} {A : Type v} {ι E : Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → A} {Y : Ω → ι → E}
    (hZ : Measurable Z) (hY : ∀ i, Measurable fun ω => Y ω i)
    (hZY : IndepFun Z (fun ω i => Y ω i) μ)
    (hYind : iIndepFun (fun i ω => Y ω i) μ)
    (hYlaw : ∀ i j, μ.map (fun ω => Y ω i) = μ.map (fun ω => Y ω j))
    (σ : A → ι ↪ ι)
    (hR : Measurable fun p : A × (ι → E) => fun i => p.2 (σ p.1 i)) :
    μ.map (fun ω i => Y ω (σ (Z ω) i)) = μ.map (fun ω i => Y ω i) :=
  (random_embedding_aux hZ hY hZY hYind hYlaw σ hR).1

/-- Independence of a past observation from a future/randomly-reranked system. The fixed
rerankings preserve the tuple law, while the past is independent of the future component. -/
theorem indepFun_future_random_embedding {Ω A B C ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace E] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → B} {X : Ω → A} {Y : Ω → ι → E} {f : A → C}
    (hV : Measurable V) (hX : Measurable X) (hf : Measurable f)
    (hY : ∀ i, Measurable fun ω => Y ω i)
    (hVXY : IndepFun (fun ω => (V ω, X ω)) (fun ω i => Y ω i) μ)
    (hVF : IndepFun V (fun ω => f (X ω)) μ)
    (hYind : iIndepFun (fun i ω => Y ω i) μ)
    (hYlaw : ∀ i j, μ.map (fun ω => Y ω i) = μ.map (fun ω => Y ω j))
    (σ : A → ι ↪ ι)
    (hR : Measurable fun p : A × (ι → E) => fun i => p.2 (σ p.1 i))
    (hGlaw : μ.map (fun ω => (f (X ω), fun i => Y ω (σ (X ω) i))) =
      (μ.map (fun ω => f (X ω))).prod (μ.map (fun ω i => Y ω i))) :
    IndepFun V (fun ω => (f (X ω), fun i => Y ω (σ (X ω) i))) μ := by
  let R : A × (ι → E) → ι → E := fun p i => p.2 (σ p.1 i)
  let G : Ω → C × (ι → E) := fun ω => (f (X ω), fun i => Y ω (σ (X ω) i))
  let J : (B × A) × (ι → E) → B × (C × (ι → E)) :=
    fun p => (p.1.1, (f p.1.2, R (p.1.2, p.2)))
  let H : B × A → B × C := fun p => (p.1, f p.2)
  have hYall : Measurable (fun ω i => Y ω i) := measurable_pi_iff.2 hY
  have hVX : Measurable (fun ω => (V ω, X ω)) := hV.prodMk hX
  have hRer : Measurable (fun ω i => Y ω (σ (X ω) i)) :=
    hR.comp (hX.prodMk hYall)
  have hG : Measurable G := (hf.comp hX).prodMk hRer
  have hfixed (z : A) : μ.map (fun ω i => Y ω (σ z i)) = μ.map (fun ω i => Y ω i) := by
    have hreind : iIndepFun (fun i ω => Y ω (σ z i)) μ :=
      hYind.precomp (σ z).injective
    have hid (i : ι) : IdentDistrib (fun ω => Y ω i) (fun ω => Y ω (σ z i)) μ μ :=
      ⟨(hY i).aemeasurable, (hY (σ z i)).aemeasurable, hYlaw i (σ z i)⟩
    exact (IdentDistrib.pi hid hYind hreind).map_eq.symm
  have hJ : Measurable J := by
    apply (measurable_fst.comp measurable_fst).prodMk
    exact ((hf.comp (measurable_snd.comp measurable_fst)).prodMk
      (hR.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hH : Measurable H := measurable_fst.prodMk (hf.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hG.aemeasurable]
  apply Measure.ext_prod
  intro U F hU hF
  rw [Measure.prod_prod, hGlaw]
  change μ.map (fun ω => J ((V ω, X ω), fun i => Y ω i)) (U ×ˢ F) = _
  rw [← Function.comp_def, ← Measure.map_map hJ (hVX.prodMk hYall),
    hVXY.map_prod_eq_prod_map_map hVX.aemeasurable hYall.aemeasurable,
    Measure.map_apply hJ (hU.prod hF), Measure.prod_apply (hJ (hU.prod hF))]
  have hmapH : (μ.map (fun ω => (V ω, X ω))).map H =
      (μ.map V).prod (μ.map (fun ω => f (X ω))) := by
    rw [Measure.map_map hH hVX]
    exact hVF.map_prod_eq_prod_map_map hV.aemeasurable (hf.comp hX).aemeasurable
  let D : B × C → ℝ≥0∞ := (Prod.fst ⁻¹' U).indicator fun p =>
    μ.map (fun ω i => Y ω i) (Prod.mk p.2 ⁻¹' F)
  calc
    _ = ∫⁻ z, D (H z)
        ∂μ.map (fun ω => (V ω, X ω)) := by
      apply lintegral_congr
      rintro ⟨v, x⟩
      by_cases hv : v ∈ U
      · have hset : (Prod.mk (v, x) ⁻¹' (J ⁻¹' (U ×ˢ F))) =
            (fun y : ι → E => R (x, y)) ⁻¹' (Prod.mk (f x) ⁻¹' F) := by
          ext y
          simp only [mem_preimage, J, mem_prod, hv, true_and]
        have hRx : Measurable (fun y : ι → E => R (x, y)) :=
          hR.comp (measurable_const.prodMk measurable_id)
        rw [hset, ← Measure.map_apply hRx (measurable_prodMk_left hF),
          Measure.map_map hRx hYall]
        change μ.map (fun ω i => Y ω (σ x i)) (Prod.mk (f x) ⁻¹' F) = _
        rw [hfixed x]
        simp [D, H, hv]
      · have hset : (Prod.mk (v, x) ⁻¹' (J ⁻¹' (U ×ˢ F))) = ∅ := by
          ext y
          simp [J, hv]
        simp [hset, D, H, mem_preimage, hv]
    _ = ∫⁻ z, D z
        ∂(μ.map (fun ω => (V ω, X ω))).map H := by
      exact (lintegral_map (((measurable_measure_prodMk_left hF).comp
        measurable_snd).indicator (hU.preimage measurable_fst)) hH).symm
    _ = ∫⁻ z, D z
        ∂(μ.map V).prod (μ.map (fun ω => f (X ω))) := by rw [hmapH]
    _ = ∫⁻ v, U.indicator
        (fun _ => (μ.map (fun ω => f (X ω))).prod (μ.map (fun ω i => Y ω i)) F) v
        ∂μ.map V := by
      rw [lintegral_prod D (((measurable_measure_prodMk_left hF).comp
        measurable_snd).indicator (hU.preimage measurable_fst)).aemeasurable]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ U
      · simp only [D]
        simp [hv]
        exact (Measure.prod_apply hF).symm
      · simp [D, hv]
    _ = _ := by
      rw [lintegral_indicator hU]
      simp [mul_comm]


end PlanarMapsGrowthFragmentations.TailAtomless
