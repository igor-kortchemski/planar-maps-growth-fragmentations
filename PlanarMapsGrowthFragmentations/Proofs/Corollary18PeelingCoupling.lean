/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.Lemma17
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Coupling
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitTransport

/-!
# Coupling the peeling ages with the maps and their limiting drivers
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma17Node Proposition12Node

private theorem graph_observation_ae {C S W : Type*}
    [MeasurableSpace C] [MeasurableSpace S] [MeasurableSpace W] [MeasurableEq S]
    {P : Measure C} {V : Measure W} {K : W → C} {X : W → S} {f : C → S}
    (hK : Measurable K) (hX : Measurable X) (hf : Measurable f)
    (h : V.map (fun w => (K w, X w)) = P.map (fun c => (c, f c))) :
    ∀ᵐ w ∂V, X w = f (K w) := by
  let B : Set (C × S) := {z | z.2 = f z.1}
  have hB : MeasurableSet B := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hm : Measurable (fun c : C => (c, f c)) := measurable_id.prodMk hf
  have he : ∀ᵐ z ∂V.map (fun w => (K w, X w)), z ∈ B := by
    rw [h]
    apply (ae_map_iff hm.aemeasurable hB).mpr
    exact ae_of_all _ fun _ => rfl
  exact ae_of_ae_map (hK.prodMk hX).aemeasurable he

private theorem map_snd_graph {C S : Type*} [MeasurableSpace C] [MeasurableSpace S]
    (P : ProbabilityMeasure C) {f : C → S} (hf : Measurable f) :
    (P.map (fun c => (c, f c))).map Prod.snd = P.map f := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun c : C => (c, f c)) := measurable_id.prodMk hf
  rw [Measure.map_map measurable_snd hm]
  rfl

private theorem map_fst_of_graph {C S W : Type*}
    [MeasurableSpace C] [MeasurableSpace S] [MeasurableSpace W]
    {P : Measure C} {V : Measure W} {K : W → C} {X : W → S} {f : C → S}
    (hK : Measurable K) (hX : Measurable X) (hf : Measurable f)
    (h : V.map (fun w => (K w, X w)) = P.map (fun c => (c, f c))) : V.map K = P := by
  have hm : Measurable (fun c : C => (c, f c)) := measurable_id.prodMk hf
  have hh := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst (hK.prodMk hX),
    Measure.map_map measurable_fst hm] at hh
  exact hh.trans Measure.map_id

/-- Lemma 17 yields a representation of each finite family in which the full maps and holding
times have their original law, and the limit retains the full independent driving array. -/
theorem exists_peelingAge_representation (A : PeelingAlgorithm) (hA : A.IsLayers)
    (F : Finset Ulam) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (hpInf : Tendsto p atTop atTop)
    {ν : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ν]
    (hν : IsXi (fun (f : CadlagPath ℝ) t => f t) ν) :
    let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
    ∃ (M : ℕ → (unitInterval × unitInterval) → Triangulation × (Ulam × ℕ → ℝ))
      (D : (unitInterval × unitInterval) → Ulam → CadlagPath ℝ),
      (∀ n, MeasurePreserving (M n) V (mapWithClocksLaw (p n))) ∧
      MeasurePreserving D V (Measure.infinitePi fun _ : Ulam => ν) ∧
      ∀ᵐ w ∂V, J1Tendsto (fun n t (u : F) => mapAgeTwig A (p n) (M n w) u t)
        (fun t (u : F) => cell (3 / 2) (2 * tTri) (fun u r => D w u r) u t) := by
  classical
  let Γ := Ulam × ℕ → ℝ
  let C (n : ℕ) := BoltzmannRep (p n) × Γ
  let G := Ulam → CadlagPath ℝ
  let Pexp := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  let P (n : ℕ) : Measure (C n) := (boltzmannRepMeasure (p n)).prod Pexp
  let Q : Measure G := Measure.infinitePi fun _ : Ulam => ν
  let I (n : ℕ) (c : C n) : Triangulation × Γ := (c.1.triangulation, c.2)
  let ξ (z : G) (u : Ulam) (t : ℝ≥0) := z u t
  let Y (n : ℕ) (z : Triangulation × Γ) (t : ℝ≥0) (u : F) := mapAgeTwig A (p n) z u t
  let Z (z : G) (t : ℝ≥0) (u : F) := cell (3 / 2) (2 * tTri) (ξ z) u t
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ (n : ℕ) := boltzmannProbability (p n) (hp n)
  let _ (n : ℕ) := isProbabilityMeasure_boltzmannRepMeasure (hp n)
  let _ (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp [P, Pexp]
    infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (mapWithClocksLaw (p n)) := by
    unfold mapWithClocksLaw
    infer_instance
  have hI (n : ℕ) : MeasurePreserving (I n) (P n) (mapWithClocksLaw (p n)) := by
    have hm : Measurable (BoltzmannRep.triangulation (p := p n)) := measurable_of_countable _
    refine ⟨(hm.comp measurable_fst).prodMk measurable_snd, ?_⟩
    change ((boltzmannRepMeasure (p n)).prod Pexp).map
      (Prod.map BoltzmannRep.triangulation id) = (boltzmann (p n)).prod Pexp
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, map_boltzmannRepMeasure]
  have hξ : IsDriving ξ Q := by
    refine ⟨fun u => isXi_comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : Ulam => ν) u) hν, ?_⟩
    exact iIndepFun_infinitePi (fun _ => CadlagPath.measurable_coe)
  have hLaw : TendstoInLawJoint atTop (fun n => mapWithClocksLaw (p n)) Y
      (fun _ _ (_ : F) => ()) Q Z (fun _ (_ : F) => ()) :=
    (((lemma17 A hA).2 G Q ξ hξ) F).comp_tendsto hpInf
  let S := CadlagPath (F → ℝ) × (F → Unit)
  let W (n : ℕ) (c : C n) : S := pairPath (Y n) (fun _ (_ : F) => ()) (I n c)
  let R (z : G) : S := pairPath Z (fun _ (_ : F) => ()) z
  have hW (n : ℕ) : AEMeasurable (W n) (P n) := by
    have hy := (hLaw.aePath n).aemeasurable_pairPath
      (aemeasurable_const (b := fun (_ : F) => ()))
    exact hy.comp_quasiMeasurePreserving (hI n).quasiMeasurePreserving
  have hR : AEMeasurable R Q := hLaw.aePath_limit.aemeasurable_pairPath aemeasurable_const
  let W' (n : ℕ) := (hW n).mk (W n)
  let R' := hR.mk R
  let PN (n : ℕ) : ProbabilityMeasure (C n) := ⟨P n, inferInstance⟩
  let QN : ProbabilityMeasure G := ⟨Q, inferInstance⟩
  let J (n : ℕ) : ProbabilityMeasure (C n × S) := (PN n).map (fun c => (c, W' n c))
  let J' : ProbabilityMeasure (G × S) := QN.map (fun z => (z, R' z))
  have hweak : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 (J'.map Prod.snd)) := by
    have hn (n : ℕ) : (J n).map Prod.snd =
        jointLaw (mapWithClocksLaw (p n)) (Y n) (fun _ (_ : F) => ()) := by
      rw [show (J n).map Prod.snd = (PN n).map (W' n) from
        map_snd_graph (PN n) (hW n).measurable_mk]
      apply ProbabilityMeasure.toMeasure_injective
      change (P n).map (W' n) = _
      rw [toMeasure_jointLaw, Measure.map_congr (hW n).ae_eq_mk.symm, ← (hI n).map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable (by
        rw [(hI n).map_eq]
        exact (hLaw.aePath n).aemeasurable_pairPath
          (aemeasurable_const (b := fun (_ : F) => ())))
        (hI n).measurable.aemeasurable).symm
    have hlim : J'.map Prod.snd = jointLaw Q Z (fun _ (_ : F) => ()) := by
      rw [show J'.map Prod.snd = QN.map R' from map_snd_graph QN hR.measurable_mk]
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_congr hR.ae_eq_mk.symm
    simpa only [hn, hlim] using hLaw.tendsto_jointLaw
  obtain ⟨K, L, X, B, hK, hL, hX, hB, hKX, hLB, hconv⟩ :=
    exists_joint_observation_representation J J' hweak
  let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
  have hKp (n : ℕ) : MeasurePreserving (K n) V (P n) :=
    ⟨hK n, map_fst_of_graph (hK n) (hX n) (hW n).measurable_mk (hKX n)⟩
  have hLp : MeasurePreserving L V Q :=
    ⟨hL, map_fst_of_graph hL hB hR.measurable_mk hLB⟩
  have hx (n : ℕ) : ∀ᵐ w ∂V, ⇑(X n w).1 = Y n (I n (K n w)) := by
    filter_upwards [
      graph_observation_ae (hK n) (hX n) (hW n).measurable_mk (hKX n),
      (hKp n).quasiMeasurePreserving.ae (hW n).ae_eq_mk,
      ((hI n).comp (hKp n)).quasiMeasurePreserving.ae (hLaw.aePath n).ofFun_ae_eq]
      with w h₁ h₂ h₃
    rw [h₁, ← h₂]
    exact h₃
  have hb : ∀ᵐ w ∂V, ⇑(B w).1 = Z (L w) := by
    filter_upwards [graph_observation_ae hL hB hR.measurable_mk hLB,
      hLp.quasiMeasurePreserving.ae hR.ae_eq_mk,
      hLp.quasiMeasurePreserving.ae hLaw.aePath_limit.ofFun_ae_eq] with w h₁ h₂ h₃
    rw [h₁, ← h₂]
    exact h₃
  refine ⟨fun n => I n ∘ K n, L, fun n => (hI n).comp (hKp n), hLp, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hx, hb] with w hw hwX hwB
  have ht := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp ((continuous_fst.tendsto (B w)).comp hw)
  change J1Tendsto (fun n => ⇑(X n w).1) (⇑(B w).1) at ht
  rw [show (fun n => ⇑(X n w).1) = fun n => Y n (I n (K n w)) from funext hwX,
    hwB] at ht
  exact ht

end PlanarMapsGrowthFragmentations.Corollary18Node
