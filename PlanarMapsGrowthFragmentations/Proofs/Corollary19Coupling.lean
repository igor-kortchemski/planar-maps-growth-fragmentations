/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Coupling

/-!
# Coupling discrete observations over a prescribed limit sample

The product extension preserves each whole discrete observation law and fixes the
limit on the original probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Proposition12Node

/-- A Skorokhod representation with one-index joint laws can be pulled back to a
product extension of the given limit space. -/
theorem exists_coupling_over_limit {S Ω : Type*} {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, StandardBorelSpace (C n)]
    [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (J : ∀ n, ProbabilityMeasure (C n × S)) (Y : Ω → S) (hY : Measurable Y)
    (h : Tendsto (fun n => (J n).map Prod.snd) atTop
      (𝓝 (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) Y))) :
    let P := (volume : Measure unitInterval).prod μ
    ∃ (K : ∀ n, unitInterval × Ω → C n) (X : ℕ → unitInterval × Ω → S),
      (∀ n, Measurable (K n)) ∧ (∀ n, Measurable (X n)) ∧
      (∀ n, P.map (fun w => (K n w, X n w)) = (J n : Measure (C n × S))) ∧
      ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop (𝓝 (Y w.2)) := by
  let Q : ProbabilityMeasure (Unit × S) :=
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (fun w => ((), Y w))
  have hQ : Q.map Prod.snd =
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) Y := by
    apply Subtype.ext
    change (μ.map (fun w => ((), Y w))).map Prod.snd = μ.map Y
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hY)]
    rfl
  obtain ⟨K, L, X, Z, hK, hL, hX, hZ, hJ, hLZ, hconv⟩ :=
    exists_joint_observation_representation J Q (hQ.symm ▸ h)
  let V := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
  let Q' : ProbabilityMeasure ((unitInterval × unitInterval) × S) :=
    ProbabilityMeasure.map (⟨V, inferInstance⟩ : ProbabilityMeasure (unitInterval × unitInterval))
      (fun w => (w, Z w))
  have hZv : V.map Z = μ.map Y := by
    have hh := congrArg (Measure.map Prod.snd) hLZ
    rw [Measure.map_map measurable_snd (hL.prodMk hZ)] at hh
    change V.map Z = Measure.map Prod.snd (Q : Measure (Unit × S)) at hh
    exact hh.trans (congrArg (fun q : ProbabilityMeasure S => (q : Measure S)) hQ)
  have hmZ : Measurable (fun w : unitInterval × unitInterval => (w, Z w)) :=
    measurable_id.prodMk hZ
  have hQ' : μ.map Y = ((Q'.map Prod.snd : ProbabilityMeasure S) :
      Measure S) := by
    change μ.map Y = (V.map (fun w => (w, Z w))).map Prod.snd
    rw [Measure.map_map measurable_snd hmZ]
    exact hZv.symm
  obtain ⟨R, hR, hRY⟩ := exists_lift_of_jointLaw μ Q' Y hY hQ'
  let P := (volume : Measure unitInterval).prod μ
  let W (w : unitInterval × Ω) := R w.swap
  have hW : Measurable W := hR.comp measurable_swap
  have hWY : P.map (fun w => (W w, Y w.2)) = (Q' : Measure _) := by
    calc
      P.map (fun w => (W w, Y w.2)) =
          (P.map Prod.swap).map (fun z => (R z, Y z.1)) :=
        (Measure.map_map (hR.prodMk (hY.comp measurable_fst)) measurable_swap).symm
      _ = _ := (congrArg (Measure.map (fun z => (R z, Y z.1))) Measure.prod_swap).trans hRY
  have hmWY : Measurable (fun w : unitInterval × Ω => (W w, Y w.2)) :=
    hW.prodMk (hY.comp measurable_snd)
  have hWV : P.map W = V := by
    have hh := congrArg (Measure.map Prod.fst) hWY
    rw [Measure.map_map measurable_fst hmWY] at hh
    change P.map W = (V.map (fun w => (w, Z w))).map Prod.fst at hh
    rw [Measure.map_map measurable_fst hmZ] at hh
    change P.map W = V.map id at hh
    rwa [Measure.map_id] at hh
  have hgraph : ∀ᵐ w ∂P, Z (W w) = Y w.2 := by
    have hmeas : MeasurableSet {z : (unitInterval × unitInterval) × S | Z z.1 = z.2} :=
      measurableSet_eq_fun (hZ.comp measurable_fst) measurable_snd
    apply (ae_map_iff (hW.prodMk (hY.comp measurable_snd)).aemeasurable hmeas).mp
    change ∀ᵐ z ∂P.map (fun w => (W w, Y w.2)), Z z.1 = z.2
    rw [hWY, show (Q' : Measure _) = V.map (fun w => (w, Z w)) from rfl]
    exact (ae_map_iff hmZ.aemeasurable hmeas).mpr
      (ae_of_all _ fun _ => rfl)
  refine ⟨fun n => K n ∘ W, fun n => X n ∘ W, fun n => (hK n).comp hW,
    fun n => (hX n).comp hW, ?_, ?_⟩
  · intro n
    calc
      P.map (fun w => (K n (W w), X n (W w))) =
          (P.map W).map (fun w => (K n w, X n w)) :=
        (Measure.map_map ((hK n).prodMk (hX n)) hW).symm
      _ = _ := (congrArg (Measure.map (fun w => (K n w, X n w))) hWV).trans (hJ n)
  · have hm : MeasurePreserving W P V := ⟨hW, hWV⟩
    filter_upwards [hm.quasiMeasurePreserving.ae hconv, hgraph] with w hw he
    simpa only [Function.comp_apply, he] using hw

end PlanarMapsGrowthFragmentations.Corollary19Node
