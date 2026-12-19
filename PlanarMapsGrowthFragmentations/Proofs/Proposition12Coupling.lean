/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

/-!
# Lifting a cutoff representation to the driving path

The disintegration argument extends `BGW.Probability.exists_countable_resampling`
to a standard Borel coordinate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Proposition12Node

noncomputable section

/-- Conditional resampling of a standard Borel coordinate over an already chosen
observation. The observation is kept unchanged on the product extension. The conclusion
preserves its entire joint law with C; it does not require J to be a graph law.
This allows a representation of the limiting pair to retain its driving path. -/
theorem exists_lift_of_jointLaw
    {C S Ω : Type*} [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ProbabilityMeasure (C × S)) (X : Ω → S) (hX : Measurable X)
    (hLaw : Measure.map X μ = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S)) :
    ∃ K : Ω × unitInterval → C, Measurable K ∧
      Measure.map (fun z => (K z, X z.1))
        (μ.prod (volume : Measure unitInterval)) = (J : Measure (C × S)) := by
  let _ : Nonempty (C × S) := J.nonempty
  let _ : Nonempty C := ⟨(Classical.choice (inferInstance : Nonempty (C × S))).1⟩
  let ρ : Measure (S × C) := Measure.map Prod.swap (J : Measure (C × S))
  have hρfst : ρ.fst = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S) := by
    change Measure.map Prod.fst (Measure.map Prod.swap (J : Measure (C × S))) =
      Measure.map Prod.snd (J : Measure (C × S))
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  obtain ⟨f, hf, hfLaw⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  let K : Ω × unitInterval → C := fun z => f (X z.1) z.2
  have hK : Measurable K := hf.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  refine ⟨K, hK, ?_⟩
  apply (MeasurableEquiv.prodComm).measurableEmbedding.map_injective
  change Measure.map Prod.swap (Measure.map (fun z => (K z, X z.1))
    (μ.prod (volume : Measure unitInterval))) = Measure.map Prod.swap (J : Measure (C × S))
  have hF : Measurable (fun z : Ω × unitInterval => (K z, X z.1)) :=
    hK.prodMk (hX.comp measurable_fst)
  have hmap : Measure.map Prod.swap (Measure.map (fun z : Ω × unitInterval =>
      (K z, X z.1)) (μ.prod (volume : Measure unitInterval))) =
      Measure.map (fun z : Ω × unitInterval => (X z.1, K z))
        (μ.prod (volume : Measure unitInterval)) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using
      Measure.map_map measurable_swap hF
  rw [hmap]
  change Measure.map (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) _ = _
  ext A hA
  have hXF : Measurable (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) :=
    (hX.comp measurable_fst).prodMk hK
  rw [Measure.map_apply hXF hA, Measure.prod_apply (hA.preimage hXF)]
  change _ = ρ A
  rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hA]
  rw [hρfst, ← hLaw]
  rw [lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA) hX]
  apply lintegral_congr_ae
  filter_upwards with ω
  rw [← hfLaw (X ω)]
  rw [Measure.map_apply hf.of_uncurry_left]
  · rfl
  · exact measurable_prodMk_left hA




/-- Countable representatives used by the Boltzmann measure at a fixed perimeter. -/
structure BoltzmannRep (p : ℕ) where
  size : ℕ
  isoClass : triangulations size p

instance (p : ℕ) : Countable (BoltzmannRep p) := by
  let (n : ℕ) : Finite (triangulations n p) :=
    (Enumeration.finite_triangulations n p).to_subtype
  exact Function.Injective.countable (f := fun r : BoltzmannRep p =>
    (⟨r.size, r.isoClass⟩ : Σ n : ℕ, triangulations n p)) (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      cases h
      rfl)

instance (p : ℕ) : MeasurableSpace (BoltzmannRep p) := ⊤

instance (p : ℕ) : MeasurableSingletonClass (BoltzmannRep p) := ⟨fun _ => trivial⟩

/-- Read the representative triangulation from its class. -/
def BoltzmannRep.triangulation {p : ℕ} (r : BoltzmannRep p) : Triangulation :=
  Quotient.out r.isoClass.val

/-- The Boltzmann weights on the countable space of representatives. -/
def boltzmannRepMeasure (p : ℕ) : Measure (BoltzmannRep p) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (criticalWeight ^ n / Z p) •
    Measure.sum fun q : triangulations n p => Measure.dirac (⟨n, q⟩ : BoltzmannRep p)

/-- Observation of the representative triangulations gives the original Boltzmann law. -/
theorem map_boltzmannRepMeasure (p : ℕ) :
    (boltzmannRepMeasure p).map BoltzmannRep.triangulation = boltzmann p := by
  have hm : Measurable (BoltzmannRep.triangulation (p := p)) := measurable_of_countable _
  ext S hS
  rw [Measure.map_apply hm hS, boltzmann, boltzmannRepMeasure,
    Measure.sum_apply _ (hm hS), Measure.sum_apply _ hS]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, Measure.smul_apply, countingLaw, Measure.sum_apply _ (hm hS),
    Measure.sum_apply _ hS]
  congr 1
  apply tsum_congr
  intro q
  rw [Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
  rfl

/-- The representative weights have total mass one at every positive perimeter. -/
theorem isProbabilityMeasure_boltzmannRepMeasure {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (boltzmannRepMeasure p) := by
  let : IsProbabilityMeasure (boltzmann p) := boltzmannProbability p hp
  constructor
  have hm : Measurable (BoltzmannRep.triangulation (p := p)) := measurable_of_countable _
  have h := congrArg (fun m : Measure Triangulation => m univ) (map_boltzmannRepMeasure p)
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h
  exact h.trans (measure_univ (μ := boltzmann p))


/-- A representation of convergent observations can retain both the varying discrete data and
the limiting driving data with their one-index joint laws. -/
theorem exists_joint_observation_representation {D S : Type*} {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, StandardBorelSpace (C n)]
    [MeasurableSpace D] [StandardBorelSpace D]
    [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] (J : ∀ n, ProbabilityMeasure (C n × S)) (Q : ProbabilityMeasure (D × S))
    (h : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 (Q.map Prod.snd))) :
    let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
    ∃ (K : ∀ n, unitInterval × unitInterval → C n) (L : unitInterval × unitInterval → D)
      (X : ℕ → unitInterval × unitInterval → S) (Y : unitInterval × unitInterval → S),
      (∀ n, Measurable (K n)) ∧ Measurable L ∧ (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, V.map (fun ω => (K n ω, X n ω)) = (J n : Measure (C n × S))) ∧
      V.map (fun ω => (L ω, Y ω)) = (Q : Measure (D × S)) ∧
      ∀ᵐ ω ∂V, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hconv⟩ := exists_tendsto_ae_of_standardBorel h
  choose K hK hlK using fun n =>
    exists_lift_of_jointLaw volume (J n) (X n) (hX n) (hXlaw n)
  obtain ⟨L, hL, hlL⟩ := exists_lift_of_jointLaw volume Q Y hY hYlaw
  refine ⟨K, L, fun n => X n ∘ Prod.fst, Y ∘ Prod.fst, hK, hL,
    fun n => (hX n).comp measurable_fst, hY.comp measurable_fst, hlK, hlL, ?_⟩
  exact (measurePreserving_fst (μ := (volume : Measure unitInterval))
    (ν := (volume : Measure unitInterval))).quasiMeasurePreserving.ae hconv

end

end PlanarMapsGrowthFragmentations.Proposition12Node
