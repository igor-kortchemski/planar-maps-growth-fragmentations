/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.SphereHistory
import all PercolationLooptrees.Proofs.ExistsUipt

/-!
# Discrete limits for the uniform monogon

The cap equivalence transports the sealing exploration to the finite monogon census.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PlanarMapsGrowthFragmentations.UIPT.Sphere

open BGW.RandomMaps PercolationLooptrees
open PercolationLooptrees.Proofs PercolationLooptrees.Proofs.ExistsUipt

private noncomputable def observe {B : Type*} (f : ∀ n, SimpleBoundaryTriangulation n 1 → B)
    (N : ℕ) (T : ExposureBoundaryMap) : Option B :=
  if h : 3 ≤ N ∧ T ∈ sphereTriangulations N then
    some (f (N - 1) (Cap.capEquiv h.1 ⟨T, h.2⟩))
  else none

private theorem observe_mass {B : Type*} (f : ∀ n, SimpleBoundaryTriangulation n 1 → B)
    (N : ℕ) (hN : 3 ≤ N) (b : B) :
    uniformTriangulation N {T | observe f N T = some b} =
      (Nat.card {U : SimpleBoundaryTriangulation (N - 1) 1 // f (N - 1) U = b} : ℝ≥0∞) /
        (Nat.card (SimpleBoundaryTriangulation (N - 1) 1) : ℝ≥0∞) := by
  classical
  let e := Cap.capEquiv hN
  let A : Set ExposureBoundaryMap := {T | observe f N T = some b}
  let E : ↥(sphereTriangulations N ∩ A) ≃
      {U : SimpleBoundaryTriangulation (N - 1) 1 // f (N - 1) U = b} :=
    { toFun := fun T => ⟨e ⟨T.val, T.property.1⟩, by
        have h := T.property.2
        simpa [A, observe, hN, T.property.1, e] using h⟩
      invFun := fun U => ⟨e.symm U.val, (e.symm U.val).property, by
        simpa [A, observe, hN, (e.symm U.val).property, e] using U.property⟩
      left_inv := fun T => Subtype.ext
        (congrArg (fun T : sphereTriangulations N => T.val)
          (e.symm_apply_apply ⟨T.val, T.property.1⟩))
      right_inv := fun U => Subtype.ext (e.apply_symm_apply U.val) }
  change uniformTriangulation N A = _
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    measure_count_eq_natCard ((Cap.finite_sphereTriangulations N).subset inter_subset_left),
    measure_count_eq_natCard (Cap.finite_sphereTriangulations N),
    Nat.card_congr E, Nat.card_congr e, div_eq_mul_inv, mul_comm]

/-- Every countable observation of a uniform monogon determined by a fixed package ball
has a normalized limit. -/
theorem monogon_observation_limits {B : Type*} [Countable B] [Nonempty B] (r : ℕ)
    (f : ∀ n, SimpleBoundaryTriangulation n 1 → B)
    (hf : ∀ {n m} (U : SimpleBoundaryTriangulation n 1)
      (V : SimpleBoundaryTriangulation m 1),
      ((Peeling.rep U.1.1).toDartMap.ball r).IsIsomorphic
        ((Peeling.rep V.1.1).toDartMap.ball r) → f n U = f m V) :
    ∃ q : B → ℝ≥0∞, (∑' b, q b) = 1 ∧ ∀ b,
      Tendsto (fun n => (Nat.card {U : SimpleBoundaryTriangulation n 1 // f n U = b} : ℝ≥0∞) /
        (Nat.card (SimpleBoundaryTriangulation n 1) : ℝ≥0∞)) atTop (𝓝 (q b)) := by
  classical
  let Witness (e : Peeling.History) :=
    ∃ n, ∃ U : SimpleBoundaryTriangulation n 1, Peeling.explore Peeling.peelRule e.length U = e
  let label (e : Peeling.History) : B :=
    if h : Witness e then f h.choose h.choose_spec.choose else Classical.arbitrary B
  have hlabel (N k : ℕ) (T : sphereTriangulations N) (e : Peeling.History)
      (hlen : e.length = k) (hseal : e.SealsWith Peeling.holeAges r)
      (he : peelingExposure Peeling.peelRule N k T.val = e) :
      observe f N T.val = some (label e) := by
    have hN := three_le_of_mem_sphereTriangulations T.property
    have hT : 3 ≤ N ∧ T.val ∈ sphereTriangulations N := ⟨hN, T.property⟩
    let U := Cap.capEquiv hN T
    have hU : Peeling.explore Peeling.peelRule e.length U = e := by
      simpa only [hlen, peelingExposure, dite_eq_left hT] using he
    have hW : Witness e := ⟨N - 1, U, hU⟩
    rw [observe, dite_eq_left hT,
      show label e = f hW.choose hW.choose_spec.choose from dite_eq_left hW]
    exact congrArg some (hf U hW.choose_spec.choose
      (Peeling.ball_isIsomorphic_of_sealsWith hseal U _ hU hW.choose_spec.choose_spec))
  obtain ⟨q, hq, hlim⟩ := SphereHistory.observation_limits r (observe f) label hlabel
  refine ⟨q, hq, fun b => ?_⟩
  apply ((hlim b).comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  change uniformTriangulation (n + 1) {T | observe f (n + 1) T = some b} = _
  have h := observe_mass f (n + 1) (by omega) b
  generalize he : n + 1 - 1 = k at h
  have hk : k = n := by omega
  subst k
  exact h

end PlanarMapsGrowthFragmentations.UIPT.Sphere
