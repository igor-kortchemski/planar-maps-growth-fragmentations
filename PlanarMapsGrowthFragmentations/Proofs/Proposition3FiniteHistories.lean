/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3Finite

/-!
# Summation over the finite Boltzmann histories in Proposition 3
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 Counting RootStep

/-- Finite triangulations of the given perimeter. -/
abbrev FinitePolygon (p : ℕ) := {T : Triangulation // Finite T.Dart ∧ T.perimeter = p}

/-- Two triangulations represent the same history when their time-`n` states are isomorphic. -/
def historySetoid (A : PeelingAlgorithm) (n p : ℕ) : Setoid (FinitePolygon p) where
  r T U := (A.explore T.val n).Same (A.explore U.val n)
  iseqv :=
    ⟨fun T => same_refl (A.explore T.val n),
      fun {T U} => same_symm (valid_of_reachable (explore_reachable A T.val n))
        (valid_of_reachable (explore_reachable A U.val n)),
      fun {T U V} => same_trans (k := A.explore V.val n)
        (j := A.explore U.val n) (valid_of_reachable (explore_reachable A T.val n))⟩

/-- The classes of histories realized by finite triangulations of the given perimeter. -/
abbrev FiniteHistory (A : PeelingAlgorithm) (n p : ℕ) := Quotient (historySetoid A n p)

instance finiteHistory_countable (A : PeelingAlgorithm) (n p : ℕ) :
    Countable (FiniteHistory A n p) := by
  let f (i : Census p) : FiniteHistory A n p := Quotient.mk _ ⟨i.rep, i.spec.1, i.spec.2.1⟩
  apply Function.Surjective.countable (f := f)
  intro x
  induction x using Quotient.inductionOn with
  | _ T =>
    obtain ⟨i, hi⟩ := Census.exists_rep T.val T.property.1 T.property.2
    obtain ⟨e⟩ := iso_mapIso hi
    exact ⟨i, Quotient.sound ⟨_, explore_iso A e n⟩⟩

/-- The event in the ambient space for one history class. -/
def historyClass {A : PeelingAlgorithm} {n p : ℕ} (x : FiniteHistory A n p) :
    Set Triangulation :=
  {T | (A.explore (Quotient.out x).val n).Same (A.explore T n)}

/-- Distinct finite history classes give disjoint events in the ambient space. -/
theorem historyClass_pairwiseDisjoint (A : PeelingAlgorithm) (n p : ℕ) :
    Pairwise (fun x y : FiniteHistory A n p => Disjoint (historyClass x) (historyClass y)) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro T hx hy
  have hv := valid_of_reachable (explore_reachable A T n)
  have hy' := same_symm (valid_of_reachable (explore_reachable A (Quotient.out y).val n)) hv hy
  have h := same_trans (valid_of_reachable (explore_reachable A (Quotient.out x).val n)) hx hy'
  exact hxy ((Quotient.out_eq x).symm.trans ((Quotient.sound h).trans (Quotient.out_eq y)))

/-- Integration on a family of finite Boltzmann history classes is summation against their
weights. The observable is assumed constant on each history class. -/
theorem lintegral_historyClasses (hR : ReachableRegions) (A : PeelingAlgorithm) (n p : ℕ)
    (D : Set (FiniteHistory A n p)) (F : Triangulation → ℝ≥0∞)
    (hF : ∀ T U, (A.explore T n).Same (A.explore U n) → F T = F U) :
    ∫⁻ T in ⋃ x : D, historyClass x.val, F T ∂boltzmann p =
      ∑' x : D, F (Quotient.out x.val).val *
        ENNReal.ofReal (boltzmannWeight p (A.explore (Quotient.out x.val).val n)) := by
  have hm (x : D) : NullMeasurableSet (historyClass x.val) (boltzmann p) :=
    nullMeasurableSet_history p A (Quotient.out x.val).val n
  have hd : Pairwise (fun x y : D => Disjoint (historyClass x.val) (historyClass y.val)) :=
    fun x y h => historyClass_pairwiseDisjoint A n p (fun e => h (Subtype.ext e))
  rw [lintegral_iUnion₀ hm (fun x y h => (hd h).aedisjoint) F]
  apply tsum_congr
  intro x
  let T := (Quotient.out x.val).val
  have hT : T.perimeter = p := (Quotient.out x.val).property.2
  have hc : F =ᵐ[(boltzmann p).restrict (historyClass x.val)] fun _ => F T :=
    (ae_restrict_iff'₀ (hm x)).mpr (Filter.Eventually.of_forall fun U hU => (hF T U hU).symm)
  rw [lintegral_congr_ae hc, lintegral_const, Measure.restrict_apply_univ]
  congr 1
  change boltzmann p {U | (A.explore T n).Same (A.explore U n)} =
    ENNReal.ofReal (boltzmannWeight p (A.explore T n))
  simpa only [hT] using (proposition3_finite hR A T n).1

/-- The finite history classes cover almost every triangulation under the Boltzmann law. -/
theorem ae_mem_historyClasses (A : PeelingAlgorithm) (n p : ℕ) :
    ∀ᵐ T ∂boltzmann p, T ∈ ⋃ x : FiniteHistory A n p, historyClass x := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  let x : FiniteHistory A n p := Quotient.mk _ ⟨T, hT⟩
  exact Set.mem_iUnion.mpr ⟨x, Quotient.exact (Quotient.out_eq x)⟩

/-- Integrating a nonnegative function of the history gives its weighted sum over all finite
history classes. -/
theorem lintegral_histories (hR : ReachableRegions) (A : PeelingAlgorithm) (n p : ℕ)
    (F : Triangulation → ℝ≥0∞)
    (hF : ∀ T U, (A.explore T n).Same (A.explore U n) → F T = F U) :
    ∫⁻ T, F T ∂boltzmann p =
      ∑' x : FiniteHistory A n p, F (Quotient.out x).val *
        ENNReal.ofReal (boltzmannWeight p (A.explore (Quotient.out x).val n)) := by
  classical
  have he : (⋃ x : (Set.univ : Set (FiniteHistory A n p)), historyClass x.val) =
      ⋃ x : FiniteHistory A n p, historyClass x := by ext T; simp
  have h := lintegral_historyClasses hR A n p Set.univ F hF
  rw [he, Measure.restrict_eq_self_of_ae_mem (ae_mem_historyClasses A n p)] at h
  rw [h]
  exact (Equiv.Set.univ (FiniteHistory A n p)).tsum_eq
    (fun x => F (Quotient.out x).val *
        ENNReal.ofReal (boltzmannWeight p (A.explore (Quotient.out x).val n)))

end Proposition3Finite
end PlanarMapsGrowthFragmentations
