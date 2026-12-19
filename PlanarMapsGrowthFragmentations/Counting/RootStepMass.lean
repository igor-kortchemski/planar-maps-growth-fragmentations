/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepCensus
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Summing the Boltzmann atoms of finite triangulations
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open Counting BoltzmannProbability Triangulation

/-- Finite census classes of a fixed perimeter, indexed by their volume. -/
abbrev Census (p : ℕ) := Σ n : ℕ, triangulations n p

instance censusCountable (p : ℕ) : Countable (Census p) := by
  let (n : ℕ) : Finite (triangulations n p) :=
    (Enumeration.finite_triangulations n p).to_subtype
  infer_instance

/-- A representative of a finite census class. -/
noncomputable def Census.rep {p : ℕ} (x : Census p) : Triangulation := Quotient.out x.2.val

theorem Census.spec {p : ℕ} (x : Census p) :
    Finite x.rep.Dart ∧ x.rep.perimeter = p ∧ x.rep.innerVertices = x.1 :=
  out_spec x.2

theorem Census.eq_of_iso {p : ℕ} {x y : Census p} (h : x.rep.Iso y.rep) : x = y := by
  obtain ⟨e⟩ := iso_mapIso h
  have hn := x.spec.2.2.symm.trans (e.innerVertices.trans y.spec.2.2)
  have he : x.2.val = y.2.val :=
    (Quotient.out_eq x.2.val).symm.trans ((Quotient.sound h).trans (Quotient.out_eq y.2.val))
  rcases x with ⟨n, x⟩
  rcases y with ⟨m, y⟩
  change n = m at hn
  subst m
  exact congrArg (Sigma.mk n) (Subtype.ext he)

/-- A finite triangulation determines a census class with an isomorphic representative. -/
theorem Census.exists_rep {p : ℕ} (T : Triangulation) (hf : Finite T.Dart) (hp : T.perimeter = p) :
    ∃ x : Census p, x.rep.Iso T := by
  let x : Census p := ⟨T.innerVertices, Quotient.mk _ T,
    (mk_mem_triangulations_iff T _ _).mpr ⟨hf, hp, rfl⟩⟩
  exact ⟨x, Quotient.exact (Quotient.out_eq x.2.val)⟩

/-- The Boltzmann weight of a finite census class of volume n. -/
noncomputable def atomWeight (p n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalWeight ^ n / Z p)

/-- A disjoint family of finite classes gives the sum of its individual Boltzmann weights. -/
theorem boltzmann_of_class_family {I : Type*} [Countable I]
    (p : ℕ) (S : Set Triangulation) (f : I → Triangulation)
    (hfin : ∀ i, Finite (f i).Dart) (hp : ∀ i, (f i).perimeter = p)
    (hinj : ∀ i j, (f i).Iso (f j) → i = j)
    (hS : ∀ T, Finite T.Dart → T.perimeter = p → (T ∈ S ↔ ∃ i, (f i).Iso T)) :
    boltzmann p S = ∑' i, atomWeight p (f i).innerVertices := by
  have ha : S =ᵐ[boltzmann p] ⋃ i, isoClass (f i) :=
    (ae_finite_perimeter p).mono fun T h => by
      simpa only [Set.mem_iUnion, isoClass, Set.mem_ofPred_eq] using propext (hS T h.1 h.2)
  rw [measure_congr ha, measure_iUnion ?_ (fun i => measurableSet_isoClass _ (hfin i))]
  · apply tsum_congr
    intro i
    rw [boltzmann_isoClass _ _ (hfin i), ite_eq_left (hp i)]
    rfl
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro T h₁ h₂
    exact hij (hinj i j (isoSetoid.iseqv.trans h₁ (isoSetoid.iseqv.symm h₂)))

/-- The Boltzmann mass of a measurable set is the sum over its finite census classes. -/
theorem boltzmann_census (p : ℕ) {B : Set Triangulation} (hB : MeasurableSet B) :
    boltzmann p B = ∑' x : {x : Census p // x.rep ∈ B}, atomWeight p x.val.1 := by
  have h := boltzmann_of_class_family p B (fun x : {x : Census p // x.rep ∈ B} => x.val.rep)
    (fun x => x.val.spec.1) (fun x => x.val.spec.2.1)
    (fun _ _ h => Subtype.ext (Census.eq_of_iso h)) (by
      intro T hfin hp
      constructor
      · intro hT
        obtain ⟨x, hx⟩ := Census.exists_rep T hfin hp
        exact ⟨⟨x, (mem_iff_of_measurableSet hB hx).mpr hT⟩, hx⟩
      · rintro ⟨x, hx⟩
        exact (mem_iff_of_measurableSet hB hx).mp x.property)
  simpa only [Census.spec] using h

/-- The insertion factor comes from the one additional inner vertex. -/
theorem grow_atom (q n : ℕ) (hq : 1 ≤ q) :
    atomWeight q (n + 1) = ENNReal.ofReal (bNew q) * atomWeight (q + 1) n := by
  have hZ := Z_pos partitionFunction hq
  have hZ' := Z_pos partitionFunction (p := q + 1) (by omega)
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  unfold atomWeight bNew
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp

/-- The split factor comes from the product of the two weights at additive volumes. -/
theorem split_atom (q j n₁ n₂ : ℕ) (hj : j < q) :
    atomWeight q (n₁ + n₂) =
      ENNReal.ofReal (bSplit q j) * atomWeight (j + 1) n₁ * atomWeight (q - j) n₂ := by
  have hZ := Z_pos partitionFunction (p := q) (by omega)
  have hZ₁ := Z_pos partitionFunction (p := j + 1) (by omega)
  have hZ₂ := Z_pos partitionFunction (p := q - j) (by omega)
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  unfold atomWeight bSplit
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_add]
  field_simp

end RootStep
end PlanarMapsGrowthFragmentations
