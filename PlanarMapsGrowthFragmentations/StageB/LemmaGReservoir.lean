/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGFillings
public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulFilling

/-!
# Summing the local volume bound over the terminal histories of the reservoir policy
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingD2 WithHoles Counting StatefulPeeling

/-- A common local bound on countably many disjoint history classes gives the same bound on
the union of those histories. -/
theorem measure_le_of_classes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S D : Set X} {ι : Type*} [Countable ι] (C : ι → Set X) (K : ℝ≥0∞)
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hm : ∀ i, NullMeasurableSet (C i) μ)
    (hC : ∀ i, C i ⊆ S) (hD : D ⊆ ⋃ i, C i)
    (h : ∀ i, μ (D ∩ C i) ≤ μ (C i) * K) : μ D ≤ μ S * K := by
  have he : D = ⋃ i, D ∩ C i := by
    rw [← Set.inter_iUnion]
    exact (Set.inter_eq_left.mpr hD).symm
  calc
    μ D = μ (⋃ i, D ∩ C i) := congrArg μ he
    _ ≤ ∑' i, μ (D ∩ C i) := measure_iUnion_le _
    _ ≤ ∑' i, μ (C i) * K := ENNReal.tsum_le_tsum h
    _ = μ (⋃ i, C i) * K := by
      rw [ENNReal.tsum_mul_right, measure_iUnion₀ (fun i j hne => (hd hne).aedisjoint) hm]
    _ ≤ _ := by gcongr; exact iUnion_subset hC

/-- A finite census index includes the number of inner vertices and the rooted class. -/
abbrev PolygonIndex (p : ℕ) := Σ n : ℕ, triangulations n p

instance (p : ℕ) : Countable (PolygonIndex p) := by
  let (n : ℕ) : Finite (triangulations n p) := (Enumeration.finite_triangulations n p).to_subtype
  infer_instance

/-- The selected representative for the census index. -/
noncomputable def polygonRep {p : ℕ} (u : PolygonIndex p) : Triangulation := Quotient.out u.2.val

/-- The representative is a finite polygon of the indicated perimeter. -/
theorem polygonRep_spec {p : ℕ} (u : PolygonIndex p) :
    Finite (polygonRep u).Dart ∧ (polygonRep u).perimeter = p :=
  ⟨(out_spec u.2).1, (out_spec u.2).2.1⟩

/-- Every finite polygon has a census representative in its rooted isomorphism class. -/
theorem exists_polygonRep {p : ℕ} (T : Triangulation) (hf : Finite T.Dart) (hp : T.perimeter = p) :
    ∃ u : PolygonIndex p, (polygonRep u).Iso T := by
  let i : triangulations T.innerVertices p :=
    ⟨Quotient.mk _ T, (mk_mem_triangulations_iff T _ _).mpr ⟨hf, hp, rfl⟩⟩
  exact ⟨⟨_, i⟩, Quotient.exact (Quotient.out_eq i.val)⟩

private def reservoirClass {p i R s : ℕ} {c : ℝ} (E : LemmaF.ReservoirExploration p i R s c)
    (W : Triangulation) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ E.policy.SameHistory W T (E.terminalTime W)}

private theorem reservoirClass_change {p i R s : ℕ} {c : ℝ}
    (E : LemmaF.ReservoirExploration p i R s c) {T W : Triangulation} [Finite W.Dart]
    (hp : W.perimeter = p) (h : T ∈ reservoirClass E W) :
    reservoirClass E W = reservoirClass E T ∧ (W ∈ E.failure ↔ T ∈ E.failure) := by
  obtain ⟨hτ, hidx⟩ := E.terminal_agrees h.1 hp h.2.1 h.2.2
  refine ⟨?_, ?_⟩
  · ext U
    change (_ ∧ _ ∧ E.policy.SameHistory W U (E.terminalTime W)) ↔
      (_ ∧ _ ∧ E.policy.SameHistory T U (E.terminalTime T))
    rw [hτ]
    apply and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro hh j hj
    · have hW := valid_of_reachable (E.policy.run_reachable W j)
      have hT := valid_of_reachable (E.policy.run_reachable T j)
      exact same_trans hT (same_symm hW hT (h.2.2 j hj)) (hh j hj)
    · exact same_trans (valid_of_reachable (E.policy.run_reachable W j)) (h.2.2 j hj) (hh j hj)
  · change (E.reservoir _ _).isSome = true ↔ (E.reservoir _ _).isSome = true
    rw [hidx]

private theorem reservoirClass_bound {p i R s : ℕ} {c : ℝ}
    (E : LemmaF.ReservoirExploration p i R s c) (hi : i < p) {W : Triangulation}
    [Finite W.Dart] (hp : W.perimeter = p) (hW : W ∈ E.failure)
    (k : ℕ) (K : ℝ≥0∞) (hK : ∀ q a : ℕ, c * (s : ℝ) ^ 2 ≤ q →
      boltzmann q (Lemma24.exactVolume a q) ≤ K) :
    boltzmann p ((E.failure ∩ Lemma24.exactVolume k p) ∩ reservoirClass E W) ≤
      boltzmann p (reservoirClass E W) * K := by
  classical
  let n := E.terminalTime W
  let H := (E.policy.run W n).1
  let S := reservoirClass E W
  let J (T : Triangulation) := (E.policy.run T n).1
  have hsteps := (E.stopped W inferInstance hp).2
  have hid : i < W.boundary.length := by simpa [length_boundary, hp] using hi
  have hcert := E.certifies W inferInstance hp W.boundary[i] (List.getElem?_eq_getElem hid)
  have hW' : (E.reservoir (E.policy.run W n).2 (H.holes.map List.length)).isSome := hW
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hW'
  change (match E.reservoir (E.policy.run W n).2 (H.holes.map List.length) with
    | none => _
    | some j => ∃ C : List W.Dart, H.holes[j]? = some C ∧ c * (s : ℝ) ^ 2 ≤ C.length) at hcert
  rw [hj] at hcert
  obtain ⟨C, hC, hq⟩ := hcert
  obtain ⟨hj', he⟩ := List.getElem?_eq_some_iff.mp hC
  let idx : Fin H.holes.length := ⟨j, hj'⟩
  have hidx : c * (s : ℝ) ^ 2 ≤ H.holes[idx].length := by simpa [idx, he] using hq
  have hJ (T : Triangulation) (hT : T ∈ S) : (J T).Reachable ∧ H.Same (J T) :=
    ⟨E.policy.run_reachable T n, hT.2.2 n le_rfl⟩
  have hprod (B : ℕ → Set Triangulation) (hB : ∀ j, MeasurableSet (B j)) :
      boltzmann p {T ∈ S | ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} =
        boltzmann p S * ∏ j : Fin H.holes.length, boltzmann H.holes[j].length (B j) := by
    have hae := BoltzmannProbability.ae_finite_perimeter p
    have heS : S =ᵐ[boltzmann p] {T | E.policy.SameHistory W T n} :=
      hae.mono fun _ h => propext (by simp [S, reservoirClass, n, h.1, h.2])
    have heB : {T ∈ S | ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} =ᵐ[
        boltzmann p] {T | E.policy.SameHistory W T n ∧
          ∀ j C, (J T).holes[j]? = some C → ∃ U ∈ B j, T.IsFilling C U} :=
      heS.mono fun T h => by
        change (T ∈ S) = E.policy.SameHistory W T n at h
        change (_ ∧ _) = (_ ∧ _)
        rw [h]
    rw [measure_congr heB, measure_congr heS]
    simpa only [hp, Set.mem_ofPred_eq, J, H] using
      E.policy.boltzmann_fillings_on_history W n hsteps B hB
  have hlocal := exact_volume_with_designated_filling_le (E.policy.run_reachable W n)
    (boltzmann p) S J hJ hprod idx univ MeasurableSet.univ k K
    (fun a => by rw [inter_univ]; exact hK _ a hidx)
  refine (measure_mono ?_).trans hlocal
  rintro T ⟨⟨_, hT⟩, hTS⟩
  let : Finite T.Dart := hT.1
  have hs := (hJ T hTS).2
  have ht : idx.val < (J T).holes.length := (same_hole_count hs) ▸ idx.isLt
  let q := (J T).holes[idx.val]
  have hmem : q ∈ (J T).holes := List.getElem_mem ht
  obtain ⟨U, hU, _⟩ := exists_filling_unique reachableRegions (hJ T hTS).1 hmem
  exact ⟨hTS, hT.1, hT.2.2, q, U, List.getElem?_eq_getElem ht, mem_univ _, hU⟩

/-- On F's failure event, imposing any exact inner volume costs an additional factor (s^{-4}). -/
theorem reservoir_failure_exact_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p i R s : ℕ}, 1 ≤ s → i < p →
      ∀ (E : LemmaF.ReservoirExploration p i R s c) (k : ℕ),
        boltzmann p (E.failure ∩ Lemma24.exactVolume k p) ≤
          boltzmann p E.failure * ENNReal.ofReal (K / (s : ℝ) ^ 4) := by
  obtain ⟨K, hK, h⟩ := reservoir_exact_volume hc
  refine ⟨K, hK, fun {p i R s} hs hi E k => ?_⟩
  let A := {u : PolygonIndex p // polygonRep u ∈ E.failure}
  let f (u : A) := reservoirClass E (polygonRep u.val)
  let I := Set.range f
  let D := E.failure ∩ Lemma24.exactVolume k p
  let : Countable I := (Set.countable_range f).to_subtype
  refine measure_le_of_classes (fun x : I => x.val) (ENNReal.ofReal (K / (s : ℝ) ^ 4))
    ?_ ?_ ?_ ?_ ?_
  · intro x y hxy
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    rw [← ha, ← hb]
    apply Set.disjoint_left.mpr
    intro T hTa hTb
    let : Finite (polygonRep a.val).Dart := (polygonRep_spec a.val).1
    let : Finite (polygonRep b.val).Dart := (polygonRep_spec b.val).1
    exact hxy (Subtype.ext (ha.symm.trans ((reservoirClass_change E (polygonRep_spec a.val).2
      hTa).1.trans (((reservoirClass_change E (polygonRep_spec b.val).2 hTb).1).symm.trans hb))))
  · rintro ⟨_, ⟨a, rfl⟩⟩
    let W := polygonRep a.val
    let : Finite W.Dart := (polygonRep_spec a.val).1
    have hsteps := (E.stopped W inferInstance (polygonRep_spec a.val).2).2
    change NullMeasurableSet (reservoirClass E W) (boltzmann p)
    have he : reservoirClass E W = {T | Finite T.Dart ∧ T.perimeter = p} ∩
        {T | E.policy.SameHistory W T (E.terminalTime W)} := by
      ext T
      simp [reservoirClass, and_assoc]
    rw [he]
    exact (BoltzmannProbability.measurableSet_finite_perimeter p).nullMeasurableSet.inter
      (E.policy.nullMeasurableSet_sameHistory W (E.terminalTime W) p hsteps)
  · rintro ⟨_, ⟨a, rfl⟩⟩ T hT
    let : Finite (polygonRep a.val).Dart := (polygonRep_spec a.val).1
    exact (reservoirClass_change E (polygonRep_spec a.val).2 hT).2.mp a.property
  · rintro T ⟨hT, hfin, hp, _⟩
    obtain ⟨u, huiso⟩ := exists_polygonRep T hfin hp
    obtain ⟨e⟩ := iso_mapIso huiso
    let : Finite (polygonRep u).Dart := (polygonRep_spec u).1
    have hclass : T ∈ reservoirClass E (polygonRep u) :=
      ⟨hfin, hp, fun j _ => ⟨e.darts, (Lemma25Node.stateful_run_iso E.policy e j).1⟩⟩
    have hf := (reservoirClass_change E (polygonRep_spec u).2 hclass).2.mpr hT
    let a : A := ⟨u, hf⟩
    exact mem_iUnion.mpr ⟨⟨f a, mem_range_self a⟩, hclass⟩
  · rintro ⟨_, ⟨a, rfl⟩⟩
    let : Finite (polygonRep a.val).Dart := (polygonRep_spec a.val).1
    exact reservoirClass_bound E hi (polygonRep_spec a.val).2 a.property k _
      (fun q a hq => h s q a hs hq)

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
