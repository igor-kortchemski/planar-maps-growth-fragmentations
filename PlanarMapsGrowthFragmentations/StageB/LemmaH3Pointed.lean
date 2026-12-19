/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusPointed
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Terminal
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Recursion

/-!
# Interior centers and the annular census

Marking an incident dart at an interior vertex gives an upper bound on the
number of eligible centers. Slitting that dart gives a rooted annulus
without changing the original graph distances.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open Amplification

/-- Bad interior vertices of a disk. -/
def badInterior (T : Triangulation) (r s : ℕ) : Set T.Vertex :=
  {x | x ∉ T.boundaryVertices ∧ (vertexBall T.graph x r).ncard ≤ s ^ 4}

/-- The count of bad interior centers, with value zero on infinite maps. -/
noncomputable def interiorCount (r s : ℕ) (T : Triangulation) : ℝ≥0∞ :=
  if Finite T.Dart then (badInterior T r s).ncard else 0

/-- The rooted annuli of inner perimeter one with a small ball about the inner root. -/
def badMonogonCensus (n p r s : ℕ) : Set (Annulus.census n 1 p) :=
  {a | let A := Quotient.out a.val
       (vertexBall A.graph (A.origin A.innerRoot) r).ncard ≤ s ^ 4}

/-- A pointing of a finite rooted disk by an incident dart at a bad center. -/
abbrev BadPointing (n p r s : ℕ) :=
  Σ q : triangulations n p, {d : (Quotient.out q.val).Dart //
    (Quotient.out q.val).origin d ∈ badInterior (Quotient.out q.val) r s}

noncomputable instance (n p r s : ℕ) (q : triangulations n p) :
    Fintype {d : (Quotient.out q.val).Dart //
      (Quotient.out q.val).origin d ∈ badInterior (Quotient.out q.val) r s} := by
  let : Finite (Quotient.out q.val).Dart := (Counting.out_spec q).1
  exact Fintype.ofFinite _

private noncomputable def pointing {n p r s : ℕ} (a : BadPointing n p r s) : PointedDisk :=
  ⟨Quotient.out a.1.val, (Counting.out_spec a.1).1, a.2.val, a.2.property.1⟩

private theorem pointing_small {n p r s : ℕ} (a : BadPointing n p r s) :
    let P := pointing a
    (vertexBall P.toAnnulus.graph (P.toAnnulus.origin P.toAnnulus.innerRoot) r).ncard ≤ s ^ 4 := by
  let P := pointing a
  change (vertexBall P.toAnnulus.graph (P.toAnnulus.origin P.toAnnulus.innerRoot) r).ncard ≤ _
  rw [← P.capVertices_innerRoot]
  exact (ballCard_graphIso P.capGraph (P.disk.origin P.mark) r).le.trans a.2.property.2

private noncomputable def pointingRecord {n p r s : ℕ} (a : BadPointing (n + 1) p r s) :
    badMonogonCensus n p r s := by
  let P := pointing a
  let A := P.toAnnulus
  obtain ⟨hi, hp, hn⟩ := P.toAnnulus_size
  have hnv : P.disk.innerVertices = n + 1 := (Counting.out_spec a.1).2.2
  have hv : A.volume = n := Nat.add_right_cancel (hn.trans hnv)
  let q : Annulus.census n 1 p :=
    ⟨Quotient.mk _ A, ⟨A, ⟨hv, hi, hp.trans (Counting.out_spec a.1).2.1⟩, rfl⟩⟩
  let B := Quotient.out q.val
  refine ⟨q, ?_⟩
  obtain ⟨e, he⟩ := (show A.Iso B from Quotient.exact (Quotient.out_eq q.val).symm)
  change (vertexBall B.graph (B.origin B.innerRoot) r).ncard ≤ _
  rw [← he, ← e.vertices_origin]
  exact (ballCard_graphIso (graphIso_of_mapIso e) (A.origin A.innerRoot) r).le.trans
    (pointing_small a)

private theorem automorphism_dart {T : RootedMap} (e : Counting.MapIso T T) (d : T.Dart) :
    e.darts d = d := by
  refine PeelingD2.dart_induction (P := fun x => e.darts x = x) e.root ?_ ?_ d
  · intro x hx
    rw [e.edge, hx]
  · intro x hx
    rw [e.face, hx]

/-- At fixed volume the cap map injects bad pointings into the annular census. -/
theorem badPointing_card_le (n p r s : ℕ) :
    Nat.card (BadPointing (n + 1) p r s) ≤ (badMonogonCensus n p r s).ncard := by
  let : Finite ↑(Annulus.census n 1 p) := Annulus.census_finite _ _ _
  apply Nat.card_le_card_of_injective pointingRecord
  intro a b hab
  have heq := congrArg (fun x : badMonogonCensus n p r s => x.val.val) hab
  change Quotient.mk Annulus.isoSetoid (pointing a).toAnnulus =
    Quotient.mk Annulus.isoSetoid (pointing b).toAnnulus at heq
  have he : (pointing a).toAnnulus.Iso (pointing b).toAnnulus := Quotient.exact heq
  obtain ⟨e, he⟩ := PointedDisk.iso_of_toAnnulus_iso he
  have hq : a.1 = b.1 := by
    have hIso : (Quotient.out a.1.val).Iso (Quotient.out b.1.val) :=
      ⟨e.darts, e.root, fun _ => ⟨e.edge _, e.vertex _⟩⟩
    exact Subtype.ext ((Quotient.out_eq a.1.val).symm.trans
      ((Quotient.sound hIso).trans (Quotient.out_eq b.1.val)))
  rcases a with ⟨a, d⟩
  rcases b with ⟨b, f⟩
  change a = b at hq
  subst b
  have hauto : e.darts d.val = d.val := automorphism_dart e d.val
  change e.darts d.val = f.val at he
  exact congrArg (Sigma.mk a) (Subtype.ext (hauto.symm.trans he))

/-- No disk of zero inner volume has a bad interior pointing. -/
theorem badPointing_zero (p r s : ℕ) : IsEmpty (BadPointing 0 p r s) := by
  refine ⟨fun a => ?_⟩
  have h := (pointing a).toAnnulus_size.2.2
  have hz : (pointing a).disk.innerVertices = 0 := (Counting.out_spec a.1).2.2
  rw [hz] at h
  omega

/-- At a given disk, counting all qualifying incident darts bounds the count of
qualifying vertices. -/
theorem interiorCount_le_darts (T : Triangulation) [Finite T.Dart] (r s : ℕ) :
    interiorCount r s T ≤
      ({d : T.Dart | T.origin d ∈ badInterior T r s}.ncard : ℝ≥0∞) := by
  rw [interiorCount, ite_eq_left (show Finite T.Dart from inferInstance)]
  have he : T.origin '' {d : T.Dart | T.origin d ∈ badInterior T r s} = badInterior T r s := by
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hx
      obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      exact ⟨d, hx, rfl⟩
  have hh := Set.ncard_image_le (s := {d : T.Dart | T.origin d ∈ badInterior T r s})
    (f := T.origin)
  rw [he] at hh
  exact_mod_cast hh

private theorem badInterior_map {T U : Triangulation}
    (e : Counting.MapIso T.toRootedMap U.toRootedMap) (r s : ℕ) :
    e.vertices '' badInterior T r s = badInterior U r s := by
  ext y
  obtain ⟨x, rfl⟩ := e.vertices.surjective y
  have hboundary : x ∈ T.boundaryVertices ↔ e.vertices x ∈ U.boundaryVertices := by
    change (∃ d : T.Dart, T.origin d = x ∧ T.leftFace d = T.externalFace) ↔
      (∃ d : U.Dart, U.origin d = e.vertices x ∧ U.leftFace d = U.externalFace)
    apply e.darts.exists_congr
    intro d
    rw [← e.vertices_origin, e.vertices.apply_eq_iff_eq, e.external_iff]
  have hball := ballCard_graphIso (graphIso_of_mapIso e) x r
  constructor
  · rintro ⟨z, hz, he⟩
    have hzx : z = x := e.vertices.injective he
    rw [hzx] at hz
    exact ⟨fun ht => hz.1 (hboundary.mpr ht), hball.le.trans hz.2⟩
  · intro hx
    exact ⟨x, ⟨fun ht => hx.1 (hboundary.mp ht), hball.ge.trans hx.2⟩, rfl⟩

theorem interiorCount_iso {T U : Triangulation} (h : T.Iso U) (r s : ℕ) :
    interiorCount r s T = interiorCount r s U := by
  obtain ⟨e⟩ := Counting.iso_mapIso h
  have hfin : Finite T.Dart ↔ Finite U.Dart := ⟨fun _ => Finite.of_equiv _ e.darts,
    fun _ => Finite.of_equiv _ e.darts.symm⟩
  have hcard : (badInterior T r s).ncard = (badInterior U r s).ncard := by
    rw [← badInterior_map e r s, Set.ncard_image_of_injective _ e.vertices.injective]
  simp [interiorCount, hfin, hcard]

private theorem sum_interiorCount_le (n p r s : ℕ) :
    (∑' q : triangulations n p, interiorCount r s (Quotient.out q.val)) ≤
      (Nat.card (BadPointing n p r s) : ℝ≥0∞) := by
  rw [tsum_fintype, Nat.card_sigma, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro q _
  let : Finite (Quotient.out q.val).Dart := (Counting.out_spec q).1
  exact interiorCount_le_darts (Quotient.out q.val) r s

/-- The expected number of bad interior centers is at most the scaled weight of
the corresponding annular small-ball census. -/
theorem lintegral_interiorCount_le_annular (p r s : ℕ) (hp : 1 ≤ p) :
    (∫⁻ T, interiorCount r s T ∂boltzmann p) ≤
      ENNReal.ofReal (criticalWeight / Z p) *
        ∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badMonogonCensus n p r s).ncard := by
  rw [BoltzmannProbability.lintegral_boltzmann p (fun _ _ h => interiorCount_iso h r s)]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (criticalWeight ^ n / Z p) *
        (Nat.card (BadPointing n p r s) : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact mul_right_mono (sum_interiorCount_le n p r s)
    _ ≤ _ := by
      let : IsEmpty (BadPointing 0 p r s) := badPointing_zero p r s
      have hzero : Nat.card (BadPointing 0 p r s) = 0 := Nat.card_of_isEmpty
      rw [tsum_eq_zero_add' ENNReal.summable, hzero]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
      have hz := K1Weights.Z_pos partitionFunction hp
      have hfactor : criticalWeight ^ (n + 1) / Z p =
          (criticalWeight / Z p) * criticalWeight ^ n := by rw [pow_succ]; ring
      rw [hfactor, ENNReal.ofReal_mul (div_nonneg hw hz.le), mul_assoc]
      gcongr
      exact_mod_cast badPointing_card_le n p r s

/-- The cylinder bound controls the unconditioned mass of bad interior pointings
at the disk volume scale. This estimate carries no small-ball decay factor. -/
theorem lintegral_interiorCount_le_volume :
    ∃ K : ℝ, 0 < K ∧ ∀ p r s : ℕ, 1 ≤ p →
      (∫⁻ T, interiorCount r s T ∂boltzmann p) ≤ ENNReal.ofReal (K * (p : ℝ) ^ 2) := by
  obtain ⟨K, hK, hpart⟩ := Annulus.partition_le
  have hc : 0 < C 1 := K1Weights.C_pos (by decide)
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  refine ⟨criticalWeight * K * C 1, by positivity, fun p r s hp => ?_⟩
  have hz : 0 < Z p := K1Weights.Z_pos partitionFunction hp
  refine (lintegral_interiorCount_le_annular p r s hp).trans ?_
  have hmass : (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badMonogonCensus n p r s).ncard)
      ≤ ENNReal.ofReal (Annulus.partition 1 p) := by
    unfold Annulus.partition
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (Annulus.partition_summable (by decide) hp)]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [ENNReal.ofReal_mul (pow_nonneg hw.le n), ENNReal.ofReal_natCast]
    have hcard : (badMonogonCensus n p r s).ncard ≤ (Annulus.census n 1 p).ncard := by
      let : Finite ↑(Annulus.census n 1 p) := Annulus.census_finite _ _ _
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    gcongr
  calc
    _ ≤ ENNReal.ofReal (criticalWeight / Z p) * ENNReal.ofReal (Annulus.partition 1 p) := by
      gcongr
    _ ≤ ENNReal.ofReal (criticalWeight / Z p) *
        ENNReal.ofReal (K * C 1 * (p : ℝ) ^ 2 * Z p) := by
      gcongr
      exact hpart 1 p (by decide) hp
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hw.le hz.le)]
      congr 1
      field_simp

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
