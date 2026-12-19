/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3FillingCode
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Pointed
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3StoppedCylinders
public import PlanarMapsGrowthFragmentations.Layers.Algorithm

/-!
# The annular mass of the no-contact case

Group the annular census by the stopped histories of the coned disks.
The completion record bounds each class, and the UIPT root-volume estimate
bounds the sum of these classes.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26

open Annulus PeelingD2 WithHoles Amplification

/-- Bad annuli whose outer boundary stays beyond the exploration radius. -/
def noContactCensus (n p R s : ℕ) : Set (Annulus.census n 1 p) :=
  {a | a ∈ badMonogonCensus n p R s ∧
    let A := Quotient.out a.val
    ∀ x ∈ A.boundaryVertices, R / 3 < A.graph.dist (A.origin A.innerRoot) x}

private theorem layerHistory_reachable {B : PeelingAlgorithm} (hB : B.IsLayers)
    (r : ℕ) (T : Triangulation) : (B.exploreAt T (B.theta r T)).Reachable := by
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB T r
  rw [hk]
  exact explore_reachable B T k

private theorem layerCylinder_mem_self {B : PeelingAlgorithm} (hB : B.IsLayers)
    (r : ℕ) (T : Triangulation) : T ∈ layerCylinder B r T := by
  obtain ⟨k, hk, _, _⟩ := ballState_theta reachableRegions hB T r
  exact ⟨by rw [hk]; exact WithTop.coe_ne_top, same_refl _⟩

private theorem layerHistory_same {B : PeelingAlgorithm} (hB : B.IsLayers)
    (r : ℕ) {T U : Triangulation} (he : layerCylinder B r T = layerCylinder B r U) :
    (B.exploreAt T (B.theta r T)).Same (B.exploreAt U (B.theta r U)) := by
  have hh : U ∈ layerCylinder B r T := he.symm ▸ layerCylinder_mem_self hB r U
  exact hh.2

private theorem exists_record_of_same {A : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    {T : RootedMap} {J : WithHoles T} (he : J.Same H) {p : ℕ}
    (hrec : ∃ a : CompletionRecord p (fun i : Fin H.holes.length => (slot H rfl i).length),
      FitsRecord A H a) :
    ∃ a : CompletionRecord p (fun i : Fin J.holes.length => (slot J rfl i).length),
      FitsRecord A H a := by
  have reindex {m : ℕ} (hm : H.holes.length = m) (ℓ : Fin m → ℕ)
      (hℓ : ∀ i, ℓ i = (slot H hm i).length) :
      ∃ a : CompletionRecord p ℓ, FitsRecord A H a := by
    subst m
    have hh := funext hℓ
    subst ℓ
    exact hrec
  have hn := (same_hole_count he).symm
  obtain ⟨f, hf⟩ := he
  apply reindex hn
  intro i
  rw [slot_map hf rfl hn i, List.length_map]

private theorem noContactClass_mass {ι : Type*} (a : ι → Annulus)
    (hinj : Function.Injective (fun i => Quotient.mk Annulus.isoSetoid (a i)))
    {B : PeelingAlgorithm} (hB : B.IsLayers) (r p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ i, (a i).perimeter = p) (h₁ : ∀ i, (a i).innerPerimeter = 1)
    (hn : ∀ i x, x ∈ (a i).boundaryVertices →
      r < (a i).graph.dist ((a i).origin (a i).innerRoot) x)
    (A₀ : Annulus)
    (hc : ∀ i, layerCylinder B r A₀.coneDisk = layerCylinder B r (a i).coneDisk) :
    (∑' i, ENNReal.ofReal (1 / Z p) * vertexWeight (a i).volume) ≤
      ENNReal.ofReal (annularHistoryWeight p
        (B.exploreAt A₀.coneDisk (B.theta r A₀.coneDisk))) := by
  let T (i : ι) := (a i).coneDisk
  let H (i : ι) := B.exploreAt (T i) (B.theta r (T i))
  let J := B.exploreAt A₀.coneDisk (B.theta r A₀.coneDisk)
  let ℓ := fun i : Fin J.holes.length => (slot J rfl i).length
  have hj : J.Reachable := layerHistory_reachable hB r _
  have hh (i : ι) : (H i).Reachable := layerHistory_reachable hB r _
  have he (i : ι) : J.Same (H i) := layerHistory_same hB r (hc i)
  have wf (i : ι) : ∃ f : CompletionRecord p ℓ, FitsRecord (a i) (H i) f := by
    apply exists_record_of_same (he i)
    rw [← hper i]
    exact (a i).coneHistory_has_record B hB (h₁ i) (hn i)
  choose f hf using wf
  have hi : Function.Injective f := by
    intro i j heq
    apply hinj
    apply Quotient.sound
    obtain ⟨R, hR⟩ := reachableRegions (T i) (H i) (hh i)
    obtain ⟨S, hS⟩ := reachableRegions (T j) (H j) (hh j)
    have hsame : (H i).Same (H j) := same_trans (valid_of_reachable (hh i))
      (same_symm (valid_of_reachable hj) (valid_of_reachable (hh i)) (he i)) (he j)
    exact iso_of_same_record (valid_of_reachable (hh i)) (valid_of_reachable (hh j))
      hR hS hsame (hf i) (heq.symm ▸ hf j)
  let u := ENNReal.ofReal (1 / Z p) * vertexWeight J.innerVertices
  have hw (i : ι) :
      ENNReal.ofReal (1 / Z p) * vertexWeight (a i).volume ≤
        u * completionRecordWeight p ℓ (f i) := by
    obtain ⟨R, hR⟩ := reachableRegions (T i) (H i) (hh i)
    have hcount := same_innerVertices reachableRegions hj (hh i) (he i)
    rw [weight_eq_of_record hR (valid_of_reachable (hh i)) (hf i) (hper i), ← hcount, mul_assoc]
  have hpos (i : Fin J.holes.length) : 1 ≤ ℓ i :=
    List.length_pos_iff.mpr ((valid_of_reachable hj).nonempty _ (slot_mem J rfl i))
  refine (sum_le_completionWeight_of_injective p hp ℓ hpos u f hi _ hw).trans_eq ?_
  have hz := (K1Weights.Z_pos partitionFunction hp).le
  have hv : 0 ≤ criticalWeight ^ J.innerVertices := by unfold criticalWeight; positivity
  dsimp only [u, vertexWeight, annularHistoryWeight]
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hz),
    ← ENNReal.ofReal_mul (mul_nonneg (one_div_nonneg.mpr hz) hv)]
  congr 1
  change (1 / Z p) * criticalWeight ^ J.innerVertices * completionWeight p ℓ =
    (criticalWeight ^ J.innerVertices / Z p) * completionWeight p ℓ
  ring

/-- The expected weight of the no-contact part of the bad annular census
has the root-volume power decay, uniformly in the outer perimeter. -/
theorem noContactMass_le {μ : Measure Triangulation} (hμ : IsUIPT 1 μ)
    (h₂ : RootVolumeLowerTail μ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ p R s : ℕ, 1 ≤ p → 1 ≤ s → B₀ * (s : ℝ) ≤ R →
        ENNReal.ofReal (1 / Z p) *
          (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (noContactCensus n p R s).ncard) ≤
          ENNReal.ofReal (K * (p : ℝ) ^ 2 * ((s : ℝ) / R) ^ D) := by
  obtain ⟨B₀, hB₀, hbound⟩ := sum_cone_historyWeight_le h₂
  refine ⟨B₀, hB₀, fun D hD => ?_⟩
  obtain ⟨K, hK, hs⟩ := hbound D hD
  refine ⟨K, hK, fun p R s hp hs₁ hscale => ?_⟩
  let B := layersAlgorithm reachableRegions 0
  have hB := layersAlgorithm_isLayers reachableRegions 0
  let r := R / 3
  let X := Σ n : ℕ, noContactCensus n p R s
  let a (x : X) := Quotient.out x.2.val.val
  have hsize (x : X) := census_out x.2.val
  have hinj : Function.Injective (fun x => Quotient.mk Annulus.isoSetoid (a x)) := by
    rintro ⟨n, x⟩ ⟨n', y⟩ he
    have hh := he
    change Quotient.mk _ (Quotient.out x.val.val) =
      Quotient.mk _ (Quotient.out y.val.val) at hh
    rw [Quotient.out_eq, Quotient.out_eq] at hh
    have hvol := (Quotient.exact he : (a ⟨n, x⟩).Iso (a ⟨n', y⟩)).size.2.2
    have hn : n = n' := (hsize ⟨n, x⟩).1.symm.trans (hvol.trans (hsize ⟨n', y⟩).1)
    subst n'
    exact congrArg (Sigma.mk n) (Subtype.ext (Subtype.ext hh))
  let C (x : X) := layerCylinder B r (a x).coneDisk
  let Y := Set.range C
  have : Countable Y := (Set.countable_range C).to_subtype
  let b (y : Y) := a y.property.choose
  have hb (y : Y) : layerCylinder B r (b y).coneDisk = y.val := y.property.choose_spec
  let I := Set.rangeFactorization C
  let w (x : X) := ENNReal.ofReal (1 / Z p) * vertexWeight (a x).volume
  have hW : (∑' x : X, w x) =
      ENNReal.ofReal (1 / Z p) *
        ∑' n, ENNReal.ofReal (criticalWeight ^ n) * (noContactCensus n p R s).ncard := by
    rw [ENNReal.tsum_sigma' w, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    have : Fintype (noContactCensus n p R s) := Fintype.ofFinite _
    have hh (q : noContactCensus n p R s) :
        w ⟨n, q⟩ = ENNReal.ofReal (1 / Z p) * ENNReal.ofReal (criticalWeight ^ n) := by
      change ENNReal.ofReal (1 / Z p) * vertexWeight (a ⟨n, q⟩).volume = _
      rw [(hsize ⟨n, q⟩).1]
      rfl
    simp_rw [hh]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    change _ = ENNReal.ofReal (1 / Z p) * (ENNReal.ofReal (criticalWeight ^ n) *
      (Nat.card (noContactCensus n p R s) : ℝ≥0∞))
    ac_rfl
  have ha (x : X) :
      (vertexBall (a x).graph ((a x).origin (a x).innerRoot) r).ncard ≤ s ^ 4 := by
    have hh : (vertexBall (a x).graph ((a x).origin (a x).innerRoot) R).ncard ≤ s ^ 4 :=
      x.2.property.1
    have : Finite (a x).Vertex := Quotient.finite _
    exact (Set.ncard_le_ncard (fun _ hx => le_trans hx (Nat.div_le_self R 3))).trans hh
  rw [← hW, ← (Equiv.sigmaFiberEquiv I).tsum_eq, ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum (fun y => ?_)).trans
    (hs (ι := Y) hB b p R s hμ hp hs₁ hscale (fun y => (hsize y.property.choose).2.1)
      (fun y => y.property.choose.2.property.2) (fun y => ha y.property.choose)
      (fun y z he => Subtype.ext ((hb y).symm.trans (he.trans (hb z)))))
  change (∑' x : {x // I x = y}, w x.val) ≤ ENNReal.ofReal (annularHistoryWeight p
    (B.exploreAt (b y).coneDisk (B.theta r (b y).coneDisk)))
  exact noContactClass_mass (fun x : {x // I x = y} => a x.val)
    (hinj.comp Subtype.val_injective) hB r p hp (fun x => (hsize x.val).2.2)
    (fun x => (hsize x.val).2.1) (fun x => x.val.2.property.2) (b y)
    (fun x => (hb y).trans (congrArg Subtype.val x.property).symm)

end PlanarMapsGrowthFragmentations.StageB.Corollary26
