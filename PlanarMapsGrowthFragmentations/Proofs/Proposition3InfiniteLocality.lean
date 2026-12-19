/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteLimit
public import PlanarMapsGrowthFragmentations.Proofs.UIPTExists
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteFillingBall
public import PlanarMapsGrowthFragmentations.Peeling.Rigidity

/-!
# Passing finite-radius observations to the UIPT
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open UIPT UIPT.Transfer

private theorem finite_near (T : Triangulation) (r : ℕ) : Finite (near T.toRootedMap r) := by
  obtain ⟨V, hV, h⟩ := T.planar r
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
  let : Finite V.Dart := hV.1
  exact Finite.of_injective (fun d : near T.toRootedMap r => f.darts d.val)
    (fun d e he => Subtype.ext (f.bij.injOn d.property e.property he))

private abbrev BallCode (m : ℕ) := Fin m × (Fin m → Fin m) × (Fin m → Option (Fin m))

private noncomputable def encodeBall {r m : ℕ} {T : RootedMap}
    (e : near T r ≃ Fin m) : BallCode m :=
  ⟨e ⟨T.root, root_near T r⟩,
    fun i => e ⟨T.vertex (e.symm i).val, vertex_near (e.symm i).property⟩,
    fun i => if h : T.edge (e.symm i).val ∈ near T r
      then some (e ⟨T.edge (e.symm i).val, h⟩) else none⟩

private theorem agrees_of_code_eq {r m k : ℕ} {T V : RootedMap}
    (e : near T r ≃ Fin m) (g : near V r ≃ Fin k)
    (h : Sigma.mk (β := BallCode) m (encodeBall e) = ⟨k, encodeBall g⟩) :
    T.AgreeUpTo r V := by
  have he : m = k := congrArg Sigma.fst h
  subst k
  have hdata : encodeBall e = encodeBall g := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  let b := e.trans g.symm
  let f (d : T.Dart) : V.Dart := if hd : d ∈ near T r then (b ⟨d, hd⟩).val else V.root
  have hf {d : T.Dart} (hd : d ∈ near T r) : f d = (b ⟨d, hd⟩).val := dite_eq_left hd
  refine ⟨f, ⟨fun d hd => hf hd ▸ (b ⟨d, hd⟩).property, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd d' hd' hdd'
    rw [hf hd, hf hd'] at hdd'
    exact congrArg Subtype.val (b.injective (Subtype.ext hdd'))
  · intro d hd
    let x := b.symm ⟨d, hd⟩
    exact ⟨x.val, x.property, by rw [hf x.property, b.apply_symm_apply]⟩
  · rw [hf (root_near T r)]
    have hr := congrArg Prod.fst hdata
    change e ⟨T.root, root_near T r⟩ = g ⟨V.root, root_near V r⟩ at hr
    change (g.symm (e ⟨T.root, root_near T r⟩)).val = V.root
    rw [hr, g.symm_apply_apply]
  · intro d hd
    rw [hf hd, hf (vertex_near hd)]
    have hrot := congrFun (congrArg (fun c : BallCode m => c.2.1) hdata) (e ⟨d, hd⟩)
    simp only [encodeBall, Equiv.symm_apply_apply] at hrot
    change (g.symm (e ⟨T.vertex d, vertex_near hd⟩)).val =
      V.vertex (g.symm (e ⟨d, hd⟩)).val
    rw [hrot, g.symm_apply_apply]
  · intro d hd d' hd'
    rw [hf hd, hf hd']
    have hedge := congrFun (congrArg (fun c : BallCode m => c.2.2) hdata) (e ⟨d, hd⟩)
    simp only [encodeBall, Equiv.symm_apply_apply] at hedge
    have test (x : T.Dart) (hx : x ∈ near T r) :
        (if h : T.edge d ∈ near T r then some (e ⟨T.edge d, h⟩) else none) =
          some (e ⟨x, hx⟩) ↔ T.edge d = x := by
      split
      · exact ⟨fun h => congrArg Subtype.val (e.injective (Option.some.inj h)),
          fun h => congrArg (fun x => some (e x)) (Subtype.ext h)⟩
      · rename_i hn
        exact ⟨fun h => by contradiction, fun h => (hn (h.symm ▸ hx)).elim⟩
    have test' (x : V.Dart) (hx : x ∈ near V r) :
        (if h : V.edge (b ⟨d, hd⟩).val ∈ near V r then
          some (g ⟨V.edge (b ⟨d, hd⟩).val, h⟩) else none) =
          some (g ⟨x, hx⟩) ↔ V.edge (b ⟨d, hd⟩).val = x := by
      split
      · exact ⟨fun h => congrArg Subtype.val (g.injective (Option.some.inj h)),
          fun h => congrArg (fun x => some (g x)) (Subtype.ext h)⟩
      · rename_i hn
        exact ⟨fun h => by contradiction, fun h => (hn (h.symm ▸ hx)).elim⟩
    rw [← test d' hd', ← test' (b ⟨d', hd'⟩).val (b ⟨d', hd'⟩).property]
    change _ = some (e ⟨d', hd'⟩) ↔ _ = some (g (g.symm (e ⟨d', hd'⟩)))
    rw [g.apply_symm_apply, hedge]
    rfl

/-- The equivalence relation identifying equal rooted balls at radius `r`. -/
def allBallSetoid (r : ℕ) : Setoid Triangulation :=
  ⟨fun T V => T.toRootedMap.AgreeUpTo r V.toRootedMap,
    ⟨fun _ => (agreeUpTo_equivalence r).refl _, fun h => (agreeUpTo_equivalence r).symm h,
      fun h₁ h₂ => (agreeUpTo_equivalence r).trans h₁ h₂⟩⟩

instance countable_allBalls (r : ℕ) : Countable (Quotient (allBallSetoid r)) := by
  let code (b : Quotient (allBallSetoid r)) : Σ m, BallCode m :=
    let : Finite (near b.out.toRootedMap r) := finite_near b.out r
    let e := Finite.equivFin (near b.out.toRootedMap r)
    ⟨_, encodeBall e⟩
  apply Function.Injective.countable (f := code)
  intro b c h
  rw [← Quotient.out_eq b, ← Quotient.out_eq c]
  exact Quotient.sound (agrees_of_code_eq _ _ h)

/-- Each fixed-radius invariant set is measurable, by encoding finite balls on finite types. -/
theorem measurableSet_of_ball_invariant {S : Set Triangulation} (r : ℕ)
    (hinv : ∀ T V : Triangulation, T.toRootedMap.AgreeUpTo r V.toRootedMap →
      (T ∈ S ↔ V ∈ S)) : MeasurableSet S := by
  let Q := Quotient (allBallSetoid r)
  have he : S = ⋃ b : {b : Q // b.out ∈ S}, cylinder r b.val.out := by
    ext T
    simp only [mem_iUnion]
    constructor
    · intro h
      let b : Q := Quotient.mk _ T
      have hb : b.out.toRootedMap.AgreeUpTo r T.toRootedMap :=
        Quotient.exact (s := allBallSetoid r) (Quotient.out_eq b)
      exact ⟨⟨b, (hinv _ _ hb).mpr h⟩, hb⟩
    · rintro ⟨b, hb⟩
      exact (hinv _ _ hb).mp b.property
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    MeasurableSpace.measurableSet_generateFrom ⟨r, b.val.out, rfl⟩

/-- An observation that depends on a ball of a fixed radius passes to the UIPT limit.
The partition by finite polygon balls carries both the uniform measures and the UIPT. -/
theorem tendsto_uniformLaw_of_ball_invariant {p : ℕ} (hp : 1 ≤ p)
    {μ : Measure Triangulation} (hμ : IsUIPT p μ) {S : Set Triangulation}
    (r : ℕ)
    (hinv : ∀ T V : Triangulation, T.toRootedMap.AgreeUpTo r V.toRootedMap →
      (T ∈ S ↔ V ∈ S)) :
    Tendsto (fun m => uniformLaw m p S) atTop (𝓝 (μ S)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 1 + k := ⟨p - 1, by omega⟩
  let p := 1 + k
  let G (b : PolygonBall p r) := cylinder r b.out.val
  let D := ⋃ b, G b
  let W : Set (PolygonBall p r) := {b | b.out.val ∈ S}
  have hmG (b : PolygonBall p r) : MeasurableSet (G b) :=
    MeasurableSpace.measurableSet_generateFrom ⟨r, b.out.val, rfl⟩
  have hmD : MeasurableSet D := MeasurableSet.iUnion hmG
  have hdis : Pairwise (fun i j => Disjoint (G i) (G j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hi hj
    apply hij
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound ((agreeUpTo_equivalence r).trans hi ((agreeUpTo_equivalence r).symm hj))
  have hU (m : ℕ) : ∀ᵐ T ∂uniformLaw m p, T ∈ D := by
    rw [uniformLaw]
    apply Measure.ae_smul_measure
    let := (Enumeration.finite_triangulations m p).to_subtype
    rw [countingLaw, Measure.ae_sum_iff]
    intro t
    let V := Quotient.out t.val
    let Z : FinitePolygon p := ⟨V, (Counting.out_spec t).1, (Counting.out_spec t).2.1⟩
    let b : PolygonBall p r := Quotient.mk _ Z
    have hb : b.out.val.toRootedMap.AgreeUpTo r V.toRootedMap :=
      Quotient.exact (s := ballSetoid p r) (Quotient.out_eq b)
    exact (ae_dirac_iff hmD).2 (mem_iUnion.mpr ⟨b, hb⟩)
  obtain ⟨q, hq, hqconv⟩ := polygon_ball_limits k
  have hmass (b : PolygonBall p r) : μ (G b) = q r b :=
    tendsto_nhds_unique (hμ.2 r b.out.val) (hqconv r b)
  have hD : μ D = 1 := by
    rw [show D = ⋃ b, G b from rfl, measure_iUnion hdis hmG]
    simp_rw [hmass]
    exact hq r
  let : IsProbabilityMeasure μ := hμ.1
  have hμD : ∀ᵐ T ∂μ, T ∈ D := by
    have he := ae_eq_of_subset_of_measure_ge (subset_univ D) (by rw [measure_univ, hD])
      hmD.nullMeasurableSet (measure_ne_top μ univ)
    filter_upwards [he] with T ht
    exact ht.mpr (mem_univ _)
  have hsum (m : ℕ) : ∑' b, finiteBallMass m p r b ≤ 1 := by
    change (∑' b, uniformLaw m p (G b)) ≤ 1
    rw [← measure_iUnion hdis hmG]
    calc
      _ ≤ uniformLaw m p univ := measure_mono (subset_univ _)
      _ = ((triangulations m p).ncard : ℝ≥0∞)⁻¹ * (triangulations m p).ncard := by
        rw [uniformLaw, Measure.smul_apply, smul_eq_mul, BoltzmannProbability.countingLaw_univ]
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  have hsummation (ν : Measure Triangulation) (hνD : ∀ᵐ T ∂ν, T ∈ D) :
      ν S = ∑' b, W.indicator (fun c => ν (G c)) b := by
    have he : S =ᵐ[ν] ⋃ b : W, G b.val := by
      filter_upwards [hνD] with T hT
      apply propext
      constructor
      · intro hTS
        obtain ⟨b, hb⟩ := mem_iUnion.mp hT
        exact mem_iUnion.mpr ⟨⟨b, (hinv _ _ hb).mpr hTS⟩, hb⟩
      · intro hTS
        obtain ⟨b, hb⟩ := mem_iUnion.mp hTS
        exact (hinv _ _ hb).mp b.property
    rw [measure_congr he, measure_iUnion (fun _ _ h => hdis (fun hv => h (Subtype.ext hv)))
      (fun b => hmG b.val)]
    exact tsum_subtype W (fun b => ν (G b))
  have hlim := tendsto_tsum_indicator_of_tendsto
    (fun m => finiteBallMass m p r) (q r) hsum (hq r) (hqconv r) W
  have hqμ : q r = fun b : PolygonBall p r => μ (G b) := funext fun b => (hmass b).symm
  rw [hqμ] at hlim
  rw [← hsummation μ hμD] at hlim
  refine hlim.congr fun m => ?_
  exact (hsummation _ (hU m)).symm

/-- The geometric locality needed for the mixed filling events. -/
def MixedBallLocality : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)
    (j : Fin (A.explore T₀ n).holes.length) (ts : ℕ → Triangulation),
    (∀ i, Finite (ts i).Dart) →
    (∀ i : Fin (A.explore T₀ n).holes.length, i ≠ j →
      (ts i).perimeter = (A.explore T₀ n).holes[i].length) →
    ∀ B : Set Triangulation, B = univ ∨ B ∈ cylinders →
      ∃ r : ℕ, ∀ T V : Triangulation, T.toRootedMap.AgreeUpTo r V.toRootedMap →
        (T ∈ mixedEvent A T₀ n j ts B ↔ V ∈ mixedEvent A T₀ n j ts B)

/-- A finite-radius description of the mixed events supplies their measurability and convergence. -/
theorem mixedLocality_of_ballLocality (hR : PeelingD2.ReachableRegions) (h : MixedBallLocality) :
    MixedLocality := by
  intro A T₀ n j ts hts hper
  have hl := h A T₀ n j ts hts hper
  let E := mixedEvent A T₀ n j ts univ
  let f (T : Triangulation) := if T ∈ E then fillingAt A T₀ n T j else T₀
  have hm (B : Set Triangulation) (hB : B = univ ∨ B ∈ cylinders) :
      MeasurableSet (mixedEvent A T₀ n j ts B) := by
    obtain ⟨r, hr⟩ := hl B hB
    exact measurableSet_of_ball_invariant r hr
  have hE : MeasurableSet E := hm _ (Or.inl rfl)
  have he (B : Set Triangulation) (hB : MeasurableSet B) :
      f ⁻¹' B = mixedEvent A T₀ n j ts B ∪ (if T₀ ∈ B then Eᶜ else ∅) := by
    rw [mixedEvent_eq_inter A T₀ n hR j ts hB]
    ext T
    by_cases hT : T ∈ E
    · simp [f, hT, E]
    · by_cases h₀ : T₀ ∈ B <;> simp [f, hT, h₀, E]
  have hf : Measurable f := by
    apply measurable_generateFrom
    intro B hB
    rw [he B (MeasurableSpace.measurableSet_generateFrom hB)]
    exact (hm B (Or.inr hB)).union (by split <;> first | exact hE.compl | exact MeasurableSet.empty)
  refine ⟨?_, ?_⟩
  · intro B hB
    have hEq : mixedEvent A T₀ n j ts B = E ∩ f ⁻¹' B := by
      rw [mixedEvent_eq_inter A T₀ n hR j ts hB]
      ext T
      by_cases hT : T ∈ E <;> simp [f, hT, E]
    rw [hEq]
    exact hE.inter (hf hB)
  · intro μ hμ B hB
    obtain ⟨r, hr⟩ := hl B hB
    exact tendsto_uniformLaw_of_ball_invariant T₀.perimeter_pos hμ r hr

open PeelingD2 BoltzmannProbability WithHoles

/-- Two histories isomorphic at the same time have the same initial perimeter. -/
theorem perimeter_eq_of_same_explore (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T V : Triangulation} {n : ℕ} (h : (A.explore T n).Same (A.explore V n)) :
    T.perimeter = V.perimeter := by
  have hh := same_perimeters (explore_same_of_le hR A h 0 (Nat.zero_le n))
  simpa only [PeelingAlgorithm.explore, start, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, length_boundary] using hh

private theorem isoClass_eq_cylinder (T : Triangulation) [Finite T.Dart] :
    ∃ r, isoClass T = cylinder r T := by
  obtain ⟨r, hr⟩ := Counting.exists_full_radius T.toRootedMap
  refine ⟨r, Set.ext fun V => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨e⟩ := Counting.iso_mapIso h
    exact (e.agreeUpTo_right T.toRootedMap r).mp (Counting.agreeUpTo_self _ _)
  · intro h
    obtain ⟨e⟩ := Counting.mapIso_of_agreeUpTo hr h
    exact ⟨e.darts, e.root, fun d => ⟨e.edge d, e.vertex d⟩⟩

private theorem cylinder_invariant {B : Set Triangulation} (hB : B = univ ∨ B ∈ cylinders) :
    ∃ r : ℕ, ∀ T V : Triangulation, T.toRootedMap.AgreeUpTo r V.toRootedMap →
      (T ∈ B ↔ V ∈ B) := by
  rcases hB with rfl | ⟨r, U, rfl⟩
  · exact ⟨0, fun _ _ _ => Iff.rfl⟩
  · refine ⟨r, fun T V h => ?_⟩
    exact ⟨fun hT => (agreeUpTo_equivalence r).trans hT h,
      fun hV => (agreeUpTo_equivalence r).trans hV ((agreeUpTo_equivalence r).symm h)⟩

/-- A history and filling tests of bounded radii together depend on a finite-radius ball. -/
theorem fillingEvent_of_ball_invariant (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ : Triangulation) (n : ℕ) (D : ℕ → Set Triangulation)
    (hmeas : ∀ i, MeasurableSet (D i)) (r : ℕ → ℕ)
    (hr : ∀ i (T V : Triangulation), T.toRootedMap.AgreeUpTo (r i) V.toRootedMap →
      (T ∈ D i ↔ V ∈ D i)) :
    ∃ R : ℕ, ∀ T V : Triangulation, T.toRootedMap.AgreeUpTo R V.toRootedMap →
      (T ∈ fillingEvent A n (A.explore T₀ n) D ↔ V ∈ fillingEvent A n (A.explore T₀ n) D) := by
  let H := A.explore T₀ n
  let a := (Finset.univ : Finset (Fin H.holes.length)).sup (fun i => r i)
  let b := T₀.perimeter + 3 * n + 1
  let R := b + a + 1
  have transfer {T V : Triangulation} (f : BallIso R T.toRootedMap V.toRootedMap)
      (hT : T ∈ fillingEvent A n H D) : V ∈ fillingEvent A n H D := by
    let J := A.explore T n
    let K := A.explore V n
    have hp := (perimeter_eq_of_same_explore hR A hT.1).symm
    have hb : T.perimeter + 3 * n + 1 ≤ R := by rw [hp]; dsimp [R]; omega
    have hf : IsIso f.darts J K := isIso_explore_of_ballIso hR A f n hb
    have hJ := explore_reachable A T n
    have hK := explore_reachable A V n
    have hv := valid_of_reachable hJ
    have hv' := valid_of_reachable hK
    obtain ⟨P, hP⟩ := hR T J hJ
    obtain ⟨Q, hQ⟩ := hR V K hK
    refine ⟨same_trans (valid_of_reachable (explore_reachable A T₀ n)) hT.1 ⟨_, hf⟩, ?_⟩
    intro i c' hc'
    have hlen := same_hole_count (show J.Same K from ⟨_, hf⟩)
    have hiK := (List.getElem?_eq_some_iff.mp hc').choose
    have hiJ : i < J.holes.length := hlen.symm ▸ hiK
    let c := J.holes[i]
    have hc : J.holes[i]? = some c := List.getElem?_eq_getElem hiJ
    have hcmem : c ∈ J.holes := List.getElem_mem hiJ
    have hcnear (d : T.Dart) (hd : d ∈ c) : d ∈ near T.toRootedMap b := by
      have he := edge_near_succ (explore_sides_near A T n (hv.right_side _ hcmem _ hd))
      simpa only [T.edge_edge, hp, b] using he
    have hmap : c.map (across f.darts) = c.map f.darts := by
      apply List.map_congr_left
      intro d hd
      have hnear := explore_sides_near A T n (hv.right_side _ hcmem _ hd)
      rw [across, edge_map f (near_mono (by dsimp [R]; omega) (hcnear d hd))
        (near_mono (by rw [hp]; dsimp [R, b]; omega) hnear), V.edge_edge]
    have hcmap : c' = c.map f.darts := by
      have he := congrArg (fun l : List (List V.Dart) => l[i]?) hf.holes
      rw [hc', List.getElem?_map, hc, Option.map_some, hmap] at he
      exact Option.some.inj he
    subst c'
    have he := hP.encloses hv.external hcmem
    have he' := hQ.encloses hv'.external (List.mem_of_getElem? hc')
    obtain ⟨t, ht, hfill⟩ := he.exists_filling_of_isPlanar (he.isSubmap.isPlanar T.planar)
    obtain ⟨u, hu, hfill'⟩ := he'.exists_filling_of_isPlanar (he'.isSubmap.isPlanar V.planar)
    obtain ⟨t', ht', htfill⟩ := hT.2 i c hc
    have htD : t ∈ D i :=
      (mem_iff_of_measurableSet (hmeas i) (isFilling_unique htfill hfill)).mp ht'
    have hiH : i < H.holes.length := (same_hole_count hT.1).symm ▸ hiJ
    have hiR : r i ≤ a := Finset.le_sup (f := fun k : Fin H.holes.length => r k)
      (Finset.mem_univ ⟨i, hiH⟩)
    have htu : t.toRootedMap.AgreeUpTo (r i) u.toRootedMap := by
      rw [ht, hu]
      refine fillMap_agreeUpTo f he he' (b := b) ?_ (by dsimp [R]; omega) ?_
        (by dsimp [R]; omega)
      · intro d hd
        exact near_mono (by dsimp [R]; omega) (hcnear d hd)
      · rw [he.incl_root]
        exact hcnear _ (List.getElem_mem _)
    exact ⟨u, (hr i _ _ htu).mp htD, hfill'⟩
  refine ⟨R, fun T V hTV => ?_⟩
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr hTV
  exact ⟨transfer f, transfer f.symm⟩

/-- Finite histories with prescribed finite side fillings and a ball test in the marked
filling are determined by a ball about the ambient root. -/
theorem mixedBallLocality_of_reachableRegions (hR : ReachableRegions) : MixedBallLocality := by
  intro A T₀ n j ts hts _ B hB
  let H := A.explore T₀ n
  let D (i : ℕ) := if i = j.val then B else isoClass (ts i)
  have hcyl (i : ℕ) : D i = univ ∨ D i ∈ cylinders := by
    by_cases hi : i = j.val
    · simpa [D, hi] using hB
    · let := hts i
      obtain ⟨r, hr⟩ := isoClass_eq_cylinder (ts i)
      exact Or.inr ⟨r, ts i, by simpa [D, hi] using hr⟩
  have hmeas (i : ℕ) : MeasurableSet (D i) := by
    rcases hcyl i with h | h
    · rw [h]
      exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_generateFrom h
  choose r hr using fun i => cylinder_invariant (hcyl i)
  exact fillingEvent_of_ball_invariant hR A T₀ n D hmeas r hr

/-- The UIPT convergence of mixed events follows from the reachable-regions assumption. -/
theorem mixedLocality_of_reachableRegions (hR : ReachableRegions) : MixedLocality :=
  mixedLocality_of_ballLocality hR (mixedBallLocality_of_reachableRegions hR)

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
