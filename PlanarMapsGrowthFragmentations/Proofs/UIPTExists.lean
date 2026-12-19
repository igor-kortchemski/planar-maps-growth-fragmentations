/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.UIPTUnique
public import PlanarMapsGrowthFragmentations.Uipt.Realization
public import PlanarMapsGrowthFragmentations.Uipt.ProjectiveLaw
public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.Uipt.Sphere
public import PlanarMapsGrowthFragmentations.Uipt.SphereBall
public import PlanarMapsGrowthFragmentations.Uipt.Discover
public import PlanarMapsGrowthFragmentations.Uipt.CountAsymptotics

/-!
# Transferring a coherent ball law to concrete triangulations
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations.UIPT

/-- Finite triangulations of the given polygon, with arbitrary concrete dart types. -/
def FinitePolygon (p : ℕ) := {T : Triangulation // Finite T.Dart ∧ T.perimeter = p}

/-- Two finite triangulations represent the same ball when they agree at the given radius. -/
def ballSetoid (p r : ℕ) : Setoid (FinitePolygon p) where
  r T U := T.val.toRootedMap.AgreeUpTo r U.val.toRootedMap
  iseqv :=
    ⟨fun _ => (agreeUpTo_equivalence r).refl _, fun h => (agreeUpTo_equivalence r).symm h,
      fun h₁ h₂ => (agreeUpTo_equivalence r).trans h₁ h₂⟩

/-- The possible balls of finite triangulations of a fixed polygon, up to rooted isomorphism. -/
abbrev PolygonBall (p r : ℕ) := Quotient (ballSetoid p r)

instance (p r : ℕ) : MeasurableSpace (PolygonBall p r) := ⊤

instance (p r : ℕ) : DiscreteMeasurableSpace (PolygonBall p r) := ⟨fun _ => trivial⟩

/-- Restriction of a ball to a smaller radius. -/
def restrictBall {p r s : ℕ} (h : s ≤ r) : PolygonBall p r → PolygonBall p s :=
  Quotient.map id (fun _ _ hTU => agreeUpTo_mono h hTU)

/-- The projective limit of the balls of finite triangulations of the polygon. -/
def BallPath (p : ℕ) :=
  {b : ∀ r, PolygonBall p r // ∀ r, restrictBall (Nat.le_succ r) (b (r + 1)) = b r}

instance (p : ℕ) : MeasurableSpace (BallPath p) :=
  MeasurableSpace.comap Subtype.val inferInstance

private theorem agrees_out {p r : ℕ} (T U : PolygonBall p r) (h : T = U) :
    T.out.val.toRootedMap.AgreeUpTo r U.out.val.toRootedMap :=
  Quotient.exact ((Quotient.out_eq T).trans (h.trans (Quotient.out_eq U).symm))

private theorem exists_realization {p : ℕ} (b : BallPath p) :
    ∃ U : Triangulation, U.perimeter = p ∧
      ∀ r, (b.val r).out.val.toRootedMap.AgreeUpTo r U.toRootedMap := by
  let T (i : ℕ) := (b.val (i + 1)).out.val
  have hp (i : ℕ) : (T i).perimeter = p := (b.val (i + 1)).out.property.2
  have hf (i : ℕ) : Finite (T i).Dart := (b.val (i + 1)).out.property.1
  have hc (i : ℕ) : (T i).toRootedMap.AgreeUpTo (i + 1) (T (i + 1)).toRootedMap := by
    apply Quotient.exact (s := ballSetoid p (i + 1))
    rw [Quotient.out_eq]
    exact ((congrArg (restrictBall (Nat.le_succ (i + 1)))
      (Quotient.out_eq (b.val (i + 2)))).trans (b.property (i + 1))).symm
  obtain ⟨U, hUp, hU⟩ := exists_triangulation_of_agree T hp hf hc
  refine ⟨U, hUp, fun r => (agreeUpTo_equivalence r).trans ?_ (hU r)⟩
  apply Quotient.exact (s := ballSetoid p r)
  rw [Quotient.out_eq]
  exact ((congrArg (restrictBall (Nat.le_succ r)) (Quotient.out_eq (b.val (r + 1)))).trans
    (b.property r)).symm

/-- A concrete planar triangulation representing a coherent ball sequence. -/
@[no_expose] noncomputable def realize {p : ℕ} (b : BallPath p) : Triangulation :=
  Classical.choose (exists_realization b)

/-- A coherent sequence's realization has the prescribed perimeter. -/
theorem realize_perimeter {p : ℕ} (b : BallPath p) : (realize b).perimeter = p :=
  (Classical.choose_spec (exists_realization b)).1

/-- The realization agrees with the prescribed ball at every radius. -/
theorem realize_agree {p : ℕ} (b : BallPath p) (r : ℕ) :
    (b.val r).out.val.toRootedMap.AgreeUpTo r (realize b).toRootedMap :=
  (Classical.choose_spec (exists_realization b)).2 r

private theorem eval_preimage_cylinder {p r : ℕ} (T : FinitePolygon p) :
    (realize (p := p)) ⁻¹' cylinder r T.val =
      (fun b : BallPath p => b.val r) ⁻¹' {Quotient.mk (ballSetoid p r) T} := by
  ext b
  change T.val.toRootedMap.AgreeUpTo r (realize b).toRootedMap ↔
    b.val r = Quotient.mk (ballSetoid p r) T
  have eqv := agreeUpTo_equivalence r
  constructor
  · intro h
    rw [← Quotient.out_eq (b.val r)]
    exact Quotient.sound (s := ballSetoid p r) (eqv.trans (realize_agree b r) (eqv.symm h))
  · intro h
    rw [← Quotient.out_eq (b.val r)] at h
    exact eqv.trans (eqv.symm (Quotient.exact (s := ballSetoid p r) h)) (realize_agree b r)

private theorem measurable_eval {p : ℕ} (r : ℕ) :
    Measurable (fun b : BallPath p => b.val r) :=
  (measurable_pi_apply r).comp measurable_subtype_coe

private theorem cylinder_eq {r : ℕ} {T U : Triangulation}
    (h : T.toRootedMap.AgreeUpTo r U.toRootedMap) : cylinder r T = cylinder r U := by
  have eqv := agreeUpTo_equivalence r
  ext X
  exact ⟨fun hTX => eqv.trans (eqv.symm h) hTX, eqv.trans h⟩

private theorem preimage_eq_empty {p r : ℕ} {T : Triangulation}
    (h : ¬ ∃ U : FinitePolygon p, T.toRootedMap.AgreeUpTo r U.val.toRootedMap) :
    (realize (p := p)) ⁻¹' cylinder r T = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun b hb => h ⟨(b.val r).out, ?_⟩
  have eqv := agreeUpTo_equivalence r
  exact eqv.trans hb (eqv.symm (realize_agree b r))

/-- The realization map is measurable for the coordinate σ-algebra and the local σ-algebra. -/
theorem measurable_realize (p : ℕ) : Measurable (realize (p := p)) := by
  apply measurable_generateFrom
  rintro S ⟨r, T, rfl⟩
  change MeasurableSet (realize (p := p) ⁻¹' cylinder r T)
  by_cases h : ∃ U : FinitePolygon p, T.toRootedMap.AgreeUpTo r U.val.toRootedMap
  · obtain ⟨U, hU⟩ := h
    rw [cylinder_eq hU, eval_preimage_cylinder U]
    exact (measurable_eval r) (measurableSet_singleton _)
  · rw [preimage_eq_empty h]
    exact MeasurableSet.empty

private theorem measurable_cylinder (r : ℕ) (T : Triangulation) :
    MeasurableSet (cylinder r T) :=
  MeasurableSpace.measurableSet_generateFrom ⟨r, T, rfl⟩

private theorem uniform_zero {p r : ℕ} {T : Triangulation}
    (h : ¬ ∃ U : FinitePolygon p, T.toRootedMap.AgreeUpTo r U.val.toRootedMap) (n : ℕ) :
    uniformLaw n p (cylinder r T) = 0 := by
  rw [uniformLaw, Measure.smul_apply, countingLaw, Measure.sum_apply _ (measurable_cylinder r T)]
  have he (t : triangulations n p) :
      Quotient.out t.val ∉ cylinder r T := by
    intro ht
    have hh := Counting.out_spec t
    exact h ⟨⟨Quotient.out t.val, hh.1, hh.2.1⟩, ht⟩
  simp [Measure.dirac_apply' _ (measurable_cylinder r T), he]

/-- A probability law on coherent balls gives a UIPT law when its coordinate masses are the
limits of the corresponding uniform cylinder probabilities. -/
theorem exists_uipt_of_ball_mass_limits (p : ℕ) (ν : Measure (BallPath p))
    (hν : IsProbabilityMeasure ν)
    (hlim : ∀ r (B : PolygonBall p r),
      Tendsto (fun n => uniformLaw n p (cylinder r B.out.val)) atTop
        (𝓝 (ν {b | b.val r = B}))) :
    ∃ μ, IsUIPT p μ := by
  have := hν
  let μ := ν.map realize
  refine ⟨μ, inferInstance, ?_⟩
  intro r T
  change Tendsto (fun n => uniformLaw n p (cylinder r T)) atTop (𝓝 (μ (cylinder r T)))
  rw [Measure.map_apply (measurable_realize p) (measurable_cylinder _ _)]
  by_cases h : ∃ U : FinitePolygon p, T.toRootedMap.AgreeUpTo r U.val.toRootedMap
  · obtain ⟨U, hU⟩ := h
    rw [cylinder_eq hU, eval_preimage_cylinder U]
    let B : PolygonBall p r := Quotient.mk (ballSetoid p r) U
    have hB : B.out.val.toRootedMap.AgreeUpTo r U.val.toRootedMap :=
      Quotient.exact (s := ballSetoid p r) (Quotient.out_eq B)
    change Tendsto (fun n => uniformLaw n p (cylinder r U.val)) atTop
      (𝓝 (ν {b | b.val r = B}))
    simpa only [cylinder_eq hB] using hlim r B
  · simp only [preimage_eq_empty h, measure_empty, uniform_zero h]
    exact tendsto_const_nhds

private noncomputable def censusBall (n p r : ℕ) (q : triangulations n p) : PolygonBall p r :=
  Quotient.mk _ ⟨Quotient.out q.val, (Counting.out_spec q).1, (Counting.out_spec q).2.1⟩

instance (p r : ℕ) : Countable (PolygonBall p r) := by
  have (n : ℕ) : Finite (triangulations n p) := Enumeration.finite_triangulations n p
  let f (z : Σ n, triangulations n p) := censusBall z.1 p r z.2
  apply Function.Surjective.countable (f := f)
  intro B
  let T := B.out
  let n := T.val.innerVertices
  let q : triangulations n p := ⟨Quotient.mk Triangulation.isoSetoid T.val,
    (Counting.mk_mem_triangulations_iff T.val n p).mpr ⟨T.property.1, T.property.2, rfl⟩⟩
  refine ⟨⟨n, q⟩, ?_⟩
  change censusBall n p r q = B
  rw [← Quotient.out_eq B]
  apply Quotient.sound (s := ballSetoid p r)
  have he : T.val.Iso (Quotient.out q.val) :=
    Quotient.exact (s := Triangulation.isoSetoid) (Quotient.out_eq q.val).symm
  obtain ⟨e⟩ := Counting.iso_mapIso he
  exact (agreeUpTo_equivalence r).symm
    ((e.agreeUpTo_right T.val.toRootedMap r).mp (Counting.agreeUpTo_self _ _))

/-- The probability assigned by the uniform law to a finite ball. -/
noncomputable def finiteBallMass (n p r : ℕ) (B : PolygonBall p r) : ℝ≥0∞ :=
  uniformLaw n p (cylinder r B.out.val)

private theorem finiteBallMass_eq (n p r : ℕ) (B : PolygonBall p r) :
    finiteBallMass n p r B = ((triangulations n p).ncard : ℝ≥0∞)⁻¹ *
      ∑' q : triangulations n p, if censusBall n p r q = B then 1 else 0 := by
  classical
  rw [finiteBallMass, uniformLaw, Measure.smul_apply, countingLaw,
    Measure.sum_apply _ (measurable_cylinder r B.out.val)]
  congr 1
  apply tsum_congr
  intro q
  rw [Measure.dirac_apply' _ (measurable_cylinder r B.out.val)]
  have he : Quotient.out q.val ∈ cylinder r B.out.val ↔ censusBall n p r q = B := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Quotient.out_eq B]
      exact Quotient.sound (s := ballSetoid p r) ((agreeUpTo_equivalence r).symm h)
    · rw [← Quotient.out_eq B] at h
      exact (agreeUpTo_equivalence r).symm (Quotient.exact (s := ballSetoid p r) h)
  simp [Set.indicator, he]

private theorem tsum_indicator_finiteBallMass (n p r : ℕ) (S : Set (PolygonBall p r)) :
    ∑' B, S.indicator (finiteBallMass n p r) B =
      ((triangulations n p).ncard : ℝ≥0∞)⁻¹ *
        ∑' q : triangulations n p, S.indicator (fun _ => 1) (censusBall n p r q) := by
  classical
  have he (B : PolygonBall p r) :
      S.indicator (finiteBallMass n p r) B =
        ((triangulations n p).ncard : ℝ≥0∞)⁻¹ *
          ∑' q : triangulations n p, S.indicator
            (fun B => if censusBall n p r q = B then 1 else 0) B := by
    by_cases h : B ∈ S
    · simp only [Set.indicator_of_mem h, finiteBallMass_eq]
    · simp only [Set.indicator_of_notMem h, tsum_zero, mul_zero]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  apply congrArg (fun x : ℝ≥0∞ => ((triangulations n p).ncard : ℝ≥0∞)⁻¹ * x)
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro q
  let B := censusBall n p r q
  refine (tsum_eq_single B ?_).trans ?_
  · intro a ha
    simp [B, Set.indicator, Ne.symm ha]
  · simp [B, Set.indicator]

private theorem tsum_finiteBallMass_le_one (n p r : ℕ) :
    ∑' B, finiteBallMass n p r B ≤ 1 := by
  have h := tsum_indicator_finiteBallMass n p r univ
  simp only [Set.indicator_univ] at h
  let := (Enumeration.finite_triangulations n p).fintype
  rw [h, tsum_fintype]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Set.fintypeCard_eq_ncard]
    using ENNReal.inv_mul_le_one ((triangulations n p).ncard : ℝ≥0∞)

private theorem finiteBallMass_consistent (n p r : ℕ) (b : PolygonBall p r) :
    finiteBallMass n p r b = ∑' c : PolygonBall p (r + 1),
      {c | restrictBall (Nat.le_succ r) c = b}.indicator (finiteBallMass n p (r + 1)) c := by
  classical
  rw [tsum_indicator_finiteBallMass, finiteBallMass_eq]
  apply congrArg (fun x : ℝ≥0∞ => ((triangulations n p).ncard : ℝ≥0∞)⁻¹ * x)
  apply tsum_congr
  intro t
  have ht : restrictBall (Nat.le_succ r) (censusBall n p (r + 1) t) = censusBall n p r t := rfl
  simp only [Set.indicator, Set.mem_ofPred_eq, ht]

/-- If the finite ball masses converge pointwise with total limiting mass one at each radius,
they define a UIPT law on concrete triangulations. -/
theorem exists_uipt_of_normalized_limits (p : ℕ) (q : ∀ r, PolygonBall p r → ℝ≥0∞)
    (hmass : ∀ r, ∑' b, q r b = 1)
    (hlim : ∀ r b, Tendsto (fun n => finiteBallMass n p r b) atTop (𝓝 (q r b))) :
    ∃ μ, IsUIPT p μ := by
  have hnonempty (r : ℕ) : Nonempty (PolygonBall p r) := by
    by_contra! h
    simpa [tsum_empty] using hmass r
  let parent (r : ℕ) : PolygonBall p (r + 1) → PolygonBall p r := restrictBall (Nat.le_succ r)
  have hc (r : ℕ) (b : PolygonBall p r) :
      q r b = ∑' c : PolygonBall p (r + 1), {c | parent r c = b}.indicator (q (r + 1)) c := by
    have h := tendsto_tsum_indicator_of_tendsto
      (fun n => finiteBallMass n p (r + 1)) (q (r + 1))
      (fun n => tsum_finiteBallMass_le_one n p (r + 1)) (hmass (r + 1)) (hlim (r + 1))
      {c | parent r c = b}
    exact tendsto_nhds_unique (hlim r b)
      (h.congr fun n => (finiteBallMass_consistent n p r b).symm)
  obtain ⟨ν, hν, hball⟩ := exists_measure_of_consistent parent q hmass hc
  apply exists_uipt_of_ball_mass_limits p ν hν
  intro r b
  have hh : ν {x : BallPath p | x.val r = b} = q r b := hball r b
  change Tendsto (fun n => finiteBallMass n p r b) atTop
    (𝓝 (ν {x : BallPath p | x.val r = b}))
  rw [hh]
  exact hlim r b


/-- Pointwise cylinder convergence and tightness on the discrete ball spaces imply existence of
the UIPT. Tightness states that each threshold below one is eventually attained by finitely many
balls at the given radius. -/
theorem exists_uipt_of_tight_ball_limits (p : ℕ) (q : ∀ r, PolygonBall p r → ℝ≥0∞)
    (hlim : ∀ r b, Tendsto (fun n => finiteBallMass n p r b) atTop (𝓝 (q r b)))
    (htight : ∀ r (a : ℝ≥0∞), a < 1 → ∃ S : Finset (PolygonBall p r),
      ∀ᶠ n in atTop, a ≤ ∑ b ∈ S, finiteBallMass n p r b) :
    ∃ μ, IsUIPT p μ := by
  refine exists_uipt_of_normalized_limits p q ?_ hlim
  intro r
  have hs (S : Finset (PolygonBall p r)) :
      Tendsto (fun n => ∑ b ∈ S, finiteBallMass n p r b) atTop (𝓝 (∑ b ∈ S, q r b)) :=
    tendsto_finsetSum S (fun b _ => hlim r b)
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le (fun S => le_of_tendsto' (hs S)
      (fun n => (ENNReal.sum_le_tsum S).trans (tsum_finiteBallMass_le_one n p r)))
  · by_contra! h
    obtain ⟨a, ha, ha'⟩ := exists_between h
    obtain ⟨S, hS⟩ := htight r a ha'
    exact ha.not_ge ((ge_of_tendsto (hs S) hS).trans (ENNReal.sum_le_tsum S))


namespace Transfer

open BGW.RandomMaps

private theorem finiteBallMass_eq_card (n p r : ℕ) (b : PolygonBall p r) :
    finiteBallMass n p r b =
      (Nat.card {U : SimpleBoundaryTriangulation n p //
        censusBall n p r (Enumeration.equivBGW n p U) = b} : ℝ≥0∞) /
        (Nat.card (SimpleBoundaryTriangulation n p) : ℝ≥0∞) := by
  classical
  let e := Enumeration.equivBGW n p
  let _ : Finite (triangulations n p) := Enumeration.finite_triangulations n p
  let A : Set (triangulations n p) := {q | censusBall n p r q = b}
  let e' : {U : SimpleBoundaryTriangulation n p // e U ∈ A} ≃ A :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [finiteBallMass_eq, div_eq_mul_inv, mul_comm, Nat.card_congr e, Nat.card_coe_set_eq]
  congr 1
  change _ = (Nat.card {U : SimpleBoundaryTriangulation n p // e U ∈ A} : ℝ≥0∞)
  rw [Nat.card_congr e']
  calc
    (∑' q, if censusBall n p r q = b then (1 : ℝ≥0∞) else 0) =
        ∑' q, A.indicator (fun _ => (1 : ℝ≥0∞)) q := by
      apply tsum_congr
      intro q
      by_cases h : censusBall n p r q = b <;> simp [A, Set.indicator, h]
    _ = _ := by
      rw [← tsum_subtype, ENNReal.tsum_const, ENat.card_eq_coe_natCard, mul_one]
      rfl

/-- The uniform monogon has normalized limits at all radii. -/
theorem monogon_ball_limits :
    ∃ q : ∀ r, PolygonBall 1 r → ℝ≥0∞, (∀ r, ∑' b, q r b = 1) ∧
      ∀ r b, Tendsto (fun n => finiteBallMass n 1 r b) atTop (𝓝 (q r b)) := by
  classical
  have hnonempty : Nonempty (SimpleBoundaryTriangulation 1 1) :=
    (Nat.card_ne_zero.mp
      (PercolationLooptrees.Proofs.Enumeration.w_pos 1 1 le_rfl le_rfl).ne').1
  have h (r : ℕ) : ∃ q : PolygonBall 1 r → ℝ≥0∞, (∑' b, q b) = 1 ∧
      ∀ b, Tendsto (fun n => finiteBallMass n 1 r b) atTop (𝓝 (q b)) := by
    let obs (n : ℕ) (U : SimpleBoundaryTriangulation n 1) :=
      censusBall n 1 r (Enumeration.equivBGW n 1 U)
    let _ : Nonempty (PolygonBall 1 r) := ⟨obs 1 (Classical.choice hnonempty)⟩
    obtain ⟨q, hq, hlim⟩ := Sphere.monogon_observation_limits (B := PolygonBall 1 r) (r + 1) obs
      (fun U V h => Quotient.sound (s := ballSetoid 1 r) (SphereBall.census_agree U V h))
    exact ⟨q, hq, fun b => by simpa only [finiteBallMass_eq_card] using hlim b⟩
  choose q hq hlim using h
  exact ⟨q, hq, hlim⟩

/-- The local limit of the uniform monogon exists on the frozen triangulation carrier. -/
theorem exists_monogon_uipt : ∃ μ, IsUIPT 1 μ := by
  obtain ⟨q, hq, hlim⟩ := monogon_ball_limits
  exact exists_uipt_of_normalized_limits 1 q hq hlim

private noncomputable def observation (k r : ℕ) (T : Discover.Census (1 + k)) :
    PolygonBall (1 + k) r :=
  censusBall T.1 (1 + k) r (Enumeration.equivBGW T.1 (1 + k) T.2)

private theorem census_agree {p r : ℕ} (T U : Discover.Census p)
    (h : (Discover.ball T (r + 1)).IsIsomorphic (Discover.ball U (r + 1))) :
    censusBall T.1 p r (Enumeration.equivBGW T.1 p T.2) =
      censusBall U.1 p r (Enumeration.equivBGW U.1 p U.2) :=
  Quotient.sound (s := ballSetoid p r) (SphereBall.census_agree T.2 U.2 h)

private theorem census_count_eq (n p : ℕ) :
    (triangulations n p).ncard = Nat.card (SimpleBoundaryTriangulation n p) :=
  (Nat.card_congr (Enumeration.equivBGW n p)).symm

private theorem census_count_pos (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < Nat.card (SimpleBoundaryTriangulation n p) :=
  PercolationLooptrees.Proofs.Enumeration.w_pos n p hn hp

/-- At every positive perimeter the uniform ball masses have normalized discrete limits. -/
theorem polygon_ball_limits (k : ℕ) :
    ∃ q : ∀ r, PolygonBall (1 + k) r → ℝ≥0∞, (∀ r, ∑' b, q r b = 1) ∧
      ∀ r b, Tendsto (fun n => finiteBallMass n (1 + k) r b) atTop (𝓝 (q r b)) := by
  classical
  have each (r : ℕ) : ∃ q : PolygonBall (1 + k) r → ℝ≥0∞, (∑' b, q b) = 1 ∧
      ∀ b, Tendsto (fun n => finiteBallMass n (1 + k) r b) atTop (𝓝 (q b)) := by
    let B := PolygonBall (1 + k) r
    let R := max (1 + k + 3) (r + 1)
    let obs (n : ℕ) (T : SimpleBoundaryTriangulation n 1) : Option B :=
      (Discover.iterate le_rfl k ⟨n, T⟩).map (observation k r)
    have hobs {n m : ℕ} (T : SimpleBoundaryTriangulation n 1)
        (U : SimpleBoundaryTriangulation m 1)
        (h : (Discover.ball ⟨n, T⟩ R).IsIsomorphic (Discover.ball ⟨m, U⟩ R)) :
        obs n T = obs m U := by
      rcases Discover.iterate_local le_rfl (le_max_left _ _) ⟨n, T⟩ ⟨m, U⟩ h with
        ⟨hT, hU⟩ | ⟨V, W, hT, hU, hVW⟩
      · simp [obs, hT, hU]
      · simp only [obs, hT, hU, Option.map_some, Option.some.injEq]
        exact census_agree V W (Discover.ball_mono (le_max_right _ _) hVW)
    obtain ⟨q, hq, hlim⟩ := Sphere.monogon_observation_limits R obs hobs
    let m (n : ℕ) (a : Option B) :=
      (Nat.card {T : SimpleBoundaryTriangulation (n + k) 1 // obs (n + k) T = a} : ℝ≥0∞) /
        (Nat.card (SimpleBoundaryTriangulation (n + k) 1) : ℝ≥0∞)
    let c (n : ℕ) :=
      (Nat.card (SimpleBoundaryTriangulation n (1 + k)) : ℝ≥0∞) /
        (Nat.card (SimpleBoundaryTriangulation (n + k) 1) : ℝ≥0∞)
    let K := ENNReal.ofReal (criticalWeight ^ k * C (1 + k) / C 1)
    have hpos : 0 < criticalWeight ^ k * C (1 + k) / C 1 := by
      unfold criticalWeight C
      positivity
    have hc : Tendsto c atTop (𝓝 K) := by
      apply (ENNReal.tendsto_ofReal (tendsto_count_ratio k (1 + k) (by omega))).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hd : 0 < (Nat.card (SimpleBoundaryTriangulation (n + k) 1) : ℝ) :=
        Nat.cast_pos.mpr (census_count_pos _ _ (by omega) le_rfl)
      dsimp only [Function.comp_apply, c]
      rw [census_count_eq, census_count_eq, ENNReal.ofReal_div_of_pos hd,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hm (n : ℕ) : ∑' a, m n a ≤ 1 := by
      let _ := finite_simpleBoundaryTriangulation (n + k) 1
      rw [show m n = _ from rfl, sum_uniform_fibers (obs (n + k))]
      exact ENNReal.inv_mul_le_one _
    refine conditional_limits m q id (fun n => finiteBallMass n (1 + k) r) c K
      hm hq (fun a => (hlim a).comp
        (tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id)) hc
      (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (Nat.card (SimpleBoundaryTriangulation n (1 + k)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (census_count_pos _ _ hn (by omega)).ne'
    have hpt : (Nat.card (SimpleBoundaryTriangulation n (1 + k)) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    refine ⟨?_, fun b => ?_⟩
    · let _ := finite_simpleBoundaryTriangulation n (1 + k)
      simp_rw [finiteBallMass_eq_card]
      rw [sum_uniform_fibers (fun U : SimpleBoundaryTriangulation n (1 + k) =>
        censusBall n (1 + k) r (Enumeration.equivBGW n (1 + k) U))]
      exact ENNReal.inv_mul_cancel hp hpt
    · have hsingle : (∑' a, {a : Option B | id a = some b}.indicator (m n) a) = m n (some b) := by
        rw [tsum_eq_single (some b)]
        · simp
        · intro a ha
          simp [ha]
      rw [hsingle, finiteBallMass_eq_card]
      have hcard := Nat.card_congr (Discover.observationEquiv le_rfl n k (observation k r) b)
      change Nat.card {T : SimpleBoundaryTriangulation (n + k) 1 // obs (n + k) T = some b} =
        Nat.card {U : SimpleBoundaryTriangulation n (1 + k) //
          censusBall n (1 + k) r (Enumeration.equivBGW n (1 + k) U) = b} at hcard
      dsimp only [m, c]
      rw [hcard]
      simp only [div_eq_mul_inv]
      rw [show ∀ (a b c : ℝ≥0∞), b * c * (a * b⁻¹) = (b⁻¹ * b) * (a * c) from
        fun _ _ _ => by ac_rfl, ENNReal.inv_mul_cancel hp hpt, one_mul]
  choose q hq hlim using each
  exact ⟨q, hq, hlim⟩

/-- Uniform finite triangulations of every positive perimeter admit a UIPT law. -/
theorem exists_polygon_uipt : UIPTExists := by
  intro p hp
  obtain ⟨k, rfl⟩ : ∃ k, p = 1 + k := ⟨p - 1, by omega⟩
  obtain ⟨q, hq, hlim⟩ := polygon_ball_limits k
  exact exists_uipt_of_normalized_limits (1 + k) q hq hlim

end Transfer

end PlanarMapsGrowthFragmentations.UIPT
