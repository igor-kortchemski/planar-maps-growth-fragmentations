/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Amplification
public import PlanarMapsGrowthFragmentations.StageB.AmplificationAnalyticScales
public import PlanarMapsGrowthFragmentations.StageB.Lemma24
public import PlanarMapsGrowthFragmentations.Layers.Height

/-!
# First-moment amplification for finite triangulations

The graph estimate is applied at successive dyadic radii. At the first scale where the
small-ball event disappears, the count at the preceding volume threshold pays for the event.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace Amplification

/-- The number of small-ball centers, extended by zero to infinite triangulations. -/
noncomputable def centerCount (r : ℕ) (b : ℝ) (T : Triangulation) : ℝ≥0∞ := by
  classical
  exact if Finite T.Dart then
    ({x : T.Vertex | ((vertexBall T.graph x r).ncard : ℝ) ≤ b}.ncard : ℝ≥0∞)
  else 0

private lemma finiteVertices (T : Triangulation) [Finite T.Dart] : Finite T.Vertex :=
  Quotient.finite _

private lemma graphConnected (T : Triangulation) : T.graph.Connected := by
  let : Nonempty T.Vertex := ⟨RootedMap.origin T.root⟩
  exact ⟨PeelingD2.graph_reachable⟩

private lemma ballCard_iso {T U : Triangulation} (e : Counting.MapIso T.toRootedMap U.toRootedMap)
    (x : T.Vertex) (r : ℕ) :
    (vertexBall U.graph (e.vertices x) r).ncard = (vertexBall T.graph x r).ncard := by
  let g : T.graph ≃g U.graph :=
    { toEquiv := e.vertices
      map_rel_iff' := by
        intro a b
        have h (a b : T.Vertex) :
            (∃ d, RootedMap.origin d = e.vertices a ∧ RootedMap.target d = e.vertices b) ↔
              (∃ d, RootedMap.origin d = a ∧ RootedMap.target d = b) := by
          symm
          apply e.darts.exists_congr
          intro d
          simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
        simp only [RootedMap.graph, SimpleGraph.fromRel_adj, h, ne_eq, e.vertices.apply_eq_iff_eq] }
  have hd (y : T.Vertex) : U.graph.dist (e.vertices x) (e.vertices y) = T.graph.dist x y := by
    change U.graph.dist (g x) (g y) = _
    obtain ⟨w, hw⟩ := (PeelingD2.graph_reachable x y).exists_walk_length_eq_dist
    obtain ⟨v, hv⟩ := (PeelingD2.graph_reachable (g x) (g y)).exists_walk_length_eq_dist
    exact le_antisymm (by simpa [hw] using SimpleGraph.dist_le (w.map g.toHom))
      (by simpa [hv] using SimpleGraph.dist_le (v.map g.symm.toHom))
  rw [← Set.ncard_image_of_injective _ e.vertices.injective]
  congr 1
  apply Set.ext
  intro y
  obtain ⟨z, rfl⟩ := e.vertices.surjective y
  simp [vertexBall, hd]

private lemma smallBall_measurable (r b : ℝ) : MeasurableSet (smallBallEvent r b) := by
  have he : smallBallEvent r b = ⋃ p : ℕ, {T | T.perimeter = p ∧ T ∈ smallBallEvent r b} := by
    ext T
    simp
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  let B := {T : Triangulation | T.perimeter = p ∧ T ∈ smallBallEvent r b}
  have hB : B = {T | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ smallBallEvent r b} := by
    ext T
    exact ⟨fun h => ⟨h.2.1, h.1, h.2⟩, fun h => h.2⟩
  change MeasurableSet B
  rw [hB]
  apply Proposition3Finite.measurable_finite_event p _
  intro V W h hV
  obtain ⟨e⟩ := Counting.iso_mapIso h
  obtain ⟨hfin, x, hx⟩ := hV
  have hfW : Finite W.Dart := Finite.of_equiv _ e.darts
  refine ⟨hfW, e.vertices x, ?_⟩
  calc
    ((vertexBall W.graph (e.vertices x) ⌊r⌋₊).ncard : ℝ) =
        ((vertexBall V.graph x ⌊r⌋₊).ncard : ℝ) := by rw [ballCard_iso e]
    _ ≤ b := hx

private lemma count_bound {r R : ℝ} {b B : ℝ}
    (hr : 2 * ⌊r⌋₊ ≤ ⌊R⌋₊) {T : Triangulation}
    (hT : T ∈ smallBallEvent R B \ smallBallEvent r b) :
    ENNReal.ofReal b ≤ centerCount ⌊r⌋₊ B T := by
  classical
  obtain ⟨⟨hfin, x, hx⟩, hn⟩ := hT
  let : Finite T.Dart := hfin
  let : Finite T.Vertex := finiteVertices T
  let : Fintype T.Vertex := Fintype.ofFinite _
  have hb : b < ((vertexBall T.graph x ⌊r⌋₊).ncard : ℝ) :=
    lt_of_not_ge fun h => hn ⟨hfin, x, h⟩
  have hB : ((vertexBall T.graph x ⌊R⌋₊).ncard : ℝ) ≤ B := hx
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hB
  have hs : (vertexBall T.graph x ⌊r⌋₊).ncard ≤
      (smallCenters T.graph ⌊r⌋₊ ⌊B⌋₊).ncard := by
    by_contra! h
    exact (Nat.lt_irrefl _)
      (ncard_small_centers_lt (graphConnected T) hr ((Nat.le_floor_iff hB0).mpr hB) h)
  have he : {y : T.Vertex | ((vertexBall T.graph y ⌊r⌋₊).ncard : ℝ) ≤ B} =
      smallCenters T.graph ⌊r⌋₊ ⌊B⌋₊ := by
    ext y
    exact (Nat.le_floor_iff hB0).symm
  simp only [centerCount, hfin, ↓reduceIte, he, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hb.le.trans (by exact_mod_cast hs))

private lemma measure_diff_le_moment (μ : Measure Triangulation) {r R b B : ℝ}
    (hr : 2 * ⌊r⌋₊ ≤ ⌊R⌋₊) (hb : 0 < b) :
    μ (smallBallEvent R B \ smallBallEvent r b) ≤
      (∫⁻ T, centerCount ⌊r⌋₊ B T ∂μ) / ENNReal.ofReal b := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ((ENNReal.ofReal_pos.mpr hb).ne'))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ← lintegral_indicator_const
    ((smallBall_measurable R B).diff (smallBall_measurable r b))]
  apply lintegral_mono
  intro T
  by_cases hT : T ∈ smallBallEvent R B \ smallBallEvent r b
  · rw [indicator_of_mem hT]
    exact count_bound hr hT
  · rw [indicator_of_notMem hT]
    exact bot_le

private lemma centerCount_mono (r : ℕ) {b B : ℝ} (hb : b ≤ B) (T : Triangulation) :
    centerCount r b T ≤ centerCount r B T := by
  classical
  by_cases h : Finite T.Dart
  · let : Finite T.Dart := h
    let : Finite T.Vertex := finiteVertices T
    simp only [centerCount, h, ↓reduceIte, Nat.cast_le]
    exact Set.ncard_le_ncard (fun _ hx => le_trans hx hb) (Set.toFinite _)
  · simp [centerCount, h]

/-- A uniform first-moment estimate on small-ball centers implies uniform decay of the
probability of finding any small ball. One exponent strictly above `8 + 4 * a` suffices. -/
theorem tendsto_iSup_smallBallEvent {ι : Type*} (μ : ι → Measure Triangulation) (v : ι → ℝ)
    (hv : ∀ i, 1 ≤ v i) {C₀ K a D : ℝ} (hC : 1 ≤ C₀) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hD : 8 + 4 * a < D)
    (hmoment : ∀ (i : ι) (r s : ℕ), 1 ≤ s → C₀ * (s : ℝ) ≤ r →
      (r : ℝ) ≤ (v i) ^ (1 / 4 : ℝ) →
      (∫⁻ T, centerCount r ((s : ℝ) ^ (4 : ℕ)) T ∂μ i) ≤
        ENNReal.ofReal
          (K * v i * (1 + v i / (r : ℝ) ^ (4 : ℕ)) ^ a * ((s : ℝ) / r) ^ D))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ => ⨆ i, μ i (smallBallEvent (ε * (v i) ^ (1 / 4 : ℝ)) (δ * v i)))
      (𝓝[>] 0) (𝓝 0) := by
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  let P := 1 + (4 / e) ^ (4 : ℕ)
  let Q := 8 / e
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hD₀ : 0 ≤ D := by linarith
  let k := 8 + 4 * a - D
  let ρ := ENNReal.ofReal ((2 : ℝ) ^ k)
  have hk : k < 0 := sub_neg.mpr hD
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hk)
  let c := ENNReal.ofReal (256 * K * P ^ a * Q ^ D) * (1 - ρ)⁻¹
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne')
  have hp : 0 < (D - 4) / 4 := by linarith
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hc hp).comp hlim)
    (Eventually.of_forall fun _ => bot_le) ?_
  · have hδ₀ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hδ₁ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < (e / (8 * C₀)) ^ (4 : ℕ) :=
      (eventually_lt_nhds (by positivity : 0 < (e / (8 * C₀)) ^ (4 : ℕ))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hδ₀, hδ₁] with δ hδ hδ'
    apply iSup_le
    intro i
    let w := (v i) ^ (1 / 4 : ℝ)
    let x := δ ^ (1 / 4 : ℝ)
    have hv₀ : 0 < v i := zero_lt_one.trans_le (hv i)
    have hw : 0 < w := Real.rpow_pos_of_pos hv₀ _
    have hx : 0 < x := Real.rpow_pos_of_pos hδ _
    have hw4 : w ^ (4 : ℕ) = v i := fourth_root_pow hv₀.le
    have hx4 : x ^ (4 : ℕ) = δ := fourth_root_pow hδ.le
    have hsmall : x ≤ e / (8 * C₀) := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (4 : ℕ) ≠ 0)
      rw [hx4] at hh
      exact hh.not_ge hδ'.le
    let q (j : ℕ) : ℝ := 2 ^ j
    have hq (j : ℕ) : 1 ≤ q j := one_le_pow₀ (by norm_num)
    have hq₀ (j : ℕ) : 0 < q j := zero_lt_one.trans_le (hq j)
    let R (j : ℕ) : ℝ := e * w / q j
    let b (j : ℕ) : ℝ := (x * w / q j ^ (2 : ℕ)) ^ (4 : ℕ)
    let A (j : ℕ) := smallBallEvent (R j) (b j)
    have hR (j : ℕ) : 2 * R (j + 1) = R j := by
      dsimp [R, q]
      rw [pow_succ']
      ring
    have hqS (j : ℕ) : q (j + 1) = 2 * q j := pow_succ' _ _
    have hA : A 0 = smallBallEvent (e * w) (δ * v i) := by
      simp [A, R, b, q, mul_pow, hw4, hx4]
    have hcover : A 0 ⊆ ⋃ j, A j \ A (j + 1) := by
      intro T hT
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x * w) (by norm_num : (1 : ℝ) < 2)
      have hq₂ : q j ≤ q j ^ (2 : ℕ) := by nlinarith [hq j]
      have ht : x * w / q j ^ (2 : ℕ) < 1 :=
        (div_lt_one (by positivity)).mpr (hj.trans_le hq₂)
      have hb₁ : b j < 1 := by
        simpa [b] using pow_lt_pow_left₀ ht (by positivity) (by decide : (4 : ℕ) ≠ 0)
      have hn : T ∉ A j := by
        change T ∉ smallBallEvent (R j) (b j)
        rw [Lemma24.smallBallEvent_empty_of_lt_one hb₁]
        simp
      obtain ⟨l, hl, hr⟩ :=
        Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun j => T ∉ A j)
          (not_not_intro hT) ⟨j, hn⟩
      exact mem_iUnion.mpr ⟨l, not_not.mp hl, hr⟩
    let d := ENNReal.ofReal ((256 * K * P ^ a * Q ^ D) * x ^ (D - 4))
    have hterm (j : ℕ) : μ i (A j \ A (j + 1)) ≤ d * ρ ^ j := by
      by_cases hj : 1 ≤ b j
      · let r := ⌊R (j + 1)⌋₊
        let s := ⌈x * w / q j ^ (2 : ℕ)⌉₊
        have hR' : R (j + 1) = e * w / (2 * q j) := by simp only [R, hqS]
        obtain ⟨hr, hs, hCs, hrw, hb, hratio, hloss⟩ :=
          dyadic_scale_bounds he he₁ hw hx (hq j) hC hsmall hj
        rw [← hR'] at hr hCs hrw hratio hloss
        change 0 < (r : ℝ) at hr
        have htri : 2 * r ≤ ⌊R j⌋₊ := by
          rw [← hR j]
          exact floor_twice_le _ (by dsimp [R]; positivity)
        have hbpos : 0 < b (j + 1) := by dsimp [b]; positivity
        have hbound :
            K * v i * (1 + v i / (r : ℝ) ^ (4 : ℕ)) ^ a * ((s : ℝ) / r) ^ D ≤
              K * w ^ (4 : ℕ) * (P * q j ^ (4 : ℕ)) ^ a * (Q * x / q j) ^ D := by
          rw [← hw4]
          gcongr
        calc
          _ ≤ (∫⁻ T, centerCount r (b j) T ∂μ i) / ENNReal.ofReal (b (j + 1)) :=
            measure_diff_le_moment (μ i) htri hbpos
          _ ≤ ENNReal.ofReal
                (K * w ^ (4 : ℕ) * (P * q j ^ (4 : ℕ)) ^ a * (Q * x / q j) ^ D) /
                ENNReal.ofReal (b (j + 1)) := by
            gcongr
            exact (lintegral_mono (centerCount_mono r hb)).trans
              ((hmoment i r s hs hCs hrw).trans (ENNReal.ofReal_le_ofReal hbound))
          _ = d * ρ ^ j := by
            rw [← ENNReal.ofReal_div_of_pos hbpos]
            unfold b
            rw [hqS, dyadic_moment_ratio hP hQ hw hx (hq₀ j)]
            rw [ENNReal.ofReal_mul (by positivity)]
            have hpow : q j ^ k = ((2 : ℝ) ^ k) ^ j := by
              dsimp [q]
              exact (Real.rpow_pow_comm (by norm_num) k j).symm
            rw [hpow, ENNReal.ofReal_pow (by positivity)]
      · have hz : A j = ∅ := Lemma24.smallBallEvent_empty_of_lt_one (lt_of_not_ge hj)
        simp [hz]
    have hsum : (∑' j, d * ρ ^ j) = c * (ENNReal.ofReal δ) ^ ((D - 4) / 4) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hh : x ^ (D - 4) = δ ^ ((D - 4) / 4) := by
        dsimp [x]
        rw [← Real.rpow_mul hδ.le]
        ring_nf
      unfold d c
      rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hδ]
      ac_rfl
    calc
      _ ≤ μ i (A 0) := by
        rw [hA]
        exact measure_mono (Lemma24.smallBallEvent_mono
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le) le_rfl)
      _ ≤ ∑' j, μ i (A j \ A (j + 1)) := (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' j, d * ρ ^ j := ENNReal.tsum_le_tsum hterm
      _ = _ := hsum

/-- The uniform monogon first moment in the volume scale of Proposition 23 implies its
frozen small-ball statement. -/
theorem proposition23_of_centerCount {C₀ K a D : ℝ} (hC : 1 ≤ C₀) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hD : 8 + 4 * a < D)
    (hmoment : ∀ (n r s : ℕ), 3 ≤ n → 1 ≤ s → C₀ * (s : ℝ) ≤ r →
      (r : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      (∫⁻ T, centerCount r ((s : ℝ) ^ (4 : ℕ)) T ∂uniformLaw (n - 1) 1) ≤
        ENNReal.ofReal
          (K * n * (1 + n / (r : ℝ) ^ (4 : ℕ)) ^ a * ((s : ℝ) / r) ^ D)) :
    Proposition23 := by
  intro ε hε
  simpa only [iSup_subtype] using
    (tendsto_iSup_smallBallEvent (ι := {n : ℕ // 3 ≤ n})
      (fun i => uniformLaw (i.val - 1) 1) (fun i => (i.val : ℝ))
      (fun i => by exact_mod_cast (show 1 ≤ i.val by omega)) hC hK ha hD
      (fun i r s => hmoment i.val r s i.property) hε)

end Amplification
end StageB
end PlanarMapsGrowthFragmentations
