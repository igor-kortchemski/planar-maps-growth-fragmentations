/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18PeelingCoupling
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPoissonTransfer
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDistinctAges
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Lamperti
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Removing the exponential holding times along a coupled subsequence
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma17Node K4Clocks

private def badArrivals (v T : ℝ≥0) (ε : ℝ) : Set (ℕ → ℝ) :=
  {e | ∃ k ≤ ⌊((v * T : ℝ≥0) : ℝ)⌋₊ + 1, ε * (v : ℝ) < |twigArrival e k - (k : ℝ)|}

private theorem measurableSet_badArrivals (v T : ℝ≥0) (ε : ℝ) :
    MeasurableSet (badArrivals v T ε) := by
  rw [show badArrivals v T ε = ⋃ k : ℕ, ⋃ _ : k ≤ ⌊((v * T : ℝ≥0) : ℝ)⌋₊ + 1,
      {e | ε * (v : ℝ) < |twigArrival e k - (k : ℝ)|} by ext; simp [badArrivals]]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ?_
  have hm : Measurable (fun e : ℕ → ℝ => twigArrival e k - (k : ℝ)) := by
    unfold twigArrival
    fun_prop
  simpa only [Real.norm_eq_abs] using hm.norm

private theorem measure_tendsto_zero_of_no_limsup {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ℕ → Set Ω} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ S n) :
    Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
  let U (N : ℕ) := ⋃ n : ℕ, ⋃ _ : N ≤ n, S n
  have hU (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hS n
  have hm : Antitone U := by
    intro N M hNM ω hω
    simp only [U, mem_iUnion] at hω ⊢
    obtain ⟨n, hn, he⟩ := hω
    exact ⟨n, hNM.trans hn, he⟩
  have hz : μ (⋂ N, U N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have hh := mem_iInter.mp hmem N
    simp only [U, mem_iUnion] at hh
    obtain ⟨n, hn, hSn⟩ := hh
    exact hN n hn hSn
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hU N).nullMeasurableSet) hm
    ⟨0, measure_ne_top _ _⟩
  rw [hz] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    fun n => measure_mono fun _ he => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, he⟩⟩

private theorem close_of_goodArrivals {v T : ℝ≥0} (hv : 0 < v) {e : ℕ → ℝ}
    (he : ∀ i, 0 < e i) (hdiv : Tendsto (twigArrival e) atTop atTop)
    {ε : ℝ} (hgood : e ∉ badArrivals v T ε) {t : ℝ≥0} (ht : t ≤ T) :
    dist (scaledTwigClock e he hdiv hv t) t ≤ ε := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hN (k : ℕ) (hk : k ≤ ⌊((v * t : ℝ≥0) : ℝ)⌋₊ + 1) :
      |twigArrival e k - (k : ℝ)| ≤ ε * (v : ℝ) := by
    apply le_of_not_gt
    intro hs
    have hmul : v * t ≤ v * T := mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ v)
    exact hgood ⟨k, hk.trans (Nat.succ_le_succ (Nat.floor_mono hmul)), hs⟩
  have hb := linearArrival_error_of_neighbors e (v * t) (ε * v)
    (hN _ (by omega)) (hN _ (by omega))
  rw [NNReal.dist_eq, scaledTwigClock_coe,
    show (t : ℝ) = ((v * t : ℝ≥0) : ℝ) / v by rw [NNReal.coe_mul, mul_div_cancel_left₀ _ hvR.ne'],
    ← sub_div, abs_div, abs_of_pos hvR]
  exact (div_le_iff₀ hvR).mpr hb

/-- A joint coupling of holding paths with exponential gap marginals has a further
subsequence with the same coordinate limits on the integer-step meshes. -/
theorem exists_floorPath_subseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Finset Ulam) {v : ℕ → ℝ≥0}
    (hv : ∀ n, 0 < v n) (hvTop : Tendsto v atTop atTop)
    (e : ℕ → Ω → Ulam → ℕ → ℝ) (w : ℕ → Ω → Ulam → ℕ → ℝ)
    (z : Ω → Ulam → ℝ≥0 → ℝ)
    (hgap : ∀ n u, MeasurePreserving (fun ω => e n ω u) μ twigGapLaw)
    (hconv : ∀ᵐ ω ∂μ, ∀ u ∈ F,
      J1Tendsto (fun n => holdingPath (v n) (e n ω u) (w n ω u)) (z ω u)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ u ∈ F,
      J1Tendsto (fun n => natFloorPath (v (r n)) (w (r n) ω u)) (z ω u) := by
  let ε (k : ℕ) : ℝ := (1 / 2) ^ k
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let B (k n : ℕ) := badArrivals (v n) k (ε k)
  let S (k n : ℕ) := ⋃ u : F, (fun ω => e n ω u) ⁻¹' B k n
  have hB (k n : ℕ) : MeasurableSet (B k n) := measurableSet_badArrivals _ _ _
  have hB0 (k : ℕ) : Tendsto (fun n => twigGapLaw (B k n)) atTop (𝓝 0) := by
    apply measure_tendsto_zero_of_no_limsup (hB k)
    filter_upwards [twigArrival_strongLaw] with gaps hg
    filter_upwards [eventually_scaledArrival_le hg.2 hvTop k (hε k)] with n hn
    rintro ⟨l, hl, hlt⟩
    exact hlt.not_ge (hn l hl)
  have hS (k : ℕ) : Tendsto (fun n => μ (S k n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (F.card : ℝ≥0∞) * twigGapLaw (B k n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (hB0 k) (Or.inr (ENNReal.natCast_ne_top F.card))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    refine (measure_iUnion_le _).trans_eq ?_
    simp only [(hgap _ _).measure_preimage (hB k n).nullMeasurableSet, tsum_fintype,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  let q (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
  have hq (k : ℕ) : 0 < q k := ENNReal.pow_pos (by norm_num) _
  choose N hN using fun k => eventually_atTop.mp ((hS k).eventually_lt_const (hq k))
  let r : ℕ → ℕ := Nat.rec (N 0) fun k rk => max (N (k + 1)) (rk + 1)
  have hr (k : ℕ) : N k ≤ r k := by cases k <;> simp [r]
  have hrmono : StrictMono r := strictMono_nat_of_lt_succ fun k => by
    change r k < max (N (k + 1)) (r k + 1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hqsum : (∑' k, q k) ≠ ⊤ := by
    rw [show (∑' k, q k) = 2 from ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  have hgood : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ S k (r k) :=
    ae_eventually_notMem (ne_top_of_le_ne_top hqsum
      (ENNReal.tsum_le_tsum fun k => (hN k _ (hr k)).le))
  have hg (n : ℕ) (u : Ulam) :
      ∀ᵐ ω ∂μ, (∀ i, 0 < e n ω u i) ∧ Tendsto (twigArrival (e n ω u)) atTop atTop :=
    (hgap n u).quasiMeasurePreserving.ae twigGapLaw_ae_good
  refine ⟨r, hrmono, ?_⟩
  filter_upwards [hgood, ae_all_iff.2 fun n => ae_all_iff.2 (hg n), hconv]
    with ω hgood hg hconv u hu
  have hconv := j1Tendsto_iff_j1Near.mp (hconv u hu)
  apply j1Tendsto_iff_j1Near.mpr
  intro T η hη
  let δ : ℝ≥0 := (η / 2).toNNReal
  have hδ : (δ : ℝ) = η / 2 := Real.coe_toNNReal _ (half_pos hη).le
  obtain ⟨K, hK⟩ := exists_nat_ge (T + δ + δ)
  filter_upwards [
    hrmono.tendsto_atTop.eventually (hconv T (η / 2) (half_pos hη)),
    eventually_ge_atTop K, hε0.eventually_le_const (half_pos hη), hgood]
    with k hnear hk hsmall hgood
  have hlarge : T + δ + δ ≤ (k : ℝ≥0) := hK.trans (by exact_mod_cast hk)
  have hno : e (r k) ω u ∉ B k (r k) := fun he =>
    hgood (mem_iUnion.mpr ⟨⟨u, hu⟩, he⟩)
  obtain ⟨hpos, hdiv⟩ := hg (r k) u
  have hmesh : J1Near (T + δ + δ) (η / 2) (holdingPath (v (r k)) (e (r k) ω u) (w (r k) ω u))
      (natFloorPath (v (r k)) (w (r k) ω u)) := by
    apply J1Near.of_local (scaledTwigClock _ hpos hdiv (hv (r k)))
    · intro t ht
      exact (close_of_goodArrivals (hv (r k)) hpos hdiv hno (ht.trans hlarge)).trans hsmall
    · intro t _
      rw [holdingPath_comp_scaledTwigClock hpos hdiv (hv (r k)), dist_self]
      exact (half_pos hη).le
  exact ((hmesh.symm hδ.ge).trans hδ.ge hnear).mono le_rfl (by linarith)

/-- On a further subsequence of the peeling-age representation, the deterministic
peeling meshes converge coordinatewise, with the original Boltzmann marginals. -/
theorem exists_floorPeeling_representation (A : PeelingAlgorithm) (hA : A.IsLayers)
    (F : Finset Ulam) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (hpInf : Tendsto p atTop atTop)
    {ν : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ν]
    (hν : IsXi (fun (f : CadlagPath ℝ) t => f t) ν) :
    let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
    ∃ (r : ℕ → ℕ) (_ : StrictMono r)
      (T : ℕ → (unitInterval × unitInterval) → Triangulation)
      (D : (unitInterval × unitInterval) → Ulam → CadlagPath ℝ),
      (∀ n, MeasurePreserving (T n) V (boltzmann (p (r n)))) ∧
      MeasurePreserving D V (Measure.infinitePi fun _ : Ulam => ν) ∧
      ∀ᵐ w ∂V, ∀ u ∈ F, J1Tendsto
        (fun n t => ((A.cycle (T n w) u ⌊(p (r n) : ℝ) ^ (3 / 2 : ℝ) * t⌋₊).length : ℝ) /
          p (r n))
        (cell (3 / 2) (2 * tTri) (fun u t => D w u t) u) := by
  let V : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
  obtain ⟨M, D, hM, hD, hconv⟩ := exists_peelingAge_representation A hA F hp hpInf hν
  let v (n : ℕ) := twigRate (p n)
  let e (n : ℕ) (ω : unitInterval × unitInterval) (u : Ulam) (k : ℕ) := (M n ω).2 (u, k)
  let w (n : ℕ) (ω : unitInterval × unitInterval) (u : Ulam) (k : ℕ) :=
    ((A.cycle (M n ω).1 u k).length : ℝ) / p n
  let z (ω : unitInterval × unitInterval) (u : Ulam) :=
    cell (3 / 2) (2 * tTri) (fun a t => D ω a t) u
  have hv : Tendsto v atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simp_rw [v, twigRate_eq (hp _)]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hpInf)
  have he (n : ℕ) (u : Ulam) : MeasurePreserving (fun ω => e n ω u) V twigGapLaw := by
    let B (s : Triangulation × (Ulam × ℕ → ℝ)) (k : ℕ) := s.2 (u, k)
    have hB : MeasurePreserving B (mapWithClocksLaw (p n)) twigGapLaw :=
      ⟨Measurable.of_eval fun k => (measurable_pi_apply (u, k)).comp measurable_snd,
        twig_gaps_map (p n) (hp n) u⟩
    exact hB.comp (hM n)
  let Q : Measure (Ulam → CadlagPath ℝ) := Measure.infinitePi fun _ : Ulam => ν
  let _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hξ : IsDriving (fun (f : Ulam → CadlagPath ℝ) u t => f u t) Q := by
    refine ⟨fun u => isXi_comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : Ulam => ν) u) hν, ?_⟩
    exact iIndepFun_infinitePi (fun _ => CadlagPath.measurable_coe)
  have hγ : (0 : ℝ) < 3 / 2 := by norm_num
  have hc : 0 < 2 * tTri := Proposition12Node.peelingSpeed_pos
  have hholding : ∀ᵐ ω ∂V, ∀ u ∈ F,
      J1Tendsto (fun n => holdingPath (v n) (e n ω u) (w n ω u)) (z ω u) := by
    filter_upwards [hconv, hD.quasiMeasurePreserving.ae
      (CellLaw.Driving.ae_regularCellDrivers hξ hγ)] with ω hω hreg
    intro u hu
    let i : F := ⟨u, hu⟩
    have hc' := isCadlag_pi_paths fun j : F => (cell_has_regular_path hc hreg j).2.1
    have hco := hω.comp hc' (continuous_apply i)
    have heq : (fun n t => mapAgeTwig A (p n) (M n ω) u t) =
        fun n => holdingPath (v n) (e n ω u) (w n ω u) := by
      funext n t
      simp only [v, e, w, twigRate_eq (hp n), mapAgeTwig, holdingPath, holdingIndex,
        twigArrival, PeelingAlgorithm.sizeAtAge]
    change J1Tendsto (fun n t => mapAgeTwig A (p n) (M n ω) u t) (z ω u) at hco
    rwa [heq] at hco
  obtain ⟨r, hr, hfloor⟩ := exists_floorPath_subseq F (fun n => twigRate_pos (p n)) hv
    e w z he hholding
  refine ⟨r, hr, fun n ω => (M (r n) ω).1, D, ?_, hD, ?_⟩
  · intro n
    let _ := boltzmannProbability (p (r n)) (hp (r n))
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    exact measurePreserving_fst.comp (hM (r n))
  · filter_upwards [hfloor] with ω hw
    intro u hu
    have hh := hw u hu
    have heq : (fun n => natFloorPath (v (r n)) (w (r n) ω u)) =
        fun n (t : ℝ≥0) =>
          ((A.cycle (M (r n) ω).1 u ⌊(p (r n) : ℝ) ^ (3 / 2 : ℝ) * t⌋₊).length : ℝ) / p (r n) := by
      funext n t
      simp only [v, w, natFloorPath, twigRate_eq (hp (r n))]
    rwa [heq] at hh

end PlanarMapsGrowthFragmentations.Corollary18Node
