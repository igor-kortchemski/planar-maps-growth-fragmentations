/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19PathwiseSampling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Occupation
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BoltzmannCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Diagonal
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19StoppedClocks
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19LiveClock
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19LiveCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19ClockErrors
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19MatchedSplits
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Arrival
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19CareerTail
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19MatchedCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19CommonJumps
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Synchronization
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockBirth
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockMatchedBirth
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockJumps
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockSampling
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockTwig
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockTransport
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitArrayLaw
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Absolute-height convergence and its coupling inputs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- At the root, Corollary 18 gives convergence at absolute heights directly. -/
theorem tendstoInLaw_sizeAtHeight_root (h18 : RelativeHeightInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) :
    TendstoInLaw atTop boltzmann
      (fun p T t => (A.sizeAtHeight T [] ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ
      (fun ω t => cellAt (1 / 2) (2 * tTri / aTri) (ξ ω) [] t) := by
  let F : Finset Ulam := {[]}
  let j : F := ⟨[], Finset.mem_singleton_self _⟩
  have h := (h18 A hA Ω μ ξ hξ F)
  have heval : Continuous (fun x : F → ℝ => x j) := continuous_apply j
  have hroot :
      TendstoInLaw atTop boltzmann
        (fun p T t => (A.relativeSize T [] ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ
        (fun ω => cell (1 / 2) (2 * tTri / aTri) (ξ ω) []) := by
    refine ⟨fun n => ⟨fun t => heval.measurable.comp_aemeasurable ((h.1 n).1 t),
        aemeasurable_const⟩,
      ⟨fun t => heval.measurable.comp_aemeasurable (h.2.1.1 t), aemeasurable_const⟩,
      fun n => (h.2.2.1 n).mono fun _ hn => hn.continuous_comp heval,
      h.2.2.2.1.mono fun _ hn => hn.continuous_comp heval, ?_⟩
    rintro Φ hΦ ⟨C, hC⟩ hcont
    exact h.2.2.2.2 (fun z => Φ (fun t => z.1 t j, ()))
      (hΦ.comp ((measurable_pi_iff.mpr fun t =>
        (heval.measurable.comp (measurable_pi_apply t)).comp measurable_fst).prodMk
        measurable_const)) ⟨C, fun _ => hC _⟩
      (fun f g _ _ hf hg hfg _ =>
        hcont _ _ _ _ (fun n => (hf n).continuous_comp heval) (hg.continuous_comp heval)
          (hfg.comp_continuous hg heval) tendsto_const_nhds)
  simpa only [Twigs.relativeSize_nil PeelingD2.reachableRegions hA,
    cellAt, birthTime, zero_le, ↓reduceIte, ENNReal.toNNReal_zero, tsub_zero] using hroot

/-- Each ranked split within the finite family gives two large sampled jumps at the same actual
birth layer, and that layer converges to the limiting split time. -/
def HasSharedBirthJumps (A : PeelingAlgorithm) (p : ℕ → ℕ) (T : ℕ → Triangulation)
    (γ : ℝ) (a : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (F : Finset Ulam) : Prop :=
  ∀ (u : Ulam) (j : ℕ) (s : ℝ≥0), u ∈ F → j :: u ∈ F →
    IsRankedJump (cell γ a y u) j s →
    let z (n : ℕ) := ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / NNReal.sqrt (p n)
    ∃ ε : ℝ, 0 < ε ∧ Tendsto z atTop (𝓝 ((birthTime γ a y u).toNNReal + s)) ∧
      ∀ᶠ n in atTop, ∀ v ∈ ({u, j :: u} : Finset Ulam), ε <
        |drop (fun t => (A.sizeAtHeight (T n) v ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n) (z n)|

/-- The synchronized mother and daughter clocks give the two macroscopic drops
at the actual split layer. -/
theorem hasSharedBirthJumps_of_matched_clocks {A : PeelingAlgorithm}
    {p : ℕ → ℕ} {T : ℕ → Triangulation} {γ : ℝ} {a : ℝ≥0}
    {y : Ulam → ℝ≥0 → ℝ} (ha : 0 < a) (hy : CellLaw.Measurable.RegularCellDrivers γ y)
    (F : Finset Ulam)
    (hmatch : ∀ (u : Ulam) (j : ℕ) (s : ℝ≥0), u ∈ F → j :: u ∈ F →
      IsRankedJump (cell γ a y u) j s →
      let b := (birthTime γ a y u).toNNReal + s
      let z (n : ℕ) := ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / NNReal.sqrt (p n)
      Tendsto z atTop (𝓝 b) ∧ ∀ v ∈ ({u, j :: u} : Finset Ulam),
        ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0,
          (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t =>
            (A.sizeAtHeight (T n) v ⌊√(p n : ℝ) * c n t⌋₊ : ℝ) / p n)
            (cellAt γ a y v) atTop (Set.Iic R)) ∧ ∀ᶠ n in atTop, c n b = z n) :
    HasSharedBirthJumps A p T γ a y F := by
  intro u j s hu hj hs
  let b := (birthTime γ a y u).toNNReal + s
  let z (n : ℕ) := ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / NNReal.sqrt (p n)
  change ∃ ε : ℝ, 0 < ε ∧ Tendsto z atTop (𝓝 b) ∧ _
  obtain ⟨hz, hclock⟩ := hmatch u j s hu hj hs
  have hs₀ : 0 < s := pos_of_ne_zero (by
    rintro rfl
    have hh := hs.1
    simp [drop, leftLim_eq_of_isBot isBot_zero] at hh)
  have hc := Lemma17Node.cell_has_regular_path ha hy u
  have hd := Lemma17Node.cell_has_regular_path ha hy (j :: u)
  have hmother : 0 < |drop (cellAt γ a y u) b| := by
    rw [cellAt_eq_fromBirth ha hy, drop_fromBirth_of_lt hc.2.1
      (lt_add_of_pos_right _ hs₀), add_tsub_cancel_left]
    exact (abs_pos.mpr hs.1.ne')
  have hdaughter : 0 < |drop (cellAt γ a y (j :: u)) b| := by
    obtain ⟨R, _, _, h0, _⟩ := hc.2.2.2.1
    have hb : (birthTime γ a y (j :: u)).toNNReal = b := by
      rw [birthTime, birthAge, LampertiPath.jumpTime_of_isRankedJump hc.2.1 h0 hs,
        ENNReal.toNNReal_add (birthTime_ne_top ha hy u) ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
    have hb₀ : 0 < b := hs₀.trans_le (le_add_self : s ≤ b)
    rw [cellAt_eq_fromBirth ha hy, hb, drop_fromBirth_at hb₀]
    simpa only [abs_neg] using abs_pos.mpr hd.1.ne'
  let ε := min |drop (cellAt γ a y u) b| |drop (cellAt γ a y (j :: u)) b| / 2
  have hε : 0 < ε := half_pos (lt_min hmother hdaughter)
  refine ⟨ε, hε, hz, ?_⟩
  have hlarge (v : Ulam) (hv : v ∈ ({u, j :: u} : Finset Ulam)) :
      ∀ᶠ n in atTop, ε < |drop (fun t =>
        (A.sizeAtHeight (T n) v ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n) (z n)| := by
    obtain ⟨c, hc, hcz⟩ := hclock v hv
    have hg : IsCadlag (cellAt γ a y v) := by
      rw [cellAt_eq_fromBirth ha hy]
      exact isCadlag_fromBirth _ (Lemma17Node.cell_has_regular_path ha hy v).2.1
    have hlim := tendsto_drop_of_clock (fun n =>
      K4Clocks.isCadlag_natFloorPath _ (Real.sqrt_nonneg (p n : ℝ))
        (fun i => (A.sizeAtHeight (T n) v i : ℝ) / p n)) hg hc hcz
    apply hlim.abs.eventually_const_lt
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (half_lt_self (lt_min hmother hdaughter)).trans_le (min_le_left _ _)
    · rw [Finset.mem_singleton.mp hv]
      exact (half_lt_self (lt_min hmother hdaughter)).trans_le (min_le_right _ _)
  filter_upwards [hlarge u (by simp), hlarge (j :: u) (by simp)] with n hm hd v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hm
  · rwa [Finset.mem_singleton.mp hv]

/-- A coupled finite family closes under the absolute sampling rule when its
ancestral peeling paths are available. -/
theorem coupledFamily_sizeAtHeight {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : ℕ → Triangulation} {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {y : Ulam → ℝ≥0 → ℝ}
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y)
    (F G : Finset Ulam) (hFG : F ⊆ G) (hG : ∀ j u, j :: u ∈ G → u ∈ G)
    (D : ∀ u ∈ G, CoupledTwig A T p y u)
    (hlegal : ∀ u n k, Lemma17Node.LegalMark (Lemma17Node.mapCareers A (T n) u k).1
      (Lemma17Node.mapCareers A (T n) u (k + 1)).1 (Lemma17Node.mapCareers A (T n) u k).2) :
    (∀ u ∈ F, J1Tendsto (fun n t =>
      (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
      (cellAt (1 / 2) (2 * tTri / aTri) y u)) ∧
    HasSharedBirthJumps A p T (1 / 2) (2 * tTri / aTri) y F := by
  classical
  have hRank (u : Ulam) (j : ℕ) :
      ∃ s, IsRankedJump (cell (3 / 2) (2 * tTri) y u) j s := by
    have h := Lemma17Node.cell_has_regular_path Proposition12Node.peelingSpeed_pos hy u
    obtain ⟨V, _, _, h0, _⟩ := h.2.2.2.1
    exact LampertiPath.exists_isRankedJump h.2.1 h0 h.2.2.2.2.2 j
  have B : ∀ u ∈ G, CoupledBirth A T p y u := by
    intro u
    induction u with
    | nil =>
      intro _
      have hzero (n : ℕ) : absoluteHeight A (T n) [] 0 = 0 := by
        rw [absoluteHeight_eq hA (by rw [Twigs.minOn_start_nil]; simp),
          Twigs.minOn_start_nil, ENat.toNat_zero]
      exact ⟨by simpa only [hzero, Nat.cast_zero, zero_div, birthTime, ENNReal.toNNReal_zero]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0)) atTop (𝓝 0)),
        by simp [birthLayer, birthTime], by simp [birthLayer]⟩
    | cons j u ih =>
      intro hu
      have hv := hG j u hu
      obtain ⟨s, hs⟩ := hRank u j
      obtain ⟨k, hk, hm, ht⟩ := (D u hv).split j s hs
      exact (D u hv).daughter_birth hA htop (ih hv) hy hy' hs hk
        (eventually_minOn_ne_top_of_mark hs.1 hm (hlegal u)) ht
  have hcoord (u : Ulam) (hu : u ∈ G) :
      J1Tendsto (fun n t => (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
        (cellAt (1 / 2) (2 * tTri / aTri) y u) := by
    cases u with
    | nil => exact (D [] hu).sample_root hA htop (B [] hu) hy hy'
    | cons j u =>
      have hv := hG j u hu
      obtain ⟨s, hs⟩ := hRank u j
      obtain ⟨k, hk, hm, ht⟩ := (D u hv).split j s hs
      obtain ⟨e, he, hj, _⟩ := (D u hv).sample_daughter hA htop (B u hv) (D (j :: u) hu)
        (B (j :: u) hu) hy hy' hs hk (eventually_minOn_ne_top_of_mark hs.1 hm (hlegal u)) ht
      exact ⟨e, he, hj⟩
  refine ⟨fun u hu => hcoord u (hFG hu), ?_⟩
  apply hasSharedBirthJumps_of_matched_clocks height_speed_pos hy' F
  intro u j s hu hv hs
  have huG := hFG hu
  have hvG := hFG hv
  obtain ⟨s', hs'⟩ := hRank u j
  obtain ⟨k, hk, hm, ht⟩ := (D u huG).split j s' hs'
  have hf := eventually_minOn_ne_top_of_mark hs'.1 hm (hlegal u)
  have hc := Lemma17Node.cell_has_regular_path height_speed_pos hy' u
  obtain ⟨V, _, _, h0, _⟩ := hc.2.2.2.1
  have hbornTime : (birthTime (1 / 2) (2 * tTri / aTri) y (j :: u)).toNNReal =
      (birthTime (1 / 2) (2 * tTri / aTri) y u).toNNReal + s := by
    rw [birthTime, birthAge, LampertiPath.jumpTime_of_isRankedJump hc.2.1 h0 hs,
      ENNReal.toNNReal_add (birthTime_ne_top height_speed_pos hy' u) ENNReal.coe_ne_top,
      ENNReal.toNNReal_coe]
  rw [← hbornTime]
  refine ⟨(B (j :: u) hvG).layer, ?_⟩
  intro v hv'
  rcases Finset.mem_insert.mp hv' with rfl | hv'
  · obtain ⟨e, he, hpath⟩ := hcoord v huG
    let x := cellAt (1 / 2) (2 * tTri / aTri) y v
    have hx : IsCadlag x := by
      dsimp only [x]
      rw [cellAt_eq_fromBirth height_speed_pos hy']
      exact isCadlag_fromBirth _ hc.2.1
    have hd := (D v huG).sample_mother_drop hA htop (B v huG) hy hs' hk hf hm ht (hlegal v)
    have hδ : 0 < drop (cell (3 / 2) (2 * tTri) y v) s' / 2 := half_pos hs'.1
    have hlarge := (hd.abs.eventually_const_lt
      (show drop (cell (3 / 2) (2 * tTri) y v) s' / 2 <
          |drop (cell (3 / 2) (2 * tTri) y v) s'| by
        rw [abs_of_pos hs'.1]
        exact half_lt_self hs'.1))
    exact ⟨e, hpath, eventually_clock_eq_of_jump
      (fun n => K4Clocks.isCadlag_natFloorPath _ (Real.sqrt_nonneg (p n : ℝ))
        (fun i => (A.sizeAtHeight (T n) v i : ℝ) / p n)) hx he hpath
      (B (j :: v) hvG).layer hδ hlarge⟩
  · have hve : v = j :: u := Finset.mem_singleton.mp hv'
    subst v
    obtain ⟨e, _, hj, he⟩ := (D u huG).sample_daughter hA htop (B u huG) (D (j :: u) hvG)
      (B (j :: u) hvG) hy hy' hs' hk hf ht
    exact ⟨e, hj, he⟩

/-- Given the coordinate limits and the transported ranked splits, the absolute paths of a finite
set of twigs converge with one clock. The two large sampled jumps must be at the actual birth
layer of the daughter. -/
theorem j1Tendsto_sizeAtHeight_finset_of_activation {A : PeelingAlgorithm}
    {p : ℕ → ℕ} {T : ℕ → Triangulation} {γ : ℝ} {a : ℝ≥0}
    {y : Ulam → ℝ≥0 → ℝ} (ha : 0 < a) (hy : CellLaw.Measurable.RegularCellDrivers γ y)
    (F : Finset Ulam)
    (hsep : ∀ u v : Ulam, u ≠ v → ∀ s t,
      0 < drop (cell γ a y u) s → 0 < drop (cell γ a y v) t →
      (birthTime γ a y u).toNNReal + s ≠ (birthTime γ a y v).toNNReal + t)
    (hcoord : ∀ u ∈ F, J1Tendsto
      (fun n t => (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n) (cellAt γ a y u))
    (hmark : HasSharedBirthJumps A p T γ a y F) :
    J1Tendsto (fun n t (u : F) => (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
      (fun t (u : F) => cellAt γ a y u t) := by
  classical
  by_cases hempty : Nonempty F
  · let _ := hempty
    apply j1Tendsto_pi_of_shared_activation (I := ↥F)
      (f := fun u n t => (A.sizeAtHeight (T n) u ⌊√(p n : ℝ) * t⌋₊ : ℝ) / p n)
      (g := fun u => cellAt γ a y u)
    · intro u n
      exact K4Clocks.isCadlag_natFloorPath _ (Real.sqrt_nonneg (p n : ℝ))
        (fun r => (A.sizeAtHeight (T n) u r : ℝ) / p n)
    · intro u
      rw [cellAt_eq_fromBirth ha hy]
      exact isCadlag_fromBirth _ (Lemma17Node.cell_has_regular_path ha hy u).2.1
    · exact fun u => hcoord u u.property
    · intro u v t huv hu hv
      have hne : (u : Ulam) ≠ v := fun h => huv (Subtype.ext h)
      obtain ⟨j, s, h | h⟩ := common_drop_cellAt ha hy hsep hne hu hv
      · obtain ⟨he, hjs, rfl⟩ := h
        obtain ⟨ε, hε, hz, hj⟩ := hmark u j s u.property (he ▸ v.property) hjs
        refine ⟨_, ε, hε, hz, hj.mono fun n hn => ⟨?_, ?_⟩⟩
        · exact hn u (by simp)
        · exact hn v (by simp [he])
      · obtain ⟨he, hjs, rfl⟩ := h
        obtain ⟨ε, hε, hz, hj⟩ := hmark v j s v.property (he ▸ u.property) hjs
        refine ⟨_, ε, hε, hz, hj.mono fun n hn => ⟨?_, ?_⟩⟩
        · exact hn u (by simp [he])
        · exact hn v (by simp)
  · let _ : IsEmpty F := not_nonempty_iff.mp hempty
    have hsub : Subsingleton (F → ℝ) := inferInstance
    refine ⟨fun _ => OrderIso.refl _, ?_, ?_⟩
    · rw [Metric.tendstoUniformly_iff]
      exact fun _ h => Eventually.of_forall fun _ t => by simpa using h
    · intro R
      simp only [Metric.tendstoUniformlyOn_iff, dist_eq_zero.mpr (hsub.elim _ _)]
      exact fun _ h => Eventually.of_forall fun _ _ _ => h

/-- The passage from coupled trajectories to the law of a finite family at absolute heights.
The coupling inputs are the coordinate limits and the large jumps at the actual birth layers. -/
theorem tendstoInLaw_absoluteFamily_of_coupled_subseq
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ) {γ : ℝ} (hγ : 0 < γ)
    {a : ℝ≥0} (ha : 0 < a) (A : PeelingAlgorithm) (hA : A.IsLayers) (F : Finset Ulam)
    (hCouple : ∀ p : ℕ → ℕ, StrictMono p →
      ∃ (m : ℕ → ℕ) (_ : StrictMono m) (T : ℕ → (unitInterval × Ω) → Triangulation),
        let P := (volume : Measure unitInterval).prod μ
        (∀ n, MeasurePreserving (T n) P (boltzmann (p (m n)))) ∧
        ∀ᵐ w ∂P,
          (∀ u ∈ F, J1Tendsto (fun n t =>
            (A.sizeAtHeight (T n w) u ⌊√(p (m n) : ℝ) * t⌋₊ : ℝ) / p (m n))
            (cellAt γ a (ξ w.2) u)) ∧
          HasSharedBirthJumps A (p ∘ m) (fun n => T n w) γ a (ξ w.2) F) :
    TendstoInLaw atTop boltzmann
      (fun p T t (u : F) => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ
      (fun ω t (u : F) => cellAt γ a (ξ ω) u t) := by
  let Y (p : ℕ) (T : Triangulation) (t : ℝ≥0) (u : F) :=
    (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p
  let Z (ω : Ω) (t : ℝ≥0) (u : F) := cellAt γ a (ξ ω) u t
  have hYP (p : ℕ) : AEPath (boltzmann p) (Y p) := by
    refine ⟨fun t => AEMeasurable.of_eval fun u => ?_, ae_of_all _ fun T => ?_⟩
    · have hcast : Measurable (fun n : ℕ => (n : ℝ) / p) := measurable_of_countable _
      exact hcast.comp_aemeasurable (aemeasurable_sizeAtHeight A hA p u ⌊√(p : ℝ) * t⌋₊)
    · exact Lemma17Node.isCadlag_pi_paths fun u =>
        K4Clocks.isCadlag_natFloorPath _ (Real.sqrt_nonneg (p : ℝ))
          (fun r => (A.sizeAtHeight T u r : ℝ) / p)
  have hreg := CellLaw.Driving.ae_regularCellDrivers hξ hγ
  have hZ : AEPath μ Z := by
    refine ⟨fun t => AEMeasurable.of_eval fun u =>
      CellLaw.Driving.aemeasurable_cellAt_apply hξ hγ ha u t, ?_⟩
    filter_upwards [hreg] with ω hw
    apply Lemma17Node.isCadlag_pi_paths
    intro u
    rw [cellAt_eq_fromBirth ha hw]
    exact isCadlag_fromBirth _ (Lemma17Node.cell_has_regular_path ha hw u).2.1
  apply tendstoInLawJoint_of_subseq hYP (fun _ => aemeasurable_const) hZ aemeasurable_const
  intro p hp
  obtain ⟨m, hm, T, hT, hconv⟩ := hCouple p hp
  refine ⟨m, hm, ?_⟩
  let P := (volume : Measure unitInterval).prod μ
  have hW : MeasurePreserving (Prod.snd : unitInterval × Ω → Ω) P μ := measurePreserving_snd
  have hY' (n : ℕ) : AEPath P (fun w => Y (p (m n)) (T n w)) := by
    refine ⟨fun t => ((hYP (p (m n))).1 t).comp_quasiMeasurePreserving
      (hT n).quasiMeasurePreserving, (hT n).quasiMeasurePreserving.ae (hYP (p (m n))).2⟩
  have hZ' : AEPath P (fun w : unitInterval × Ω => Z w.2) := ⟨
    fun t => (hZ.1 t).comp_quasiMeasurePreserving hW.quasiMeasurePreserving,
    hW.quasiMeasurePreserving.ae hZ.2⟩
  have hcoupled : TendstoInLaw atTop (fun _ => P) (fun n w => Y (p (m n)) (T n w)) P
      (fun w => Z w.2) := by
    apply tendstoInLawJoint_of_ae_tendsto hY' (fun _ => aemeasurable_const) hZ' aemeasurable_const
    filter_upwards [hconv, hW.quasiMeasurePreserving.ae hreg,
      hW.quasiMeasurePreserving.ae (ae_no_common_absolute_positive_drop hξ hγ ha)] with
      w hw hregw hsep
    exact ⟨j1Tendsto_sizeAtHeight_finset_of_activation ha hregw F hsep hw.1 hw.2,
      tendsto_const_nhds⟩
  refine ⟨fun n => ⟨(hYP (p (m n))).1, aemeasurable_const⟩,
    ⟨hZ.1, aemeasurable_const⟩, fun n => (hYP (p (m n))).2, hZ.2, ?_⟩
  intro Φ hΦ hb hc
  have hsrc (n : ℕ) :
      (∫ w, Φ (Y (p (m n)) (T n w), ()) ∂P) =
        ∫ T, Φ (Y (p (m n)) T, ()) ∂boltzmann (p (m n)) := by
    have hh : AEStronglyMeasurable (fun T => Φ (Y (p (m n)) T, ())) (boltzmann (p (m n))) :=
      (hΦ.comp_aemeasurable ((hYP (p (m n))).aemeasurable.prodMk
        aemeasurable_const)).aestronglyMeasurable
    rw [← (hT n).map_eq] at hh ⊢
    exact (integral_map (hT n).measurable.aemeasurable hh).symm
  have hdst : (∫ w, Φ (Z w.2, ()) ∂P) = ∫ ω, Φ (Z ω, ()) ∂μ := by
    have hh : AEStronglyMeasurable (fun ω => Φ (Z ω, ())) μ :=
      (hΦ.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable
    rw [← hW.map_eq] at hh ⊢
    exact (integral_map hW.measurable.aemeasurable hh).symm
  simpa only [hsrc, hdst] using hcoupled.2.2.2.2 Φ hΦ hb hc

/-- Corollary 19 follows from the arbitrary-twig stopped-height approximation. -/
theorem corollary19_of_twigStoppedHeightApproximation :
    Corollary18Node.TwigStoppedHeightApproximation → Corollary19.{u} := by
  intro hApprox A hA Ω _ μ _ ξ hξ F
  classical
  let G := F.biUnion (fun u => u.tails.toFinset)
  have hFG : F ⊆ G := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr
      ((List.mem_tails u u).mpr List.suffix_rfl)⟩
  have hG (j : ℕ) (u : Ulam) (hu : j :: u ∈ G) : u ∈ G := by
    obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr
      ((List.mem_tails u v).mpr ((List.suffix_cons j u).trans
        ((List.mem_tails (j :: u) v).mp (List.mem_toFinset.mp huv))))⟩
  have hlaw := tendstoInLaw_absoluteFamily_of_coupled_subseq hξ
    (by norm_num : (0 : ℝ) < 1 / 2) height_speed_pos A hA F (by
      intro q hq
      let p (n : ℕ) := q (n + 1)
      have hp (n : ℕ) : 0 < p n := (Nat.zero_le _).trans_lt (hq (Nat.lt_succ_self n))
      have ht : Tendsto p atTop atTop :=
        hq.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
      obtain ⟨r, hr, T, hT, hh⟩ :=
        exists_coupledBoltzmann_live_clocks_and_matched hA hApprox hξ G p hp ht
      let P := (volume : Measure unitInterval).prod μ
      have hW : MeasurePreserving (Prod.snd : unitInterval × Ω → Ω) P μ := measurePreserving_snd
      have hy := hW.quasiMeasurePreserving.ae (CellLaw.Driving.ae_regularCellDrivers hξ
        (show (0 : ℝ) < 3 / 2 by norm_num))
      have hy' := hW.quasiMeasurePreserving.ae (CellLaw.Driving.ae_regularCellDrivers hξ
        (show (0 : ℝ) < 1 / 2 by norm_num))
      have hlegal : ∀ᵐ w ∂P, ∀ u n k,
          Lemma17Node.LegalMark (Lemma17Node.mapCareers A (T n w) u k).1
            (Lemma17Node.mapCareers A (T n w) u (k + 1)).1
            (Lemma17Node.mapCareers A (T n w) u k).2 :=
        ae_all_iff.mpr fun u => ae_all_iff.mpr fun n => (hT n).quasiMeasurePreserving.ae
          (ae_legal_mapCareer A hA (hp (r n)) u)
      refine ⟨fun n => r n + 1, fun _ _ h => Nat.succ_lt_succ (hr h), T, hT, ?_⟩
      filter_upwards [hh, hy, hy', hlegal] with w hw hy hy' hl
      have hfloor (n : ℕ) (t : ℝ≥0) := floor_twigRate_mul (hp (r n)) t
      have D (u : Ulam) (hu : u ∈ G) :
          Nonempty (CoupledTwig A (fun n => T n w) (p ∘ r) (ξ w.2) u) := by
        obtain ⟨hpeel, htail, z, hz, hx, hcenter, hsplit⟩ := hw u hu
        refine ⟨⟨z, hz, hx, hpeel, htail, ?_, hsplit⟩⟩
        intro R hR
        simpa only [Function.comp_apply, hfloor,
          Real.coe_sqrt, NNReal.coe_natCast] using hcenter R hR
      exact coupledFamily_sizeAtHeight hA (ht.comp hr.tendsto_atTop) hy hy' F G hFG hG
        (fun u hu => Classical.choice (D u hu)) hl)
  refine ⟨fun n => ⟨(hlaw.1 n).1, aemeasurable_const⟩,
    ⟨hlaw.2.1.1, aemeasurable_const⟩, hlaw.2.2.1, hlaw.2.2.2.1, ?_⟩
  intro Φ hΦ hb hc
  exact hlaw.2.2.2.2 (fun z => Φ (z.1, fun _ => ()))
    (hΦ.comp (measurable_fst.prodMk measurable_const))
    (let ⟨C, hC⟩ := hb; ⟨C, fun _ => hC _⟩)
    (fun f g _ _ hf hg hfg _ =>
      hc f g _ _ hf hg hfg tendsto_const_nhds)

end PlanarMapsGrowthFragmentations.Corollary19Node
