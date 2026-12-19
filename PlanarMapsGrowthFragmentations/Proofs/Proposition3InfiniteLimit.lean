/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteVolume
public import PlanarMapsGrowthFragmentations.Uipt.CountAsymptotics
public import PercolationLooptrees.Proofs.Shared.Enumeration

/-!
# Count ratios for the UIPT exploration law
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

/-- Each positive-perimeter census at positive volume has positive cardinality. -/
theorem count_pos {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    0 < (triangulations m p).ncard := by
  rw [← Nat.card_coe_set_eq]
  rw [Nat.card_congr (Enumeration.equivBGW m p) |>.symm]
  exact PercolationLooptrees.Proofs.Enumeration.w_pos m p hm hp

/-- The ratio of two positive-perimeter counts with a fixed volume shift. -/
theorem tendsto_count_ratio (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Tendsto (fun m : ℕ => ((triangulations (m - d) q).ncard : ℝ) /
      (triangulations m p).ncard) atTop (𝓝 (criticalWeight ^ d * C q / C p)) := by
  have hsub : Tendsto (fun m : ℕ => m - d) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + d, ?_⟩
    intro m hm
    omega
  have hq' := (UIPT.tendsto_count_ratio d q hq).comp hsub
  have hp' := UIPT.tendsto_count_ratio 0 p hp
  have hCp : 0 < C p := by
    unfold C
    have : 0 < (p : ℝ) := by exact_mod_cast hp
    positivity
  have hC₁ : 0 < C 1 := by unfold C; positivity
  have hp0 : criticalWeight ^ 0 * C p / C 1 ≠ 0 := by positivity
  have h := hq'.div hp' hp0
  have heq : (criticalWeight ^ d * C q / C 1) / (criticalWeight ^ 0 * C p / C 1) =
      criticalWeight ^ d * C q / C p := by
    simp only [pow_zero, one_mul]
    field_simp
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max d 1)] with m hm
  have hd : d ≤ m := (le_max_left _ _).trans hm
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  have hc : ((triangulations m 1).ncard : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (count_pos hm₁ le_rfl)).ne'
  simp only [Pi.div_apply, Function.comp_apply, Nat.sub_add_cancel hd, Nat.add_zero]
  exact div_div_div_cancel_right₀ hc _ _

/-- The shifted count ratio in the codomain of the filling probabilities. -/
theorem tendsto_count_ratio_ennreal (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Tendsto (fun m : ℕ => ((triangulations (m - d) q).ncard : ℝ≥0∞) /
      (triangulations m p).ncard) atTop (𝓝 (ENNReal.ofReal (criticalWeight ^ d * C q / C p))) := by
  apply (ENNReal.tendsto_ofReal (tendsto_count_ratio d p q hp hq)).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (count_pos hm hp)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

open Triangulation BoltzmannProbability RootStep PeelingD2

variable (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)

local notation "H" => A.explore T₀ n
local notation "I" => Fin (List.length (WithHoles.holes (A.explore T₀ n)))

/-- The measure-theoretic locality input for one free filling. The convergence is needed on
ball cylinders and on the entire filling space, and measurability on all measurable tests. -/
def MixedLocality : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)
    (j : Fin (A.explore T₀ n).holes.length) (ts : ℕ → Triangulation),
    (∀ i, Finite (ts i).Dart) →
    (∀ i : Fin (A.explore T₀ n).holes.length, i ≠ j →
      (ts i).perimeter = (A.explore T₀ n).holes[i].length) →
    (∀ B : Set Triangulation, MeasurableSet B → MeasurableSet (mixedEvent A T₀ n j ts B)) ∧
    ∀ μ, IsUIPT T₀.perimeter μ →
      ∀ B : Set Triangulation, B = univ ∨ B ∈ UIPT.cylinders →
      Tendsto (fun m => uniformLaw m T₀.perimeter (mixedEvent A T₀ n j ts B))
        atTop (𝓝 (μ (mixedEvent A T₀ n j ts B)))

/-- The coefficient of the free filling after passing to the local limit. -/
noncomputable def mixedCoefficient (j : I) (ts : ℕ → Triangulation) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalWeight ^ fixedVolume A T₀ n j ts *
    C (H).holes[j].length / C T₀.perimeter)

/-- Fixed-volume count ratios give the mass of a mixed event as soon as the uniform
probabilities in the ambient map and in the marked filling converge. -/
theorem mixedEvent_limit (hR : ReachableRegions) (hfin : FiniteLaw)
    (j : I) (ts : ℕ → Triangulation) (hts : ∀ i, Finite (ts i).Dart)
    (hper : ∀ i : I, i ≠ j → (ts i).perimeter = (H).holes[i].length)
    {B : Set Triangulation} (hB : MeasurableSet B)
    (hE : MeasurableSet (mixedEvent A T₀ n j ts B))
    {μ ν : Measure Triangulation} [IsFiniteMeasure ν]
    (hμ : Tendsto (fun m => uniformLaw m T₀.perimeter (mixedEvent A T₀ n j ts B))
      atTop (𝓝 (μ (mixedEvent A T₀ n j ts B))))
    (hν : Tendsto (fun m => uniformLaw m (H).holes[j].length B) atTop (𝓝 (ν B))) :
    μ (mixedEvent A T₀ n j ts B) = mixedCoefficient A T₀ n j ts * ν B := by
  let d := fixedVolume A T₀ n j ts
  let q := (H).holes[j].length
  let p := T₀.perimeter
  let a := mixedCoefficient A T₀ n j ts
  have hp : 1 ≤ p := T₀.perimeter_pos
  have hq : 1 ≤ q := by
    exact List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T₀ n)).nonempty
      _ (List.getElem_mem j.isLt))
  have hsub : Tendsto (fun m : ℕ => m - d) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + d, ?_⟩
    intro m hm
    omega
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hlim := (ENNReal.tendsto_mul (Or.inr (measure_ne_top ν B)) (Or.inr ha)).comp
    ((tendsto_count_ratio_ennreal d p q hp hq).prodMk_nhds (hν.comp hsub))
  apply tendsto_nhds_unique hμ (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop (d + 1)] with m hm
  have hdm : d + (m - d) = m := Nat.add_sub_of_le (by omega)
  have he := uniformLaw_mixedEvent A T₀ n hR hfin j ts hts hper (m - d)
    (count_pos (by omega) hq) B hB hE
  change uniformLaw (d + (m - d)) p (mixedEvent A T₀ n j ts B) =
    ((triangulations (m - d) q).ncard : ℝ≥0∞) / (triangulations (d + (m - d)) p).ncard *
      uniformLaw (m - d) q B at he
  rw [hdm] at he
  exact he.symm

/-- Uniform masses of the entire space are eventually one at positive perimeter. -/
theorem tendsto_uniformLaw_univ (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun m => uniformLaw m p univ) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [uniformLaw, Measure.smul_apply, smul_eq_mul, countingLaw_univ]
  exact (ENNReal.inv_mul_cancel (by exact_mod_cast (count_pos hm hp).ne')
    (ENNReal.natCast_ne_top _)).symm

/-- The marked filling of an input map, with a default when its hole is absent. -/
noncomputable def fillingAt (T : Triangulation) (i : ℕ) : Triangulation :=
  if h : ∃ t c, (A.explore T n).holes[i]? = some c ∧ T.IsFilling c t
    then h.choose else T₀

private theorem fillingAt_isFilling (hR : ReachableRegions) {T : Triangulation} {i : ℕ}
    {c : List T.Dart} (hc : (A.explore T n).holes[i]? = some c) :
    T.IsFilling c (fillingAt A T₀ n T i) := by
  obtain ⟨t, ht, -⟩ := exists_filling_unique hR (explore_reachable A T n)
    (List.mem_of_getElem? hc)
  let hex : ∃ u a, (A.explore T n).holes[i]? = some a ∧ T.IsFilling a u := ⟨t, c, hc, ht⟩
  rw [fillingAt, dite_eq_left hex]
  obtain ⟨a, ha, hta⟩ := hex.choose_spec
  rwa [Option.some.inj (ha.symm.trans hc)] at hta

/-- On the event prescribing the other fillings, a measurable test of the marked filling
is the corresponding mixed event. -/
theorem mixedEvent_eq_inter (hR : ReachableRegions) (j : I) (ts : ℕ → Triangulation)
    {B : Set Triangulation} (hB : MeasurableSet B) :
    mixedEvent A T₀ n j ts B = mixedEvent A T₀ n j ts univ ∩
      (fun T => fillingAt A T₀ n T j) ⁻¹' B := by
  ext T
  have hmarked (hT : (H).Same (A.explore T n)) :
      ∃ c, (A.explore T n).holes[j.val]? = some c := by
    have hj : j.val < (A.explore T n).holes.length := (same_hole_count hT) ▸ j.isLt
    exact ⟨_, List.getElem?_eq_getElem hj⟩
  constructor
  · intro hT
    obtain ⟨c, hc⟩ := hmarked hT.1
    obtain ⟨t, ht, hct⟩ := hT.2 j c hc
    have hmem : t ∈ B := by simpa using ht
    refine ⟨⟨hT.1, ?_⟩, (mem_iff_of_measurableSet hB
      (isFilling_unique hct (fillingAt_isFilling A T₀ n hR hc))).mp hmem⟩
    intro i d hd
    obtain ⟨u, hu, hdu⟩ := hT.2 i d hd
    by_cases hi : i = j.val
    · exact ⟨u, by simp [hi], hdu⟩
    · exact ⟨u, by simpa [hi] using hu, hdu⟩
  · rintro ⟨hT, hfill⟩
    refine ⟨hT.1, ?_⟩
    intro i c hc
    by_cases hi : i = j.val
    · subst i
      exact ⟨_, by simpa using (show fillingAt A T₀ n T j ∈ B from hfill),
        fillingAt_isFilling A T₀ n hR hc⟩
    · obtain ⟨u, hu, hdu⟩ := hT.2 i c hc
      exact ⟨u, by simpa [hi] using hu, hdu⟩

/-- With the local convergence input, the fixed classes of all but one filling determine
the complete marked filling measure in the UIPT. -/
theorem uipt_mixedEvent (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (j : I) (ts : ℕ → Triangulation) (hts : ∀ i, Finite (ts i).Dart)
    (hper : ∀ i : I, i ≠ j → (ts i).perimeter = (H).holes[i].length)
    {μ ν : Measure Triangulation} (hμ : IsUIPT T₀.perimeter μ)
    (hν : IsUIPT (H).holes[j].length ν) {B : Set Triangulation} (hB : MeasurableSet B) :
    μ (mixedEvent A T₀ n j ts B) = mixedCoefficient A T₀ n j ts * ν B := by
  let E := mixedEvent A T₀ n j ts univ
  let f : Triangulation → Triangulation := fun T =>
    if T ∈ E then fillingAt A T₀ n T j else T₀
  let a := mixedCoefficient A T₀ n j ts
  obtain ⟨hmeas, hlim⟩ := hlocal A T₀ n j ts hts hper
  have hE : MeasurableSet E := hmeas univ MeasurableSet.univ
  have hf (D : Set Triangulation) (hD : MeasurableSet D) :
      f ⁻¹' D = mixedEvent A T₀ n j ts D ∪ (if T₀ ∈ D then Eᶜ else ∅) := by
    rw [mixedEvent_eq_inter A T₀ n hR j ts hD]
    ext T
    by_cases hT : T ∈ E
    · simp [f, hT, E]
    · by_cases h₀ : T₀ ∈ D
      · simp [f, hT, h₀, E]
      · simp [f, hT, h₀, E]
  have hmf : Measurable f := by
    intro D hD
    rw [hf D hD]
    exact (hmeas D hD).union (by split <;> first | exact hE.compl | exact MeasurableSet.empty)
  have hmap (D : Set Triangulation) (hD : MeasurableSet D) :
      (μ.restrict E).map f D = μ (mixedEvent A T₀ n j ts D) := by
    rw [Measure.map_apply hmf hD, Measure.restrict_apply (hmf hD), hf D hD]
    congr 1
    rw [mixedEvent_eq_inter A T₀ n hR j ts hD]
    ext T
    by_cases hT : T ∈ E
    · by_cases h₀ : T₀ ∈ D <;> simp [hT, h₀, E]
    · simp [hT, E]
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  have : IsFiniteMeasure (a • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have hc : ∀ D : Set Triangulation, (D = univ ∨ D ∈ UIPT.cylinders) → MeasurableSet D →
      μ (mixedEvent A T₀ n j ts D) = a * ν D := by
    intro D hD hDm
    apply mixedEvent_limit A T₀ n hR hfin j ts hts hper hDm (hmeas D hDm) (hlim μ hμ D hD)
    rcases hD with rfl | ⟨r, V, rfl⟩
    · simpa only [measure_univ] using tendsto_uniformLaw_univ _ (by
        exact List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T₀ n)).nonempty
          _ (List.getElem_mem j.isLt)))
    · exact hν.2 r V
  have heq : (μ.restrict E).map f = a • ν := by
    refine ext_of_generate_finite _ UIPT.generateFrom_cylinders UIPT.isPiSystem_cylinders ?_ ?_
    · intro D hD
      rcases mem_insert_iff.mp hD with rfl | hD'
      · simp
      · have hm := MeasurableSpace.measurableSet_generateFrom hD'
        rw [hmap D hm, hc D (Or.inr hD') hm, Measure.smul_apply, smul_eq_mul]
    · rw [hmap univ MeasurableSet.univ, hc univ (Or.inl rfl) MeasurableSet.univ,
        Measure.smul_apply, smul_eq_mul]
  rw [← hmap B hB, heq, Measure.smul_apply, smul_eq_mul]

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
