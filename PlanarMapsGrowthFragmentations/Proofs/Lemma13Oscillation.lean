/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13StoppedPerimeter

/-!
# Uniform expected oscillation of the stopped perimeter
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- Maximum displacement from the block's initial stopped perimeter. The perimeter
oscillation on the same block is at most twice this quantity. -/
noncomputable def perimeterDisplacement (A : PeelingAlgorithm) (b : ℝ) (s l : ℕ) :
    Triangulation → ℝ :=
  blockMaximum (fun j T => (stoppedPerimeter A b (s + j) T : ℝ) -
    stoppedPerimeter A b s T) l

theorem perimeterDisplacement_nonneg (A : PeelingAlgorithm) (b : ℝ) (s l : ℕ)
    (T : Triangulation) : 0 ≤ perimeterDisplacement A b s l T :=
  blockMaximum_nonneg _ _ _

theorem measurable_perimeterDisplacement {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (s l : ℕ) : Measurable (perimeterDisplacement A b s l) := by
  let c : ℕ → ℝ := fun m => m
  exact measurable_blockMaximum (fun j =>
    ((measurable_of_countable c).comp (measurable_stoppedPerimeter hA b (s + j))).sub
      ((measurable_of_countable c).comp (measurable_stoppedPerimeter hA b s))) l

/-- The largest stopped perimeter minus the smallest, including both block endpoints. -/
noncomputable def perimeterOscillation (A : PeelingAlgorithm) (b : ℝ) (s l : ℕ)
    (T : Triangulation) : ℝ :=
  let P := fun j => stoppedPerimeter A b (s + j) T
  (((Finset.range (l + 1)).sup' Finset.nonempty_range_add_one P : ℕ) : ℝ) -
    (((Finset.range (l + 1)).inf' Finset.nonempty_range_add_one P : ℕ) : ℝ)

/-- Oscillation is nonnegative and at most twice the displacement from the start. -/
theorem perimeterOscillation_bounds (A : PeelingAlgorithm) (b : ℝ) (s l : ℕ) (T : Triangulation) :
    0 ≤ perimeterOscillation A b s l T ∧
      perimeterOscillation A b s l T ≤ 2 * perimeterDisplacement A b s l T := by
  let J := Finset.range (l + 1)
  have hJ : J.Nonempty := Finset.nonempty_range_add_one
  let P j := stoppedPerimeter A b (s + j) T
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_inf' hJ P
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup' hJ P
  change 0 ≤ ((J.sup' hJ P : ℕ) : ℝ) - J.inf' hJ P ∧ _
  have he : perimeterOscillation A b s l T = (P k : ℝ) - P j := by
    change ((J.sup' hJ P : ℕ) : ℝ) - J.inf' hJ P = _
    rw [hj', hk']
  have hpos : P j ≤ P k := hj'.symm.trans_le (Finset.inf'_le P hk)
  refine ⟨sub_nonneg.mpr (by rw [hj', hk']; exact_mod_cast hpos), ?_⟩
  let X j T := (stoppedPerimeter A b (s + j) T : ℝ) - stoppedPerimeter A b s T
  have h₁ := le_blockMaximum X (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) T
  have h₂ := le_blockMaximum X (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) T
  change |(P j : ℝ) - stoppedPerimeter A b s T| ≤ perimeterDisplacement A b s l T at h₁
  change |(P k : ℝ) - stoppedPerimeter A b s T| ≤ perimeterDisplacement A b s l T at h₂
  rw [he]
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

private theorem measurable_perimeterOscillation {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (s l : ℕ) : Measurable (perimeterOscillation A b s l) := by
  let P j := stoppedPerimeter A b (s + j)
  let c : ℕ → ℝ := fun m => m
  have hc : Measurable c := measurable_of_countable _
  have hhi : Measurable (fun T => (Finset.range (l + 1)).sup' Finset.nonempty_range_add_one
      (fun j => P j T)) :=
    Finset.measurable_range_sup'' fun j _ => measurable_stoppedPerimeter hA b (s + j)
  have hlo : Measurable (fun T => (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one
      (fun j => P j T)) :=
    Finset.measurable_range_sup'' (α := ℕᵒᵈ) (fun j _ => measurable_stoppedPerimeter hA b (s + j))
  exact (hc.comp hhi).sub (hc.comp hlo)

/-- A displacement bound uniform over block starts, with arbitrarily small slope in the
block length. Twice this bound controls the expected block oscillation. -/
theorem integral_perimeterDisplacement_le :
    ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧ ∃ M : ℕ,
      ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p → ∀ {b : ℝ}, 2 ≤ b →
        (M : ℝ) ≤ b → ∀ s l : ℕ, 0 < l →
          Integrable (perimeterDisplacement A b s l) (boltzmann p) ∧
          (∫ T, perimeterDisplacement A b s l T ∂boltzmann p) ≤ η * l + D := by
  intro η hη
  let θ := η / 3
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨B, M, hB, hmean, htail⟩ := truncatedPerimeterDrift_and_tail_le partitionFunction θ hθ
  refine ⟨(2 * (B : ℝ)) ^ 3 / θ ^ 2, by positivity, M, ?_⟩
  intro A hA p hp b hb hMb s l hl
  let := boltzmannProbability p hp
  let X := blockPerimeterMartingale A b B s
  let R i T := |stoppedPerimeterTail A b B (s + i) T|
  let V T := ∑ j ∈ Finset.range l, R j T
  have hX := martingale_blockPerimeter hA hp hb hB s
  have h0 : X 0 = 0 := by ext T; simp [X, blockPerimeterMartingale]
  have hstep (i : ℕ) (T : Triangulation) : |X (i + 1) T - X i T| ≤ 2 * (B : ℝ) := by
    change |blockPerimeterMartingale A b B s (i + 1) T -
      blockPerimeterMartingale A b B s i T| ≤ _
    rw [blockPerimeterMartingale_succ_sub]
    refine (abs_sub ..).trans ?_
    linarith [abs_stoppedClippedJump_le A b B (s + i) T,
      abs_stoppedPerimeterDrift_le (A := A) hb hB (s + i) T]
  have hD (i : ℕ) (T : Triangulation) : |stoppedPerimeterDrift A b B i T| ≤ θ := by
    by_cases hT : T ∈ aboveCutoff A b i
    · rw [stoppedPerimeterDrift, indicator_of_mem hT]
      exact hmean _ (by exact_mod_cast hMb.trans (hT i le_rfl).le)
    · rw [stoppedPerimeterDrift, indicator_of_notMem hT, abs_zero]
      exact hθ.le
  have hR (i : ℕ) := integral_abs_stoppedPerimeterTail hA hp hb hB hθ.le htail (s + i)
  have hVI : Integrable V (boltzmann p) :=
    integrable_finsetSum _ fun i _ => (hR i).1
  have hV : (∫ T, V T ∂boltzmann p) ≤ θ * l := by
    unfold V
    rw [integral_finsetSum _ (fun i _ => (hR i).1)]
    calc
      _ ≤ ∑ _i ∈ Finset.range l, θ := Finset.sum_le_sum fun i _ => (hR i).2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hXI := integrable_blockMaximum (fun i => (hX.stronglyMeasurable i).measurable.le
    ((blockRootFiltration hA s).le i)) hX.integrable l
  have htel (i : ℕ) (T : Triangulation) :
      (stoppedPerimeter A b (s + i) T : ℝ) - stoppedPerimeter A b s T =
        X i T + (∑ j ∈ Finset.range i, stoppedPerimeterDrift A b B (s + j) T) +
          ∑ j ∈ Finset.range i, stoppedPerimeterTail A b B (s + j) T := by
    induction i with
    | zero => simp [X, blockPerimeterMartingale]
    | succ i ih =>
      have hh := stoppedPerimeter_succ_sub A b B (s + i) T
      have hx := blockPerimeterMartingale_succ_sub A b B s i T
      change X (i + 1) T - X i T = _ at hx
      simp only [← Nat.add_assoc, Finset.sum_range_succ]
      linarith
  have hpath (T : Triangulation) : perimeterDisplacement A b s l T ≤
      blockMaximum X l T + θ * l + V T := by
    apply (Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr
    intro i hi
    have hil : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    dsimp only
    rw [htel i T]
    have hsum : |∑ j ∈ Finset.range i, stoppedPerimeterDrift A b B (s + j) T| ≤ θ * l := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _j ∈ Finset.range i, θ := Finset.sum_le_sum fun j _ => hD (s + j) T
        _ = θ * i := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hil) hθ.le
    have htail' : |∑ j ∈ Finset.range i, stoppedPerimeterTail A b B (s + j) T| ≤ V T :=
      (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hil)
          (fun _ _ _ => abs_nonneg _))
    exact (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (le_blockMaximum X hil T) hsum)) htail')
  have hUI : Integrable (fun T => blockMaximum X l T + θ * l + V T) (boltzmann p) :=
    (hXI.add (integrable_const _)).add hVI
  have hI : Integrable (perimeterDisplacement A b s l) (boltzmann p) :=
    hUI.mono' (measurable_perimeterDisplacement hA b s l).aestronglyMeasurable
      (ae_of_all _ fun T => by
        rw [Real.norm_eq_abs, abs_of_nonneg (perimeterDisplacement_nonneg A b s l T)]
        exact hpath T)
  refine ⟨hI, (integral_mono hI hUI hpath).trans ?_⟩
  rw [integral_add (f := fun T => blockMaximum X l T + θ * l) (g := V)
    (hXI.add (integrable_const _)) hVI,
    integral_add (f := blockMaximum X l) (g := fun _ => θ * l) hXI (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have hh := integral_blockMaximum_le hX h0 (by positivity : 0 ≤ 2 * (B : ℝ)) hstep hl hθ
  dsimp only [θ] at hh hV ⊢
  linarith

/-- If the block length tends to infinity, the expected stopped perimeter oscillation
divided by block length vanishes uniformly over all block starts. -/
theorem eventually_integral_perimeterOscillation_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {ε : ℝ} (hε : 0 < ε) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ s : ℕ,
      (∫ T, perimeterOscillation A (ε * p) s (l p) T ∂boltzmann p) ≤ η * l p := by
  obtain ⟨D, _, M, h⟩ := integral_perimeterDisplacement_le (η / 4) (by positivity)
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb := hcast.const_mul_atTop hε
  have hL : Tendsto (fun p => (l p : ℝ)) atTop atTop := hcast.comp hl
  filter_upwards [eventually_ge_atTop (1 : ℕ), hb.eventually_ge_atTop 2,
    hb.eventually_ge_atTop (M : ℝ), hl.eventually_ge_atTop (1 : ℕ),
    hL.eventually_ge_atTop (4 * D / η)] with p hp hb2 hbM hLp hD
  intro s
  obtain ⟨hI, he⟩ := h hA hp hb2 hbM s (l p) hLp
  have hf := hI.const_mul 2
  have hO : Integrable (perimeterOscillation A (ε * p) s (l p)) (boltzmann p) :=
    hf.mono' (measurable_perimeterOscillation hA (ε * p) s (l p)).aestronglyMeasurable
      (ae_of_all _ fun T => by
        have hh := perimeterOscillation_bounds A (ε * p) s (l p) T
        rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
        exact hh.2)
  calc
    _ ≤ ∫ T, 2 * perimeterDisplacement A (ε * p) s (l p) T ∂boltzmann p :=
      integral_mono hO hf (fun T => (perimeterOscillation_bounds A (ε * p) s (l p) T).2)
    _ = 2 * (∫ T, perimeterDisplacement A (ε * p) s (l p) T ∂boltzmann p) := integral_const_mul ..
    _ ≤ _ := by
      have hh := (div_le_iff₀ hη).mp hD
      linarith only [hh, he]

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
