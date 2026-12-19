/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClockGeometry
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13BoundaryLimit
public import PlanarMapsGrowthFragmentations.Layers.TwigDistance

/-!
# The clock estimate for a left-twig

We use the ambient scaling perimeter for the time mesh and the lower cutoff. The initial
perimeter of the twig enters only through the lower and upper bounds on its rescaled size.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry Twigs PeelingD2

/-- The peeling index capped at the first perimeter at or below the cutoff. -/
noncomputable def stoppedIndex (P : ℕ → ℕ) (b : ℝ) (N : ℕ) : ℕ :=
  if h : ∃ i, (P i : ℝ) ≤ b then min N (Nat.find h) else N

/-- The initial perimeter belongs to the prescribed compact interval after rescaling. -/
def BirthPerimeterIn (A : PeelingAlgorithm) (u : Ulam) (p : ℕ) (b B : ℝ)
    (T : Triangulation) : Prop :=
  b * p ≤ (A.cycle T u 0).length ∧ (A.cycle T u 0).length ≤ B * p

/-- The stopped mean-height increment centered by its accumulated drift. -/
noncomputable def centeredTwigHeight (A : PeelingAlgorithm) (T : Triangulation)
    (u : Ulam) (b : ℝ) (N : ℕ) : ℝ :=
  let P := fun i => (A.cycle T u i).length
  let i := stoppedIndex P b N
  meanHeight (A.cycle T u i) - meanHeight (A.cycle T u 0) -
    ∑ k ∈ Finset.range i, drift (P k) (highCount (A.cycle T u k))

/-- The visits before the cutoff to a cycle with fewer than `K` low or high vertices. -/
noncomputable def twigBoundaryVisits (A : PeelingAlgorithm) (T : Triangulation)
    (u : Ulam) (b : ℝ) (N K : ℕ) : ℕ :=
  let P := fun i => (A.cycle T u i).length
  let G := fun i => highCount (A.cycle T u i)
  ((Finset.range (stoppedIndex P b N)).filter (fun k => G k < K ∨ P k - G k < K)).card

/-- The maximal centered fluctuation estimate needed after selecting a ranked twig. -/
def TwigFluctuationEstimate : Prop :=
  ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (u : Ulam) (ε : ℝ), 0 < ε →
    ∀ (L : ℝ≥0) (r : ℝ), 0 < r → ∀ b B : ℝ, 0 < b → b ≤ B →
      Tendsto (fun p : ℕ => boltzmann p {T | BirthPerimeterIn A u p b B T ∧
        ∃ N ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
          r * √(p : ℝ) ≤ |centeredTwigHeight A T u (ε * p) N|}) atTop (𝓝 0)

/-- The boundary occupation estimate needed after selecting a ranked twig. -/
def TwigBoundaryEstimate : Prop :=
  ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (u : Ulam) (ε : ℝ), 0 < ε →
    ∀ (L : ℝ≥0) (K : ℕ) (r : ℝ), 0 < r → ∀ b B : ℝ, 0 < b → b ≤ B →
      Tendsto (fun p : ℕ => boltzmann p {T | BirthPerimeterIn A u p b B T ∧
        r * (p : ℝ) ^ (3 / 2 : ℝ) ≤
          twigBoundaryVisits A T u (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊ K}) atTop (𝓝 0)

/-- The discrete stopped reciprocal estimate underlying the height clock for Corollary 18.
The minimum is the absolute minimum on the cycle, centered at the twig's first cycle. -/
def TwigStoppedHeightApproximation : Prop :=
  ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (u : Ulam) (ε : ℝ), 0 < ε →
    ∀ (L : ℝ≥0) (δ : ℝ), 0 < δ → ∀ b B : ℝ, 0 < b → b ≤ B →
      Tendsto (fun p : ℕ => boltzmann p {T |
        BirthPerimeterIn A u p b B T ∧
        ∃ N ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
          let P := fun i => (A.cycle T u i).length
          let i := stoppedIndex P (ε * p) N
          let H := fun k => (minOn T.toRootedMap (A.cycle T u k)).toNat
          δ * √(p : ℝ) < |(H i : ℝ) - H 0 -
            (aTri : ℝ) * (∑ k ∈ Finset.range i, 1 / (P k : ℝ))|}) atTop (𝓝 0)

/-- The capped index is nondecreasing in the available number of peeling steps. -/
theorem stoppedIndex_mono (P : ℕ → ℕ) (b : ℝ) : Monotone (stoppedIndex P b) := by
  intro i j hij
  unfold stoppedIndex
  split
  · exact min_le_min_right _ hij
  · exact hij

/-- A later horizon includes all boundary visits from an earlier horizon. -/
theorem twigBoundaryVisits_mono (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (b : ℝ) (K : ℕ) : Monotone fun N => twigBoundaryVisits A T u b N K := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono
    (stoppedIndex_mono _ _ hij)))

/-- Every peel strictly before the capped index has perimeter above the cutoff. -/
theorem lt_perimeter_of_lt_stoppedIndex {P : ℕ → ℕ} {b : ℝ} {N k : ℕ}
    (hk : k < stoppedIndex P b N) : b < P k := by
  unfold stoppedIndex at hk
  split at hk
  · rename_i h
    exact lt_of_not_ge (Nat.find_min h (hk.trans_le (min_le_right _ _)))
  · rename_i h
    exact lt_of_not_ge fun hle => h ⟨k, hle⟩

/-- The additive error bound of Lemma 13 applies to any initial profile, after centering
its interpolated height and its minimum at their respective initial values. -/
theorem stoppedHeight_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ K : ℕ,
      ∀ (P G : ℕ → ℕ) (M H : ℕ → ℝ) (b : ℝ) (N : ℕ), 2 ≤ b →
      (∀ k < stoppedIndex P b N, G k ≤ P k) →
      (∀ k, H k ≤ M k ∧ M k ≤ H k + 1) →
      let i := stoppedIndex P b N
      |H i - H 0 - (aTri : ℝ) * (∑ k ∈ Finset.range i, 1 / (P k : ℝ))| ≤
        |M i - M 0 - (∑ k ∈ Finset.range i, drift (P k) (G k))| + 1 + η * N / b +
          C * ((Finset.range i).filter (fun k => G k < K ∨ P k - G k < K)).card / b := by
  obtain ⟨C, hC, h⟩ := abs_height_additive_error partitionFunction
  refine ⟨C, hC, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := h η hη
  refine ⟨K, fun P G M H b N hb hGP hHM => ?_⟩
  let i := stoppedIndex P b N
  have hb₀ : 0 < b := by linarith
  have hi : i ≤ N := by
    unfold i stoppedIndex
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hpre (k : ℕ) (hk : k < i) : 3 ≤ P k ∧ b ≤ (P k : ℝ) ∧ G k ≤ P k := by
    have hlt := lt_perimeter_of_lt_stoppedIndex hk
    have hlarge : 2 < P k := by exact_mod_cast hb.trans_lt hlt
    exact ⟨hlarge, hlt.le, hGP k hk⟩
  have he := hK P G i b hb₀ hpre (M i) (M 0) (H i) (H 0)
    (hHM i).1 (hHM i).2 (hHM 0).1 (hHM 0).2
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  refine he.trans ?_
  have hscale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hη.le) hb₀.le
  linarith

/-- The two probabilistic error estimates give the stopped reciprocal approximation uniformly
on a compact interval of initial perimeters. -/
theorem twigStoppedHeightApproximation_of_estimates
    (hFluct : TwigFluctuationEstimate) (hBoundary : TwigBoundaryEstimate) :
    TwigStoppedHeightApproximation := by
  intro A hA u ε hε L δ hδ b B hb hbB
  let η := δ * ε / (4 * ((L : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, h⟩ := stoppedHeight_error_le
  obtain ⟨K, hK⟩ := h η hη
  let r := δ * ε / (4 * C)
  have hr : 0 < r := by dsimp [r]; positivity
  let a (p : ℕ) := (p : ℝ) ^ (3 / 2 : ℝ)
  let N (p : ℕ) := ⌊a p * L⌋₊
  let U (p : ℕ) := {T | BirthPerimeterIn A u p b B T ∧
    ∃ i ≤ N p, δ / 4 * √(p : ℝ) ≤ |centeredTwigHeight A T u (ε * p) i|}
  let V (p : ℕ) := {T | BirthPerimeterIn A u p b B T ∧
    r * a p ≤ twigBoundaryVisits A T u (ε * p) (N p) K}
  have hU : Tendsto (fun p => boltzmann p (U p)) atTop (𝓝 0) :=
    hFluct A hA u ε hε L (δ / 4) (by positivity) b B hb hbB
  have hV : Tendsto (fun p => boltzmann p (V p)) atTop (𝓝 0) :=
    hBoundary A hA u ε hε L K r hr b B hb hbB
  have hUV := hU.add hV
  rw [zero_add] at hUV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUV
    (Eventually.of_forall fun _ => zero_le) ?_
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := (hcast.const_mul_atTop hε).eventually_ge_atTop (2 : ℝ)
  have hroot := ((Real.tendsto_sqrt_atTop.comp hcast).const_mul_atTop
    (show 0 < δ / 4 by positivity)).eventually_ge_atTop (1 : ℝ)
  filter_upwards [hlarge, hroot, eventually_ge_atTop (1 : ℕ)] with p hp hunit hp₀
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hsp := Real.sqrt_pos.2 hpR
  have hscale : a p = p * √(p : ℝ) := by
    dsimp [a]
    rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one hpR.ne']
    norm_num
  refine (measure_mono (t := U p ∪ V p) ?_).trans (measure_union_le _ _)
  rintro T ⟨hstart, n, hn, herror⟩
  by_contra ht
  have hu : |centeredTwigHeight A T u (ε * p) n| ≤ δ / 4 * √(p : ℝ) :=
    le_of_not_ge fun he => ht (Or.inl ⟨hstart, n, hn, he⟩)
  have hv : (twigBoundaryVisits A T u (ε * p) (N p) K : ℝ) ≤ r * a p :=
    le_of_not_ge fun he => ht (Or.inr ⟨hstart, he⟩)
  let P (k : ℕ) := (A.cycle T u k).length
  let G (k : ℕ) := highCount (A.cycle T u k)
  let M (k : ℕ) := meanHeight (A.cycle T u k)
  let H (k : ℕ) := ((minOn T.toRootedMap (A.cycle T u k)).toNat : ℝ)
  have hGP (k : ℕ) (hk : k < stoppedIndex P (ε * p) n) : G k ≤ P k := by
    have hh := lt_perimeter_of_lt_stoppedIndex hk
    have hm : 2 < P k := by exact_mod_cast hp.trans_lt hh
    change 2 < (A.cycle T u k).length at hm
    have hne : A.cycle T u k ≠ [] := List.length_pos_iff.mp (by omega)
    have hcount := (twig_height_counts hA hne).1
    change G k + _ = P k at hcount
    omega
  have hHM (k : ℕ) : H k ≤ M k ∧ M k ≤ H k + 1 := by
    by_cases hk : A.cycle T u k = []
    · simp [H, M, hk, meanHeight]
    · exact ⟨(twig_height_gap hA hk).1, (twig_height_gap hA hk).2.le⟩
  have hsum := hK P G M H (ε * p) n hp hGP hHM
  dsimp only at hsum
  change _ ≤ |centeredTwigHeight A T u (ε * p) n| + 1 +
    η * n / (ε * p) + C * twigBoundaryVisits A T u (ε * p) n K / (ε * p) at hsum
  have hnR : (n : ℝ) ≤ a p * L :=
    (by exact_mod_cast hn : (n : ℝ) ≤ N p).trans (Nat.floor_le (by positivity))
  have hpε : 0 < ε * (p : ℝ) := by positivity
  have htol : η * (n : ℝ) / (ε * p) ≤ δ / 4 * √(p : ℝ) := by
    apply (div_le_iff₀ hpε).mpr
    have hηL : η * (L : ℝ) ≤ δ * ε / 4 := by
      dsimp [η]
      have hL : 0 < (L : ℝ) + 1 := by positivity
      field_simp
      nlinarith [mul_pos hδ hε]
    calc
      η * (n : ℝ) ≤ η * (a p * L) := mul_le_mul_of_nonneg_left hnR hη.le
      _ = (η * L) * a p := by ring
      _ ≤ (δ * ε / 4) * a p := mul_le_mul_of_nonneg_right hηL (by positivity)
      _ = _ := by rw [hscale]; ring
  have hocc : C * (twigBoundaryVisits A T u (ε * p) n K : ℝ) / (ε * p) ≤
      δ / 4 * √(p : ℝ) := by
    apply (div_le_iff₀ hpε).mpr
    have hv' : (twigBoundaryVisits A T u (ε * p) n K : ℝ) ≤
        twigBoundaryVisits A T u (ε * p) (N p) K := by
      exact_mod_cast twigBoundaryVisits_mono A T u (ε * p) K hn
    calc
      _ ≤ C * (r * a p) := mul_le_mul_of_nonneg_left (hv'.trans hv) hC.le
      _ = _ := by rw [hscale]; dsimp [r]; field_simp
  change δ * √(p : ℝ) < |H (stoppedIndex P (ε * p) n) - H 0 -
    (aTri : ℝ) * (∑ k ∈ Finset.range (stoppedIndex P (ε * p) n), 1 / (P k : ℝ))|
    at herror
  apply (not_lt_of_ge (hsum.trans ?_)) herror
  change (1 : ℝ) ≤ δ / 4 * √(p : ℝ) at hunit
  calc
    _ ≤ δ / 4 * √(p : ℝ) + (δ / 4 * √(p : ℝ)) +
        (δ / 4 * √(p : ℝ)) + (δ / 4 * √(p : ℝ)) :=
      add_le_add (add_le_add (add_le_add hu hunit) htol) hocc
    _ = _ := by ring

end PlanarMapsGrowthFragmentations.Corollary18Node
