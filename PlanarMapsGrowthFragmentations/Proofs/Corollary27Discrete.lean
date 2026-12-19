/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary27Approx
public import PlanarMapsGrowthFragmentations.Layers.HeightAfterTail
public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Height

/-!
# Approximation of discrete height by the ranked perimeter path
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

open PeelingD2 NodeB2

/-- The first coordinate of the decreasing rearrangement detects every positive threshold. -/
theorem lt_ranked_head_iff {J : Type*} {x : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : Summable fun j => x j ^ 3) {η : ℝ} (hη : 0 < η) :
    η < ranked x 0 ↔ ∃ j, η < x j := by
  change _ ↔ {j | η < x j}.Nonempty
  rw [← encard_pos, ← ranked_spec x hx hs η hη, encard_pos]
  exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => hi.trans_le ((ranked x).2.1 (Nat.zero_le i))⟩

/-- Positivity of the top ranked perimeter is equivalent to positivity of some perimeter. -/
theorem ranked_head_pos_iff {J : Type*} {x : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : Summable fun j => x j ^ 3) :
    0 < ranked x 0 ↔ ∃ j, 0 < x j := by
  constructor
  · intro h
    obtain ⟨η, hη, hi⟩ := exists_between h
    obtain ⟨j, hj⟩ := (lt_ranked_head_iff hx hs hη).mp hi
    exact ⟨j, hη.trans hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨η, hη, hi⟩ := exists_between hj
    exact hη.trans ((lt_ranked_head_iff hx hs hη).mpr ⟨j, hi⟩)

/-- The normalized largest vertex height. -/
noncomputable def normHeight (p : ℕ) (T : Triangulation) : ℝ :=
  ((⨆ x, T.height x : ℕ) : ℝ) / √(p : ℝ)

/-- The discrete ranked perimeter path in Theorem 1. -/
noncomputable def layerPath (p : ℕ) (T : Triangulation) (t : ℝ≥0) : Ell3Dec :=
  ranked fun c : T.ballCycles ⌊√(p : ℝ) * t⌋₊ => (c.1.ncard : ℝ) / p

private theorem layerPath_head {p : ℕ} {T : Triangulation} [Finite T.Dart] {t : ℝ≥0}
    {η : ℝ} (hη : 0 < η) :
    η < layerPath p T t 0 ↔ ∃ c : T.ballCycles ⌊√(p : ℝ) * t⌋₊, η < (c.1.ncard : ℝ) / p := by
  classical
  apply lt_ranked_head_iff (fun _ => by positivity) _ hη
  let := Fintype.ofFinite ↥(T.ballCycles ⌊√(p : ℝ) * t⌋₊)
  exact (hasSum_fintype _).summable

private theorem layerPath_head_pos {p : ℕ} {T : Triangulation} [Finite T.Dart] {t : ℝ≥0}
    (h : 0 < layerPath p T t 0) : Nonempty ↥(T.ballCycles ⌊√(p : ℝ) * t⌋₊) := by
  obtain ⟨η, hη, hη'⟩ := exists_between h
  obtain ⟨c, -⟩ := (layerPath_head hη).mp hη'
  exact ⟨c⟩

/-- A small first coordinate bounds every hole perimeter at the corresponding layer. -/
theorem holes_small_of_layerPath_head_le {p : ℕ} (hp : 1 ≤ p) {T : Triangulation} [Finite T.Dart]
    {A : PeelingAlgorithm} (hA : A.IsLayers) {t : ℝ≥0} {η : ℝ} (hη : 0 < η)
    (h : layerPath p T t 0 ≤ η) :
    ∀ c ∈ (A.exploreAt T (A.theta ⌊√(p : ℝ) * t⌋₊ T)).holes, (c.length : ℝ) ≤ η * p := by
  let r := ⌊√(p : ℝ) * t⌋₊
  intro c hc
  obtain ⟨n, _, he, -⟩ := ballState_theta reachableRegions hA T r
  have hh := explore_reachable A T n
  obtain ⟨R, hr⟩ := reachableRegions T _ hh
  have hcard := Twigs.ncard_darts ((hr.simple c (he ▸ hc)).nodup)
  have hc' : {d | d ∈ c} ∈ T.ballCycles r := by
    rw [← (ballEqLayers A hA T r).2.2.2]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpos).1
  by_contra! hlt
  apply (not_lt_of_ge h)
  exact (layerPath_head hη).2 ⟨⟨_, hc'⟩, by simpa [hcard] using hlt⟩

/-- Every approximate height is bounded by the largest height plus one layer. -/
theorem approxHeight_layerPath_le {p : ℕ} (hp : 1 ≤ p) {T : Triangulation} [Finite T.Dart]
    (M : ℝ≥0) (η : ℝ) :
    approxHeight M η (layerPath p T) ≤ normHeight p T + (√(p : ℝ))⁻¹ := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  refine approxHeight_le (by unfold normHeight; positivity) fun t ht => ?_
  by_contra! hz
  have hpos : 0 < layerPath p T t 0 := lt_of_le_of_ne ((layerPath p T t).2.2 0) (Ne.symm hz)
  obtain ⟨c⟩ := layerPath_head_pos hpos
  have hfloor := layer_le_height_of_cycle c.property
  have ht' : √(p : ℝ) * t < ((⨆ x, T.height x : ℕ) : ℝ) + 1 := by
    have hu := Nat.lt_floor_add_one (√(p : ℝ) * t)
    have hv : (⌊√(p : ℝ) * t⌋₊ : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ) := by exact_mod_cast hfloor
    linarith
  have ht'' : (t : ℝ) < normHeight p T + (√(p : ℝ))⁻¹ := by
    rw [normHeight, ← one_div, ← add_div, lt_div_iff₀ hs, mul_comm]
    exact ht'
  exact ht''.not_ge ht.le

private theorem exists_max_height (T : Triangulation) [Finite T.Dart] :
    ∃ x : T.Vertex, T.height x = ⨆ y, T.height y := by
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Nonempty T.Vertex := ⟨T.origin T.root⟩
  obtain ⟨x, hx⟩ := Finite.exists_max T.height
  exact ⟨x, le_antisymm (Finite.le_ciSup_of_le x le_rfl) (ciSup_le hx)⟩

/-- The normalized height is a.e. measurable under the Boltzmann law. -/
theorem aemeasurable_normHeight (p : ℕ) : AEMeasurable (normHeight p) (boltzmann p) := by
  classical
  let S := {T : Triangulation | Finite T.Dart ∧ T.perimeter = p}
  let H (T : Triangulation) : ℕ := ⨆ x, T.height x
  have hS : MeasurableSet S := by
    simpa [S] using Proposition3Finite.measurable_finite_event p univ (by simp)
  have htail (k : ℕ) : MeasurableSet {T ∈ S | k ≤ H T} := by
    convert Proposition3Finite.measurable_finite_event p
      {T | ∃ x : T.Vertex, (k : ℝ) ≤ (T.height x : ℝ)}
      (fun {_ _} hi ht => T2b.height_event_iso k hi ht) using 1
    ext T
    simp only [mem_ofPred_eq, S, H, ← and_assoc]
    constructor
    · rintro ⟨⟨hf, hp⟩, hk⟩
      let := hf
      obtain ⟨x, hx⟩ := exists_max_height T
      exact ⟨⟨hf, hp⟩, x, by exact_mod_cast hx ▸ hk⟩
    · rintro ⟨⟨hf, hp⟩, x, hx⟩
      let := hf
      let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
      exact ⟨⟨hf, hp⟩, Finite.le_ciSup_of_le x (by exact_mod_cast hx)⟩
  have hH : Measurable (S.indicator H) := by
    apply measurable_to_countable'
    intro k
    have he : {T ∈ S | k ≤ H T} \ {T ∈ S | k + 1 ≤ H T} = {T ∈ S | H T = k} := by
      ext T
      simp only [Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h, hk⟩, hn⟩
        exact ⟨h, by have hn' : ¬ k + 1 ≤ H T := fun h' => hn ⟨h, h'⟩; omega⟩
      · rintro ⟨h, hk⟩
        exact ⟨⟨h, hk.ge⟩, fun h' => by have := h'.2; omega⟩
    have hm := (htail k).diff (htail (k + 1))
    rw [he] at hm
    by_cases hk : k = 0
    · subst k
      convert hm.union hS.compl using 1
      ext T
      by_cases h : T ∈ S <;> simp [h]
    · convert hm using 1
      ext T
      by_cases h : T ∈ S <;> simp [h, Ne.symm hk]
  have hae : S.indicator H =ᵐ[boltzmann p] H := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    exact indicator_of_mem (show T ∈ S from ht) H
  have hm := ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp hH).div_const (√(p : ℝ))
  exact hm.aemeasurable.congr (hae.mono fun _ h => by simp [normHeight, H, h])

/-- Above the approximation, a grid point with small holes detects the remaining height. -/
theorem measure_approxHeight_error_le :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (M : ℝ≥0) (_hM : 0 < M) (η a : ℝ),
      0 < η → 0 < a → ∀ p : ℕ, 1 ≤ p → (√(p : ℝ))⁻¹ ≤ 2 * a →
      boltzmann p {T | 2 * a < dist (approxHeight M η (layerPath p T)) (normHeight p T)} ≤
        ENNReal.ofReal (K / (M : ℝ) ^ 5 + ((M : ℝ) / a + 1) * (C * √η / a ^ 5)) := by
  obtain ⟨C, hC, htail⟩ := measure_height_after_layer_le
  obtain ⟨K, hK, hglobal⟩ := Lemma22Proof.normalized_height_tail
  obtain ⟨A, hA⟩ := layersExist 0
  refine ⟨C, K, hC, hK, ?_⟩
  intro M hM η a hη ha p hp hmesh
  let L := ⌊(M : ℝ) / a⌋₊ + 1
  let t (j : Fin L) : ℝ≥0 := ⟨(j : ℕ) * a, by positivity⟩
  let r (j : Fin L) := ⌊√(p : ℝ) * t j⌋₊
  let E (j : Fin L) := {T : Triangulation |
    (r j : ℝ) + a * √(p : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ) ∧
    ∀ c ∈ (A.exploreAt T (A.theta (r j) T)).holes, (c.length : ℝ) ≤ η * p}
  let G := {T : Triangulation | (M : ℝ) * √(p : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ)}
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have hc : {T | 2 * a < dist (approxHeight M η (layerPath p T)) (normHeight p T)}
      ≤ᵐ[boltzmann p] G ∪ ⋃ j, E j := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hf h
    let := hf.1
    by_cases hG : T ∈ G
    · exact Or.inl hG
    let d := approxHeight M η (layerPath p T)
    have hd := approxHeight_nonneg M η (layerPath p T)
    have hhigh : normHeight p T < M := by
      exact (div_lt_iff₀ hs).2 (lt_of_not_ge hG)
    have he := approxHeight_layerPath_le hp (T := T) M η
    have hlow : d + 2 * a < normHeight p T := by
      change 2 * a < dist d (normHeight p T) at h
      rw [Real.dist_eq, lt_abs] at h
      dsimp [d]
      rcases h with h | h <;> linarith
    have hj0 := Nat.lt_floor_add_one (d / a)
    let j₀ := ⌊d / a⌋₊ + 1
    have hja : d < (j₀ : ℝ) * a := (div_lt_iff₀ ha).1 (by simpa [j₀] using hj0)
    have hjb : (j₀ : ℝ) * a ≤ d + a := by
      dsimp [j₀]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hd' : 0 ≤ d / a := div_nonneg hd ha.le
      exact add_le_add ((le_div_iff₀ ha).1 (Nat.floor_le hd')) le_rfl
    have hjM : (j₀ : ℝ) * a < M := by linarith
    have hjL : j₀ < L := Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).2
      ((le_div_iff₀ ha).2 hjM.le))
    let j : Fin L := ⟨j₀, hjL⟩
    have htt : t j ≤ M := hjM.le
    have hhead : layerPath p T (t j) 0 ≤ η := by
      by_contra! hgt
      exact hja.not_ge (le_approxHeight htt hη hgt.le)
    refine Or.inr (mem_iUnion.mpr ⟨j, ?_, holes_small_of_layerPath_head_le hp hA hη hhead⟩)
    have hr : (r j : ℝ) ≤ √(p : ℝ) * t j := Nat.floor_le (by positivity)
    have hineq : ((t j : ℝ) + a) * √(p : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ) :=
      (le_div_iff₀ hs).1 (show (t j : ℝ) + a ≤ normHeight p T by
        change (j₀ : ℝ) * a + a ≤ normHeight p T
        linarith)
    rw [add_mul] at hineq
    have hr' : (r j : ℝ) ≤ (t j : ℝ) * √(p : ℝ) := by simpa only [mul_comm] using hr
    exact (add_le_add hr' le_rfl).trans hineq
  have hc' : 0 ≤ C * √η / a ^ 5 := by positivity
  calc
    _ ≤ boltzmann p (G ∪ ⋃ j, E j) := measure_mono_ae hc
    _ ≤ boltzmann p G + ∑ j, boltzmann p (E j) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ ENNReal.ofReal (K / (M : ℝ) ^ 5) + ∑ _j : Fin L, ENNReal.ofReal (C * √η / a ^ 5) :=
      add_le_add (hglobal p hp M hM) (Finset.sum_le_sum fun j _ =>
        htail hA p hp (r j) η a hη.le ha)
    _ = ENNReal.ofReal (K / (M : ℝ) ^ 5 + L * (C * √η / a ^ 5)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
      dsimp [L]
      push_cast
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl

end Corollary27Proof
end PlanarMapsGrowthFragmentations
