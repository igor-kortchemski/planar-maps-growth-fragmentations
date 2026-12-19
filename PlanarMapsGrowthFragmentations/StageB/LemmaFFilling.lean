/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTailPeeling
public import PlanarMapsGrowthFragmentations.Proofs.Theorem2Geometry
public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability

/-!
# Large, bounded-height Boltzmann fillings
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- A finite filling of perimeter `p` has enough internal vertices and bounded height
above its boundary to certify a successful trial. -/
def goodFilling (p s : ℕ) (A : ℝ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ s ^ 4 < T.innerVertices ∧
    ((⨆ x, T.height x : ℕ) : ℝ) < A * s}

/-- The good-filling event is measurable, so it can be used as a restriction in the
spatial Markov property. -/
theorem measurableSet_goodFilling (p s : ℕ) (A : ℝ) :
    MeasurableSet (goodFilling p s A) := by
  let B := {T : Triangulation | s ^ 4 < T.innerVertices ∧
    ¬ ∃ x : T.Vertex, A * s ≤ (T.height x : ℝ)}
  have hm := Proposition3Finite.measurable_finite_event p B (by
    intro T U h hT
    obtain ⟨e⟩ := Counting.iso_mapIso h
    refine ⟨e.innerVertices ▸ hT.1, fun hU => hT.2 ?_⟩
    exact T2b.height_event_iso (A * s) (Triangulation.isoSetoid.iseqv.symm h) hU)
  convert hm using 1
  ext T
  simp only [goodFilling, B, Set.mem_ofPred_eq, not_exists, not_le]
  refine and_congr_right (fun hT => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  let _ : Finite T.Dart := hT
  let _ : Finite T.Vertex := Quotient.finite _
  let _ : Nonempty T.Vertex := ⟨T.origin T.root⟩
  constructor
  · intro h x
    exact lt_of_le_of_lt (by exact_mod_cast Finite.le_ciSup_of_le x le_rfl) h
  · intro h
    obtain ⟨x, hx⟩ := Finite.exists_max T.height
    exact lt_of_le_of_lt (by exact_mod_cast ciSup_le hx) (h x)

private theorem volume_interval_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ {s p : ℕ}, 1 ≤ s → s ^ 2 ≤ p → p ≤ 3 * s ^ 2 →
      ENNReal.ofReal c ≤
        boltzmann p {T | Finite T.Dart ∧ T.perimeter = p ∧ s ^ 4 < T.innerVertices} := by
  obtain ⟨b, hb, hvol⟩ := StageB.volumeProbability_lower
  let a : ℝ := Real.sqrt 6 / (18 * Real.sqrt Real.pi)
  let c : ℝ := b * a / 3125
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun {s p} hs hsp hpbound => ?_⟩
  have hpos : 1 ≤ p := (Nat.one_le_pow _ _ hs).trans hsp
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs4 : 0 < s ^ 4 := pow_pos hs 4
  have hp' : (s : ℝ) ^ 2 ≤ p := by exact_mod_cast hsp
  have hpbound' : (p : ℝ) ≤ 3 * (s : ℝ) ^ 2 := by exact_mod_cast hpbound
  let S (j : ℕ) := {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧
    T.innerVertices = 16 * s ^ 4 + j}
  have hmass (j : ℕ) (hj : j ∈ Finset.range (s ^ 4)) :
      ENNReal.ofReal (c / (s : ℝ) ^ 4) ≤ boltzmann p (S j) := by
    let n := 16 * s ^ 4 + j
    have hn' : 16 * (s : ℝ) ^ 4 ≤ n := by simp [n]
    have hn : (0 : ℝ) < n := (by positivity : 0 < 16 * (s : ℝ) ^ 4).trans_le hn'
    have hnp : p ^ 2 ≤ n := by
      have hh := Nat.pow_le_pow_left hpbound 2
      rw [mul_pow, ← pow_mul] at hh
      norm_num at hh
      dsimp [n]
      omega
    have hnmax : (n : ℝ) ≤ (5 * (s : ℝ) ^ 2) ^ 2 := by
      have hj' : (j : ℝ) ≤ (s : ℝ) ^ 4 := by exact_mod_cast (Finset.mem_range.mp hj).le
      push_cast [n]
      nlinarith
    have hy : 0 < 5 * (s : ℝ) ^ 2 := by positivity
    have hpow : ((5 * (s : ℝ) ^ 2) ^ 2) ^ (-(5 / 2 : ℝ)) ≤
        (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn hnmax (by norm_num)
    have hpow' : (1 / (5 * (s : ℝ) ^ 2) ^ 5) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le] at hpow
      rw [Nat.cast_ofNat, show (2 : ℝ) * -(5 / 2) = -(5 : ℝ) by norm_num,
        Real.rpow_neg hy.le] at hpow
      simpa only [Real.rpow_ofNat, one_div] using hpow
    have hweight : a * ((s : ℝ) ^ 2) ^ 3 ≤ cycleWeight p :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp' 3) ha.le).trans
        (K1Weights.cycleWeight_comparison partitionFunction hpos).1
    change ENNReal.ofReal (c / (s : ℝ) ^ 4) ≤
      boltzmann p {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}
    rw [StageB.boltzmann_volume_eq n p hpos]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = b * (a * ((s : ℝ) ^ 2) ^ 3) * (1 / (5 * (s : ℝ) ^ 2) ^ 5) := by
        dsimp [c]
        field_simp
        ring
      _ ≤ b * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hweight hb.le) hpow'
          (by positivity) (mul_nonneg hb.le ((by positivity : 0 ≤ a * ((s : ℝ) ^ 2) ^ 3).trans
            hweight))
      _ ≤ _ := hvol n p hpos hnp
  have hdis : Set.PairwiseDisjoint (↑(Finset.range (s ^ 4)) : Set ℕ) S := by
    intro j _ k _ hne
    refine Set.disjoint_left.mpr fun T ht hu => hne ?_
    have he := ht.2.2.symm.trans hu.2.2
    omega
  calc
    ENNReal.ofReal c = ∑ _j ∈ Finset.range (s ^ 4), ENNReal.ofReal (c / (s : ℝ) ^ 4) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    _ ≤ ∑ j ∈ Finset.range (s ^ 4), boltzmann p (S j) := Finset.sum_le_sum hmass
    _ = boltzmann p (⋃ j ∈ Finset.range (s ^ 4), S j) := by
      symm
      exact measure_biUnion_finset hdis
        (fun j _ => StageB.measurableSet_finite_perimeter_innerVertices _ p)
    _ ≤ boltzmann p {T | Finite T.Dart ∧ T.perimeter = p ∧ s ^ 4 < T.innerVertices} := by
      apply measure_mono
      intro T hT
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hT
      obtain ⟨_, ht⟩ := Set.mem_iUnion.mp hj
      refine ⟨ht.1, ht.2.1, ?_⟩
      have h := ht.2.2
      omega

/-- Uniform probability of a large filling with height of order the square root of the
perimeter, at every integer scale including one. -/
theorem boltzmann_goodFilling :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ {s p : ℕ}, 1 ≤ s → s ^ 2 ≤ p → p ≤ 3 * s ^ 2 →
      ENNReal.ofReal c ≤ boltzmann p (goodFilling p s A) := by
  obtain ⟨c, hc, hvol⟩ := volume_interval_mass
  obtain ⟨K, hK, hheight⟩ := HeightTail.T2b.boltzmann_height_tail
  let A := 1 + 36 * K / c
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A, c / 2, hApos, by positivity, fun {s p} hs hsp hpbound => ?_⟩
  have hp : 1 ≤ p := (Nat.one_le_pow _ _ hs).trans hsp
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpbound' : (p : ℝ) ≤ 3 * (s : ℝ) ^ 2 := by exact_mod_cast hpbound
  let B := {T : Triangulation | A * s ≤ ((⨆ x, T.height x : ℕ) : ℝ)}
  let V := {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ s ^ 4 < T.innerVertices}
  have hB : boltzmann p B ≤ ENNReal.ofReal (c / 2) := by
    have hsqrt : Real.sqrt (p : ℝ) ≤ 2 * s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hnum : K * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) ≤ 18 * K * (s : ℝ) ^ 5 := by
      calc
        _ ≤ K * (3 * (s : ℝ) ^ 2) ^ 2 * (2 * s) := by gcongr
        _ = _ := by ring
    have hden : 36 * K / c ≤ A ^ 5 := by
      calc
        _ ≤ A := by dsimp [A]; linarith
        _ = A * 1 := by ring
        _ ≤ A * A ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) hApos.le
        _ = _ := by ring
    refine (hheight p hp (A * s) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (18 * K * (s : ℝ) ^ 5) / (A * s) ^ 5 := by gcongr
      _ = 18 * K / A ^ 5 := by rw [mul_pow]; field_simp
      _ ≤ c / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hh := (div_le_iff₀ hc).mp hden
        nlinarith
  have he : goodFilling p s A = V \ B := by
    ext T
    simp [goodFilling, V, B, and_assoc, not_le]
  have hi : ENNReal.ofReal c ≤ boltzmann p (V \ B) + ENNReal.ofReal (c / 2) := by
    refine (hvol hs hsp hpbound).trans ?_
    have h := measure_le_inter_add_sdiff (boltzmann p) V B
    rw [add_comm] at h
    exact h.trans (add_le_add_right ((measure_mono Set.inter_subset_right).trans hB) _)
  have hhalf : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hhalf] at hi
  rw [he]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hi

end LemmaF
end PlanarMapsGrowthFragmentations
