/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13BlockOccupation

/-!
# Counting progress in blocks of a twig career
-/

@[expose] public section

open Set Finset
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs Lemma13Geometry

theorem stoppedIndex_le_cap (P : ℕ → ℕ) (b : ℝ) (N : ℕ) :
    stoppedIndex P b N ≤ N := by
  unfold stoppedIndex
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem stoppedIndex_eq_min_cap (P : ℕ → ℕ) (b : ℝ) {i j : ℕ} (h : i ≤ j) :
    stoppedIndex P b i = min i (stoppedIndex P b j) := by
  unfold stoppedIndex
  split
  · rw [← min_assoc, min_eq_left h]
  · exact (min_eq_left h).symm

theorem lt_stoppedIndex_of_before {P : ℕ → ℕ} {b : ℝ} {i N : ℕ}
    (hi : i < N) (h : ∀ j ≤ i, b < P j) : i < stoppedIndex P b N := by
  unfold stoppedIndex
  split
  · rename_i he
    exact lt_min hi (not_le.mp fun hj => (h _ hj).not_ge (Nat.find_spec he))
  · exact hi

/-- Perimeter displacement of a stopped sequence in a block. -/
noncomputable def careerDisplacement (b : ℝ) (s l : ℕ) (P : ℕ → ℕ) : ℝ :=
  blockMaximum (fun j (Q : ℕ → ℕ) => (Q (stoppedIndex Q b (s + j)) : ℝ) -
    Q (stoppedIndex Q b s)) l P

/-- An eligible peel is at the boundary of the height profile before the cutoff. -/
def twigActiveBoundary (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (b : ℝ) (K i : ℕ) : Prop :=
  (∀ j ≤ i, b < (A.cycle T u j).length) ∧
    (highCount (A.cycle T u i) < K ∨
      (A.cycle T u i).length - highCount (A.cycle T u i) < K)

/-- A peel makes progress when the bottom layer rises or its low count decreases. -/
def twigMakesProgress (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) (i : ℕ) : Prop :=
  minOn T.toRootedMap (A.cycle T u i) < minOn T.toRootedMap (A.cycle T u (i + 1)) ∨
    lowCount (A.cycle T u (i + 1)) < lowCount (A.cycle T u i)

noncomputable def twigProgress (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (b : ℝ) (K i : ℕ) : ℝ :=
  if twigActiveBoundary A T u b K i ∧ twigMakesProgress A T u i then 1 else 0

/-- The minimum boundary height after the specified cap, with the perimeter cutoff. -/
noncomputable def stoppedTwigMinimum (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (b : ℝ) (i : ℕ) : ℕ :=
  (minOn T.toRootedMap (A.cycle T u
    (stoppedIndex (fun k => (A.cycle T u k).length) b i))).toNat

private theorem minOn_ne_top_of_nonempty {T : Triangulation} {c : List T.Dart} (hc : c ≠ []) :
    minOn T.toRootedMap c ≠ ⊤ := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hc
  exact ne_top_of_le_ne_top (by simp) (minOn_le hd)

private theorem twig_minimum_monoOn {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : Ulam) {b : ℝ} (hb : 2 ≤ b) (N : ℕ) :
    MonotoneOn (fun i => minOn T.toRootedMap (A.cycle T u i))
      (Set.Iic (stoppedIndex (fun k => (A.cycle T u k).length) b N)) := by
  apply monotoneOn_of_le_succ ordConnected_Iic
  intro i _ _ hi
  have hpre : i < stoppedIndex (fun k => (A.cycle T u k).length) b N := by
    exact Nat.lt_of_succ_le hi
  have hl := lt_perimeter_of_lt_stoppedIndex hpre
  have h := (twig_height_increment hA
    (show 3 ≤ (A.cycle T u i).length by exact_mod_cast hb.trans_lt hl)).choose_spec.choose_spec
  exact h.2.2.2.2.1

theorem stoppedTwigMinimum_mono {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : Ulam) {b : ℝ} (hb : 2 ≤ b) :
    Monotone (stoppedTwigMinimum A T u b) := by
  intro i j hij
  let P (k : ℕ) := (A.cycle T u k).length
  let k := stoppedIndex P b j
  have hcap : stoppedIndex P b i ≤ k := stoppedIndex_mono P b hij
  by_cases hk : k = 0
  · change (minOn T.toRootedMap (A.cycle T u (stoppedIndex P b i))).toNat ≤
      (minOn T.toRootedMap (A.cycle T u k)).toNat
    rw [show stoppedIndex P b i = k by omega]
  · have hh : k - 1 < k := by omega
    have hpre := lt_perimeter_of_lt_stoppedIndex (N := j) hh
    have h := (twig_height_increment hA (i := k - 1)
      (show 3 ≤ P (k - 1) by exact_mod_cast hb.trans_lt hpre)).choose_spec.choose_spec
    have hne : A.cycle T u k ≠ [] := by simpa [show k - 1 + 1 = k by omega] using h.2.2.2.1
    exact ENat.toNat_le_toNat
      (twig_minimum_monoOn hA T u hb j (mem_Iic.mpr hcap) (mem_Iic.mpr le_rfl) hcap)
      (minOn_ne_top_of_nonempty hne)

/-- Progress before the cutoff in a block is bounded by the layer rise and the
perimeter displacement in that block. -/
theorem sum_twigProgress_block_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) (K s l : ℕ) (T : Triangulation) (u : Ulam) :
    ∑ i ∈ Finset.Ico s (s + l), twigProgress A T u b K i ≤
      l * ((stoppedTwigMinimum A T u b (s + l) : ℝ) - stoppedTwigMinimum A T u b s) +
        2 * careerDisplacement b s l (fun k => (A.cycle T u k).length) + (2 * K + 1 : ℝ) := by
  let P (k : ℕ) := (A.cycle T u k).length
  let G (k : ℕ) := highCount (A.cycle T u k)
  let R (k : ℕ) := lowCount (A.cycle T u k)
  let H (k : ℕ) := minOn T.toRootedMap (A.cycle T u k)
  let a := stoppedIndex P b s
  let z := stoppedIndex P b (s + l)
  let O := careerDisplacement b s l P
  have hle : s ≤ s + l := Nat.le_add_right ..
  have hcap : a = min s z := stoppedIndex_eq_min_cap P b hle
  have haz : a ≤ z := by rw [hcap]; exact min_le_right ..
  have hz : z ≤ s + l := stoppedIndex_le_cap P b _
  have hO : 0 ≤ O := blockMaximum_nonneg _ _ _
  change _ ≤ l * (((H z).toNat : ℝ) - (H a).toNat) + 2 * O + _
  by_cases he : (H a).toNat = (H z).toNat
  · rw [he, sub_self, mul_zero, zero_add]
    by_cases hident : a = z
    · have hzero (i : ℕ) (hi : i ∈ Finset.Ico s (s + l)) : twigProgress A T u b K i = 0 := by
        unfold twigProgress
        apply ite_eq_right
        intro h
        have hpre : i < z := lt_stoppedIndex_of_before (Finset.mem_Ico.mp hi).2 h.1.1
        have hzs : z ≤ s := hident ▸ (hcap.trans_le (min_le_left s z))
        exact (not_lt_of_ge (hzs.trans (Finset.mem_Ico.mp hi).1)) hpre
      rw [sum_eq_zero hzero]
      positivity
    have hbefore (i : ℕ) (hi : i < z) : 3 ≤ P i := by
      have hh := lt_perimeter_of_lt_stoppedIndex hi
      exact_mod_cast hb.trans_lt hh
    have hstep (i : ℕ) (hi : i < z) :=
      (twig_height_increment hA (hbefore i hi)).choose_spec.choose_spec
    have hnz : A.cycle T u z ≠ [] := by
      have h := (hstep (z - 1) (by omega)).2.2.2.1
      simpa [show z - 1 + 1 = z by omega] using h
    have hmono := twig_minimum_monoOn hA T u hb (s + l)
    have hfin : H z ≠ ⊤ := minOn_ne_top_of_nonempty hnz
    have hH : H a = H z := by
      have hfa : H a ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (hmono (mem_Iic.mpr haz) (mem_Iic.mpr le_rfl) haz)
      rw [← ENat.natCast_toNat hfa, ← ENat.natCast_toNat hfin, he]
    have hconst (i : ℕ) (hi : i ∈ Set.Icc a z) : H i = H z :=
      le_antisymm (hmono (mem_Iic.mpr hi.2) (mem_Iic.mpr le_rfl) hi.2)
        (hH ▸ hmono (mem_Iic.mpr haz) (mem_Iic.mpr hi.2) hi.1)
    have hsame (i : ℕ) (hi : i ∈ Finset.Ico a z) : H (i + 1) = H i := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi
      exact (hconst _ ⟨by omega, by omega⟩).trans (hconst _ ⟨h₁, h₂.le⟩).symm
    let J := range (l + 1)
    let W (j : ℕ) := P (stoppedIndex P b (s + j))
    let lo := J.inf' nonempty_range_add_one W
    let hi := J.sup' nonempty_range_add_one W
    have hav : a = s := by omega
    have hval {i : ℕ} (h : i ∈ Finset.Ico a z) : i - s ∈ J ∧ W (i - s) = P i := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp h
      rw [hav] at h₁
      refine ⟨mem_range.mpr (by omega), ?_⟩
      simp only [W, Nat.add_sub_of_le h₁, stoppedIndex_eq_min_cap P b (show i ≤ s + l by omega)]
      rw [min_eq_left h₂.le]
    have hsize (i : ℕ) (hi : i ∈ Finset.Ico a z) : P i = G i + R i := by
      have hp : 0 < P i := lt_of_lt_of_le (by decide) (hbefore i (Finset.mem_Ico.mp hi).2)
      exact (twig_height_counts hA (List.length_pos_iff.mp hp)).1.symm
    let B := (Finset.Ico a z).filter fun i => twigMakesProgress A T u i
    have hcount := count_successes_boundary (pmin := lo) (pmax := hi) (K := K)
      (P := P) (G := G) (R := R) hsize
      (fun i hi => (inf'_le W (hval hi).1).trans_eq (hval hi).2)
      (fun i hj => (hval hj).2.symm.trans_le (le_sup' W (hval hj).1))
      (good := B) (by
        apply antitoneOn_of_succ_le ordConnected_Icc
        intro i _ hi hn
        have hmem : i ∈ Finset.Ico a z := Finset.mem_Ico.mpr ⟨hi.1, Nat.lt_of_succ_le hn.2⟩
        exact (hstep i (Finset.mem_Ico.mp hmem).2).2.2.2.2.2.2.1 (hsame i hmem))
      (by
        intro i hi
        obtain ⟨hi, hp⟩ := mem_filter.mp hi
        exact ⟨hi, hp.resolve_left (show ¬ H i < H (i + 1) by rw [hsame i hi]; exact lt_irrefl _)⟩)
    have hsets : (Finset.Ico s (s + l)).filter
        (fun i => twigActiveBoundary A T u b K i ∧ twigMakesProgress A T u i) =
        B.filter (fun i => G i < K ∨ R i < K) := by
      ext i
      simp only [B, mem_filter]
      constructor
      · rintro ⟨hi, ⟨ha', hb'⟩, hp'⟩
        have hz' : i < z := lt_stoppedIndex_of_before (Finset.mem_Ico.mp hi).2 ha'
        have hI : i ∈ Finset.Ico a z :=
          Finset.mem_Ico.mpr ⟨by rw [hav]; exact (Finset.mem_Ico.mp hi).1, hz'⟩
        have hh := hsize i hI
        have hR : P i - G i = R i := by omega
        change G i < K ∨ P i - G i < K at hb'
        rw [hR] at hb'
        exact ⟨⟨hI, hp'⟩, hb'⟩
      · rintro ⟨⟨hi, hp'⟩, hb'⟩
        have ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi
        rw [hav] at h₁
        have hh := hsize i hi
        refine ⟨Finset.mem_Ico.mpr ⟨h₁, h₂.trans_le hz⟩, ⟨?_, ?_⟩, hp'⟩
        · intro j hj
          exact lt_perimeter_of_lt_stoppedIndex (hj.trans_lt h₂)
        · change G i < K ∨ P i - G i < K
          have hR : P i - G i = R i := by omega
          rwa [hR]
    have hsum : (∑ i ∈ Finset.Ico s (s + l), twigProgress A T u b K i) =
        ((B.filter (fun i => G i < K ∨ R i < K)).card : ℝ) := by
      rw [← hsets]
      simp only [twigProgress, ← sum_filter, sum_const, nsmul_one]
    rw [hsum]
    have hminmax : lo ≤ hi := by
      obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup' (s := J) nonempty_range_add_one W
      exact (inf'_le W hk).trans_eq hk'.symm
    have hcnt : ((B.filter (fun i => G i < K ∨ R i < K)).card : ℝ) ≤
        (hi : ℝ) - lo + (2 * K + 1 : ℝ) := by
      exact_mod_cast (show (B.filter (fun i => G i < K ∨ R i < K)).card ≤
        hi - lo + (2 * K + 1) by omega)
    obtain ⟨j, hj, hj'⟩ := exists_mem_eq_inf' (s := J) nonempty_range_add_one W
    obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup' (s := J) nonempty_range_add_one W
    let X (i : ℕ) (Q : ℕ → ℕ) := (Q (stoppedIndex Q b (s + i)) : ℝ) -
      Q (stoppedIndex Q b s)
    have he₁ : |(W j : ℝ) - P a| ≤ O :=
      le_blockMaximum X (Nat.le_of_lt_succ (mem_range.mp hj)) P
    have he₂ : |(W k : ℝ) - P a| ≤ O :=
      le_blockMaximum X (Nat.le_of_lt_succ (mem_range.mp hk)) P
    have hlo : lo = W j := hj'
    have hhi : hi = W k := hk'
    rw [hlo, hhi] at hcnt
    linarith only [hcnt, (abs_le.mp he₁).1, (abs_le.mp he₂).2]
  · have hm := stoppedTwigMinimum_mono hA T u hb hle
    have hpos : (1 : ℝ) ≤ ((H z).toNat : ℝ) - (H a).toNat := by
      have h' : (H a).toNat + 1 ≤ (H z).toNat := by
        change (H a).toNat ≤ (H z).toNat at hm
        omega
      have : ((H a).toNat : ℝ) + 1 ≤ ((H z).toNat : ℝ) := by exact_mod_cast h'
      linarith
    have hsum : (∑ i ∈ Finset.Ico s (s + l), twigProgress A T u b K i) ≤ (l : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ Finset.Ico s (s + l), (1 : ℝ) :=
          sum_le_sum fun i _ => by unfold twigProgress; split <;> norm_num
        _ = _ := by simp
    have hl := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) l)
    linarith only [hsum, hl, hO, Nat.cast_nonneg (α := ℝ) K]

/-- Summing the block count telescopes the integer height terms. -/
theorem sum_twigProgress_blocks_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) (K l q : ℕ) (T : Triangulation) (u : Ulam) :
    ∑ i ∈ range (q * l), twigProgress A T u b K i ≤
      l * ((stoppedTwigMinimum A T u b (q * l) : ℝ) - stoppedTwigMinimum A T u b 0) +
        2 * (∑ j ∈ range q, careerDisplacement b (j * l) l
          (fun k => (A.cycle T u k).length)) + q * (2 * K + 1 : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * l = q * l + l by rw [Nat.add_mul, one_mul],
      sum_range_succ, Nat.cast_add, Nat.cast_one,
      ← sum_range_add_sum_Ico _ (Nat.le_add_right (q * l) l)]
    have h := sum_twigProgress_block_le hA hb K (q * l) l T u
    linarith only [ih, h]

/-- Before the perimeter cutoff the centered height controls the minimum's growth by
the accumulated drift and the bounded interpolation error. -/
theorem stoppedTwigMinimum_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ (T : Triangulation)
      (u : Ulam) {b : ℝ}, 2 ≤ b → ∀ N : ℕ,
        (stoppedTwigMinimum A T u b N : ℝ) - stoppedTwigMinimum A T u b 0 ≤
          1 + |centeredTwigHeight A T u b N| + C * N / b := by
  obtain ⟨C, hC, hD⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨C, hC, fun {A} hA T u {b} hb N => ?_⟩
  let P (k : ℕ) := (A.cycle T u k).length
  let G (k : ℕ) := highCount (A.cycle T u k)
  let H (k : ℕ) := ((minOn T.toRootedMap (A.cycle T u k)).toNat : ℝ)
  let M (k : ℕ) := meanHeight (A.cycle T u k)
  let i := stoppedIndex P b N
  have hzero : stoppedIndex P b 0 = 0 := Nat.eq_zero_of_le_zero (stoppedIndex_le_cap _ _ _)
  have hgap (k : ℕ) : H k ≤ M k ∧ M k ≤ H k + 1 := by
    by_cases hk : A.cycle T u k = []
    · simp [H, M, hk, meanHeight]
    · exact ⟨(twig_height_gap hA hk).1, (twig_height_gap hA hk).2.le⟩
  have hD' : ∑ k ∈ range i, drift (P k) (G k) ≤ C * N / b := by
    have hb' : 0 < b := by linarith
    calc
      _ ≤ ∑ _k ∈ range i, C / b := by
        apply sum_le_sum
        intro k hk
        have hpre := lt_perimeter_of_lt_stoppedIndex (mem_range.mp hk)
        have hlarge : 3 ≤ P k := by exact_mod_cast hb.trans_lt hpre
        have hcount := (twig_height_counts hA (List.length_pos_iff.mp
          (by change 0 < P k; omega))).1
        have hG : G k ≤ P k := by
          change highCount (A.cycle T u k) ≤ (A.cycle T u k).length
          omega
        exact (le_abs_self _).trans ((hD _ _ hlarge hG).1.trans
          (div_le_div_of_nonneg_left hC.le hb' hpre.le))
      _ = (i : ℝ) * (C / b) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm C (N : ℝ), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast stoppedIndex_le_cap P b N) (by positivity)
  have h := le_abs_self (centeredTwigHeight A T u b N)
  change M i - M 0 - (∑ k ∈ range i, drift (P k) (G k)) ≤ _ at h
  change H i - H (stoppedIndex P b 0) ≤ _
  rw [hzero]
  linarith only [h, hD', (hgap i).1, (hgap 0).2]

end PlanarMapsGrowthFragmentations.Corollary18Node
