/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFIdeal

/-!
# Stopped estimates for the infinite-boundary active exploration

A finite horizon permits backward recursion with the exact independent jump law.
For nonnegative rewards the supremum of the finite-horizon expectations is the
expected accumulated reward before hitting the target.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- Expectation with respect to a single independent oriented jump. -/
noncomputable def jumpMean (F : OrientedJump → ℝ) : ℝ :=
  (1 / Real.sqrt 3) * F .grow +
    ∑' k : ℕ, orientedJumpWeight k * (F (.left k) + F (.right k))

private def JumpSummable (F : OrientedJump → ℝ) : Prop :=
  Summable (fun k : ℕ => orientedJumpWeight k * (F (.left k) + F (.right k)))
private theorem jumpSummable_bounded {F : OrientedJump → ℝ} {M : ℝ}
    (h : ∀ e, |F e| ≤ M) : JumpSummable F := by
  refine Summable.of_norm_bounded
    (orientedJumpWeight_summable.mul_right (M + M)) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (orientedJumpWeight_pos k).le]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (h _) (h _)))
    (orientedJumpWeight_pos k).le
private theorem JumpSummable.add {F G : OrientedJump → ℝ}
    (hF : JumpSummable F) (hG : JumpSummable G) : JumpSummable (fun e => F e + G e) := by
  unfold JumpSummable
  convert Summable.add hF hG using 1
  funext k
  ring
private theorem JumpSummable.scale {F : OrientedJump → ℝ}
    (hF : JumpSummable F) (a : ℝ) : JumpSummable (fun e => a * F e) := by
  unfold JumpSummable
  convert hF.mul_left a using 1
  funext k
  ring
private theorem jumpMean_add {F G : OrientedJump → ℝ}
    (hF : JumpSummable F) (hG : JumpSummable G) :
    jumpMean (fun e => F e + G e) = jumpMean F + jumpMean G := by
  unfold jumpMean
  have he (k : ℕ) : orientedJumpWeight k *
      (F (.left k) + G (.left k) + (F (.right k) + G (.right k))) =
        orientedJumpWeight k * (F (.left k) + F (.right k)) +
          orientedJumpWeight k * (G (.left k) + G (.right k)) := by ring
  simp_rw [he]
  rw [hF.tsum_add hG]
  ring
private theorem jumpMean_scale (F : OrientedJump → ℝ) (a : ℝ) :
    jumpMean (fun e => a * F e) = a * jumpMean F := by
  unfold jumpMean
  have he (k : ℕ) : orientedJumpWeight k * (a * F (.left k) + a * F (.right k)) =
      a * (orientedJumpWeight k * (F (.left k) + F (.right k))) := by ring
  simp_rw [he, tsum_mul_left]
  ring
private theorem jumpMean_const (a : ℝ) : jumpMean (fun _ => a) = a := by
  unfold jumpMean
  rw [tsum_mul_right]
  linear_combination a * orientedJumpWeight_normalized_centered.1
private theorem jumpMean_mono {F G : OrientedJump → ℝ}
    (hF : JumpSummable F) (hG : JumpSummable G) (h : ∀ e, F e ≤ G e) :
    jumpMean F ≤ jumpMean G := by
  unfold jumpMean
  refine add_le_add (mul_le_mul_of_nonneg_left (h _) (by positivity)) ?_
  exact hF.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (add_le_add (h _) (h _)) (orientedJumpWeight_pos k).le) hG
private theorem jumpSummable_loss : JumpSummable (fun e => (e.loss : ℝ)) := by
  unfold JumpSummable
  convert orientedJumpWeight_first_summable.mul_left 2 using 1
  funext k
  simp only [OrientedJump.loss]
  ring
private theorem jumpMean_loss : jumpMean (fun e => (e.loss : ℝ)) = 1 / Real.sqrt 3 := by
  unfold jumpMean
  simp only [OrientedJump.loss, Nat.cast_zero, mul_zero, zero_add]
  have he (k : ℕ) : orientedJumpWeight k * ((k : ℝ) + k) =
      2 * ((k : ℝ) * orientedJumpWeight k) := by ring
  simp_rw [he, tsum_mul_left]
  exact orientedJumpWeight_normalized_centered.2.symm

/-- Expected reward up to the earlier of the time horizon and hitting size `B`.
The choice of offset may depend on the full label configuration. -/
noncomputable def idealUntil (B : ℕ) (edge : List Bool → ℕ)
    (reward : List Bool → OrientedJump → ℝ) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | n + 1, l =>
    if B ≤ l.length then 0 else
      jumpMean (fun e => reward l e + idealUntil B edge reward n (idealStep l (edge l) e))
private theorem idealUntil_le {B : ℕ} {edge : List Bool → ℕ}
    (hedge : ∀ l, l ≠ [] → edge l < l.length)
    {r : List Bool → OrientedJump → ℝ} {g : List Bool → ℝ} {G : ℝ}
    (hg : ∀ l, l ≠ [] → l.length ≤ B → 0 ≤ g l ∧ g l ≤ G)
    (hr : ∀ l e, 0 ≤ r l e ∧ r l e ≤ 1)
    (hstep : ∀ l, l ≠ [] → l.length < B →
      jumpMean (fun e => r l e + g (idealStep l (edge l) e)) ≤ g l)
    (n : ℕ) (l : List Bool) (hn : l ≠ []) (hl : l.length ≤ B) :
    0 ≤ idealUntil B edge r n l ∧ idealUntil B edge r n l ≤ g l := by
  induction n generalizing l with
  | zero => exact ⟨le_rfl, (hg l hn hl).1⟩
  | succ n ih =>
    rw [idealUntil]
    split
    · exact ⟨le_rfl, (hg l hn hl).1⟩
    · rename_i h
      have hh := Nat.lt_of_not_ge h
      let F (e : OrientedJump) := r l e + idealUntil B edge r n (idealStep l (edge l) e)
      let H (e : OrientedJump) := r l e + g (idealStep l (edge l) e)
      have hnext (e : OrientedJump) :=
        idealStep_no_overshoot (hedge l hn) hh e
      have hF (e : OrientedJump) : 0 ≤ F e ∧ F e ≤ H e := by
        obtain ⟨h₁, h₂⟩ := ih _ (idealStep_nonempty l (edge l) e) (hnext e)
        exact ⟨add_nonneg (hr l e).1 h₁, add_le_add_right h₂ _⟩
      have hH (e : OrientedJump) : H e ≤ 1 + G :=
        add_le_add (hr l e).2 (hg _ (idealStep_nonempty l (edge l) e) (hnext e)).2
      have hsf : JumpSummable F := jumpSummable_bounded (fun e => by
        rw [abs_of_nonneg (hF e).1]
        exact (hF e).2.trans (hH e))
      have hsh : JumpSummable H := jumpSummable_bounded (fun e => by
        rw [abs_of_nonneg ((hF e).1.trans (hF e).2)]
        exact hH e)
      refine ⟨?_, (jumpMean_mono hsf hsh (fun e => (hF e).2)).trans (hstep l hn hh)⟩
      rw [← jumpMean_const 0]
      exact jumpMean_mono (jumpSummable_bounded (M := 0) (by simp)) hsf (fun e => (hF e).1)
private theorem jumpSummable_const (a : ℝ) : JumpSummable (fun _ => a) :=
  jumpSummable_bounded (M := |a|) (fun _ => le_rfl)
private theorem jumpMean_affine {F : OrientedJump → ℝ} (hF : JumpSummable F) (a b : ℝ) :
    jumpMean (fun e => a - b * F e) = a - b * jumpMean F := by
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [jumpMean_add (jumpSummable_const a) (hF.scale (-b)), jumpMean_const, jumpMean_scale]

private theorem ideal_fraction_bounds (l : List Bool) :
    0 ≤ idealHighFraction l ∧ idealHighFraction l ≤ 1 := by
  unfold idealHighFraction
  refine ⟨by positivity, ?_⟩
  cases l with
  | nil => simp
  | cons a r =>
    apply (div_le_one (show (0 : ℝ) < (↑(a :: r).length : ℝ) by simp; positivity)).mpr
    exact_mod_cast List.count_le_length

/-- The increment of the completed-layer count in one step. -/
noncomputable def idealLayerReward (l : List Bool) (j : ℕ) (e : OrientedJump) : ℝ :=
  if idealLayerComplete l j e then 1 else 0

private theorem idealLayerReward_bounds (l : List Bool) (j : ℕ) (e : OrientedJump) :
    0 ≤ idealLayerReward l j e ∧ idealLayerReward l j e ≤ 1 := by
  unfold idealLayerReward
  split <;> norm_num

private theorem layer_progress_mean {l : List Bool} {j : ℕ} (hj : j < l.length) :
    jumpMean (fun e => idealLayerReward l j e + idealHighFraction (idealStep l j e)) ≤
      idealHighFraction l + (1 + 1 / Real.sqrt 3) / l.length := by
  let F (e : OrientedJump) := idealLayerReward l j e + idealHighFraction (idealStep l j e)
  let a := (l.length : ℝ)
  let G (e : OrientedJump) := (idealHighFraction l + 1 / a) + a⁻¹ * (e.loss : ℝ)
  have hF : JumpSummable F := jumpSummable_bounded (M := 2) (fun e => by
    have hr := idealLayerReward_bounds l j e
    have hh := ideal_fraction_bounds (idealStep l j e)
    rw [abs_of_nonneg (add_nonneg hr.1 hh.1)]
    linarith [hr.2, hh.2])
  have hG : JumpSummable G :=
    (jumpSummable_const (idealHighFraction l + 1 / a)).add (jumpSummable_loss.scale a⁻¹)
  have hh : jumpMean F ≤ jumpMean G := jumpMean_mono hF hG (fun e => by
    have he := idealLayer_progress hj e
    unfold F G idealLayerReward a
    rw [add_div, div_eq_mul_inv (e.loss : ℝ), mul_comm (e.loss : ℝ)] at he
    linarith)
  unfold G at hh
  rw [jumpMean_add (jumpSummable_const _) (jumpSummable_loss.scale a⁻¹),
    jumpMean_const, jumpMean_scale, jumpMean_loss] at hh
  dsimp only [a] at hh
  rw [add_div]
  linarith [show (↑l.length : ℝ)⁻¹ * (1 / Real.sqrt 3) = (1 / Real.sqrt 3) / ↑l.length by ring]

private theorem potential_summable {l : List Bool} {j B : ℕ} (hj : j < l.length)
    (hB : l.length < B) :
    JumpSummable (fun e => walkPotential (idealStep l j e).length) := by
  refine jumpSummable_bounded (M := walkPotential B) (fun e => ?_)
  have h := walkPotential_monotone (idealStep_no_overshoot hj hB e)
  have hn : 0 ≤ walkPotential (idealStep l j e).length := by
    rw [← walkPotential_zero]
    exact walkPotential_monotone (Nat.zero_le _)
  simpa only [abs_of_nonneg hn] using h

/-- Two nonnegative stopped potentials bound the cumulative peel and layer costs.
The one-step inequalities hold for every valid offset at the current arc. -/
theorem idealGrowth_potentials :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      ∃ (g₁ g₂ : List Bool → ℝ),
        (∀ l, l ≠ [] → l.length ≤ B →
          (0 ≤ g₁ l ∧ g₁ l ≤ C * (B : ℝ) * Real.sqrt B) ∧
          (0 ≤ g₂ l ∧ g₂ l ≤ C * Real.sqrt B)) ∧
        (∀ l j, j < l.length → l.length < B →
          jumpMean (fun e => 1 + g₁ (idealStep l j e)) ≤ g₁ l ∧
          jumpMean (fun e => idealLayerReward l j e + g₂ (idealStep l j e)) ≤ g₂ l) := by
  obtain ⟨c, hc, hδ⟩ := idealPotentialMean_drift
  obtain ⟨a, A, ha, hA, hh⟩ := walkPotential_sqrt_bounds
  let M := 1 + 1 / Real.sqrt 3
  have hM : 0 < M := by dsimp [M]; positivity
  let C := A / c + (M / c) * A + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun B hB => ?_⟩
  let U := walkPotential B
  let G₁ (l : List Bool) := ((B : ℝ) / c) * (U - walkPotential l.length)
  let G₂ (l : List Bool) := (M / c) * (U - walkPotential l.length) + idealHighFraction l
  have gap (l : List Bool) (hl : l.length ≤ B) :
      0 ≤ U - walkPotential l.length ∧ U - walkPotential l.length ≤ U := by
    refine ⟨sub_nonneg.mpr (walkPotential_monotone hl), sub_le_self _ ?_⟩
    rw [← walkPotential_zero]
    exact walkPotential_monotone (Nat.zero_le _)
  have hg₁ (l : List Bool) (_ : l ≠ []) (hl : l.length ≤ B) :
      0 ≤ G₁ l ∧ G₁ l ≤ (B : ℝ) / c * U := by
    exact ⟨mul_nonneg (by positivity) (gap l hl).1,
      mul_le_mul_of_nonneg_left (gap l hl).2 (by positivity)⟩
  have hg₂ (l : List Bool) (_ : l ≠ []) (hl : l.length ≤ B) :
      0 ≤ G₂ l ∧ G₂ l ≤ (M / c) * U + 1 := by
    exact ⟨add_nonneg (mul_nonneg (by positivity) (gap l hl).1) (ideal_fraction_bounds l).1,
      add_le_add (mul_le_mul_of_nonneg_left (gap l hl).2 (by positivity))
        (ideal_fraction_bounds l).2⟩
  have h₁ (l : List Bool) (j : ℕ) (hj : j < l.length) (hl : l.length < B) :
      jumpMean (fun e => 1 + G₁ (idealStep l j e)) ≤ G₁ l := by
    let P (e : OrientedJump) := walkPotential (idealStep l j e).length
    have hP := potential_summable hj hl
    have he : (fun e => 1 + G₁ (idealStep l j e)) =
        fun e => (1 + ((B : ℝ) / c) * U) - ((B : ℝ) / c) * P e := by
      funext e
      dsimp [G₁, P]
      ring
    change jumpMean (fun e => 1 + G₁ (idealStep l j e)) ≤ _
    rw [he, jumpMean_affine hP]
    have hlen : (0 : ℝ) < l.length := by exact_mod_cast (show 0 < l.length by omega)
    have hratio : 1 ≤ (B : ℝ) / l.length := by
      apply (le_div_iff₀ hlen).mpr
      simpa only [one_mul] using (show (l.length : ℝ) ≤ B by exact_mod_cast hl.le)
    have hcancel : (B : ℝ) / c * (c / l.length) = (B : ℝ) / l.length := by
      field_simp
    have h := mul_le_mul_of_nonneg_left (hδ l j hj) (show 0 ≤ (B : ℝ) / c by positivity)
    change _ ≤ _ * jumpMean P at h
    rw [mul_add, hcancel] at h
    dsimp only [G₁, P]
    linarith
  have h₂ (l : List Bool) (j : ℕ) (hj : j < l.length) (hl : l.length < B) :
      jumpMean (fun e => idealLayerReward l j e + G₂ (idealStep l j e)) ≤ G₂ l := by
    let P (e : OrientedJump) := walkPotential (idealStep l j e).length
    let H (e : OrientedJump) := idealLayerReward l j e + idealHighFraction (idealStep l j e)
    have hP := potential_summable hj hl
    have hH : JumpSummable H := jumpSummable_bounded (M := 2) (fun e => by
      have hr := idealLayerReward_bounds l j e
      have hf := ideal_fraction_bounds (idealStep l j e)
      rw [abs_of_nonneg (add_nonneg hr.1 hf.1)]
      exact (add_le_add hr.2 hf.2).trans_eq (by norm_num))
    have hJ : JumpSummable (fun e => (M / c) * U - (M / c) * P e) := by
      simpa only [sub_eq_add_neg, neg_mul] using
        (jumpSummable_const ((M / c) * U)).add (hP.scale (-(M / c)))
    have he : (fun e => idealLayerReward l j e + G₂ (idealStep l j e)) =
        fun e => H e + ((M / c) * U - (M / c) * P e) := by
      funext e
      dsimp [G₂, P, H]
      ring
    change jumpMean (fun e => idealLayerReward l j e + G₂ (idealStep l j e)) ≤ _
    rw [he, jumpMean_add hH hJ, jumpMean_affine hP]
    have h := mul_le_mul_of_nonneg_left (hδ l j hj) (show 0 ≤ M / c by positivity)
    change _ ≤ _ * jumpMean P at h
    have hcancel : M / c * (c / l.length) = M / l.length := by field_simp
    rw [mul_add, hcancel] at h
    have hp := layer_progress_mean hj
    dsimp only [G₂, P, H] at *
    change jumpMean _ ≤ idealHighFraction l + M / l.length at hp
    linarith
  refine ⟨G₁, G₂, ?_, fun l j hj hl => ⟨h₁ l j hj hl, h₂ l j hj hl⟩⟩
  intro l hn hl
  have hU : U ≤ A * Real.sqrt B := (hh B (by omega)).2
  have hBroot : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ B by omega))
  have h₁' : A / c ≤ C := by dsimp [C]; linarith [show 0 ≤ M / c * A by positivity]
  have h₂' : M / c * A + 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ A / c by positivity]
  exact ⟨⟨(hg₁ l hn hl).1, (hg₁ l hn hl).2.trans (calc
      _ ≤ ((B : ℝ) / c) * (A * Real.sqrt B) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = A / c * ((B : ℝ) * Real.sqrt B) := by ring
      _ ≤ _ := by simpa only [← mul_assoc] using
        mul_le_mul_of_nonneg_right h₁' (show 0 ≤ (B : ℝ) * Real.sqrt B by positivity))⟩,
    ⟨(hg₂ l hn hl).1, (hg₂ l hn hl).2.trans (calc
      _ ≤ (M / c) * (A * Real.sqrt B) + 1 := by gcongr
      _ ≤ (M / c * A + 1) * Real.sqrt B := by rw [add_mul, one_mul]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂' (Real.sqrt_nonneg _))⟩⟩

/-- Uniform finite-horizon bounds for the expected number of peels and completed layers
before the active length first reaches `B`. They hold for any rule choosing a valid
edge offset, including a most-central eligible rule. -/
theorem idealUntil_uniform_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 2 ≤ B → ∀ (edge : List Bool → ℕ),
      (∀ l, l ≠ [] → edge l < l.length) → ∀ n : ℕ,
      idealUntil B edge (fun _ _ => 1) n [false] ≤ C * (B : ℝ) * Real.sqrt B ∧
        idealUntil B edge (fun l e => idealLayerReward l (edge l) e) n [false] ≤
          C * Real.sqrt B := by
  obtain ⟨C, hC, h⟩ := idealGrowth_potentials
  refine ⟨C, hC, fun B hB edge hedge n => ?_⟩
  obtain ⟨g₁, g₂, hg, hs⟩ := h B hB
  have hn : [false] ≠ ([] : List Bool) := by simp
  have hl : ([false] : List Bool).length ≤ B := by simpa using (show 1 ≤ B by omega)
  exact ⟨(idealUntil_le hedge (fun l h₁ h₂ => (hg l h₁ h₂).1)
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun l hn hl => (hs l _ (hedge l hn) hl).1)
      n [false] hn hl).2.trans (hg _ hn hl).1.2,
    (idealUntil_le hedge (fun l h₁ h₂ => (hg l h₁ h₂).2)
      (fun l e => idealLayerReward_bounds l (edge l) e) (fun l hn hl => (hs l _ (hedge l hn) hl).2)
      n [false] hn hl).2.trans (hg _ hn hl).2.2⟩

/-- Supremum of the stopped finite-horizon expectations, for nonnegative rewards. -/
noncomputable def idealExpectedUntil (B : ℕ) (edge : List Bool → ℕ)
    (reward : List Bool → OrientedJump → ℝ) : ℝ :=
  sSup (Set.range (fun n => idealUntil B edge reward n [false]))

/-- Expected hitting time is of order `B^(3/2)` and the expected number of completed
layers before hitting is of order `sqrt B`. -/
theorem idealExpectedUntil_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 2 ≤ B → ∀ (edge : List Bool → ℕ),
      (∀ l, l ≠ [] → edge l < l.length) →
      idealExpectedUntil B edge (fun _ _ => 1) ≤ C * (B : ℝ) * Real.sqrt B ∧
      idealExpectedUntil B edge (fun l e => idealLayerReward l (edge l) e) ≤ C * Real.sqrt B := by
  obtain ⟨C, hC, h⟩ := idealUntil_uniform_bounds
  refine ⟨C, hC, fun B hB edge hedge => ⟨?_, ?_⟩⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro q ⟨n, hn⟩
    rw [← hn]
    exact (h B hB edge hedge n).1
  · apply csSup_le (Set.range_nonempty _)
    rintro q ⟨n, hn⟩
    rw [← hn]
    exact (h B hB edge hedge n).2

/-- Probability of exiting the interval `(-r,r)` by the time horizon, written as
backward recursion on independent increments with one-jump displacement `X`. -/
noncomputable def idealExit (X : OrientedJump → ℝ) (r : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if r ≤ |x| then 1 else 0
  | n + 1, x => if r ≤ |x| then 1 else jumpMean fun e => idealExit X r n (x + X e)

private theorem idealExit_bounds (X : OrientedJump → ℝ) (r : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ idealExit X r n x ∧ idealExit X r n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [idealExit]; split <;> norm_num
  | succ n ih =>
    rw [idealExit]
    split
    · norm_num
    · let F (e : OrientedJump) := idealExit X r n (x + X e)
      have hF : JumpSummable F := jumpSummable_bounded (M := 1) (fun e => by
        rw [abs_of_nonneg (ih _).1]
        exact (ih _).2)
      change 0 ≤ jumpMean F ∧ jumpMean F ≤ 1
      refine ⟨?_, ?_⟩
      · rw [← jumpMean_const 0]
        exact jumpMean_mono (jumpSummable_const 0) hF (fun e => (ih _).1)
      · rw [← jumpMean_const 1]
        exact jumpMean_mono hF (jumpSummable_const 1) (fun e => (ih _).2)

/-- The quadratic maximal inequality for bounded centered increments, in the same
finite-horizon form as the active-interval estimates. -/
theorem idealExit_bound (X : OrientedJump → ℝ) {r V M : ℝ}
    (hr : 0 < r) (hV : 0 ≤ V) (hX : ∀ e, |X e| ≤ M)
    (hcenter : jumpMean X = 0) (hvar : jumpMean (fun e => X e ^ 2) ≤ V)
    (n : ℕ) (x : ℝ) :
    idealExit X r n x ≤ (x ^ 2 + n * V) / r ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg (X .grow)).trans (hX .grow)
  have hXs := jumpSummable_bounded hX
  have hXs2 : JumpSummable (fun e => X e ^ 2) := jumpSummable_bounded (M := M ^ 2) (fun e => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (X e)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hX e) 2)
  have hsquare (x : ℝ) (n : ℕ) :
      jumpMean (fun e => ((x + X e) ^ 2 + n * V) / r ^ 2) =
        (x ^ 2 + n * V + jumpMean (fun e => X e ^ 2)) / r ^ 2 := by
    have he : (fun e => ((x + X e) ^ 2 + n * V) / r ^ 2) =
        fun e => (r ^ 2)⁻¹ * ((x ^ 2 + (n : ℝ) * V) + (2 * x * X e + X e ^ 2)) := by
      funext e
      ring
    rw [he, jumpMean_scale, jumpMean_add (jumpSummable_const _)
      ((hXs.scale (2 * x)).add hXs2), jumpMean_const,
      jumpMean_add (hXs.scale (2 * x)) hXs2, jumpMean_scale, hcenter]
    ring
  have hexit (x : ℝ) (hx : r ≤ |x|) (n : ℕ) : 1 ≤ (x ^ 2 + n * V) / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have hh := pow_le_pow_left₀ hr.le hx 2
    rw [sq_abs] at hh
    simpa only [one_mul] using hh.trans (le_add_of_nonneg_right (by positivity))
  induction n generalizing x with
  | zero =>
    rw [idealExit]
    split
    · exact hexit x ‹r ≤ |x|› 0
    · positivity
  | succ n ih =>
    rw [idealExit]
    split
    · exact hexit x ‹r ≤ |x|› (n + 1)
    · let P (e : OrientedJump) := idealExit X r n (x + X e)
      let Q (e : OrientedJump) := ((x + X e) ^ 2 + n * V) / r ^ 2
      have hP : JumpSummable P := jumpSummable_bounded (M := 1) (fun e => by
        have h := idealExit_bounds X r n (x + X e)
        rw [abs_of_nonneg h.1]
        exact h.2)
      have hQ : JumpSummable Q :=
        jumpSummable_bounded (M := ((|x| + M) ^ 2 + n * V) / r ^ 2) (fun e => by
          unfold Q
          rw [abs_of_nonneg (by positivity)]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          apply add_le_add_left
          rw [← sq_abs (x + X e)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans
            (add_le_add_right (hX e) _)) 2)
      change jumpMean P ≤ _
      refine (jumpMean_mono hP hQ (fun e => ih _)).trans ?_
      dsimp only [Q]
      rw [hsquare]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      push_cast
      linarith


/-- Perimeter displacement of an oriented jump. -/
def jumpIncrement : OrientedJump → ℤ
  | .grow => 1
  | .left k | .right k => -(k : ℤ)

/-- Replace downward jumps of size at least `m` by zero displacement. -/
noncomputable def truncatedIncrement (m : ℕ) (e : OrientedJump) : ℝ :=
  if e.loss < m then (jumpIncrement e : ℝ) else 0

/-- Center the truncated increments under the independent jump law. -/
noncomputable def centeredTruncatedIncrement (m : ℕ) (e : OrientedJump) : ℝ :=
  truncatedIncrement m e - jumpMean (truncatedIncrement m)

private theorem abs_truncatedIncrement (m : ℕ) (e : OrientedJump) :
    |truncatedIncrement m e| ≤ (m : ℝ) + 1 := by
  unfold truncatedIncrement
  split
  · rename_i h
    cases e with
    | grow => simp [jumpIncrement]
    | left k | right k =>
      change k < m at h
      simpa [jumpIncrement] using
        (show (k : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast (show k ≤ m + 1 by omega))
  · rw [abs_zero]
    positivity

private theorem jumpMean_truncatedIncrement {m : ℕ} (hm : 1 ≤ m) :
    jumpMean (truncatedIncrement m) = 2 * tailMoment m := by
  have hg : truncatedIncrement m .grow = 1 := by
    simp [truncatedIncrement, OrientedJump.loss, jumpIncrement, Nat.ne_of_gt hm]
  have h (k : ℕ) : orientedJumpWeight k *
      (truncatedIncrement m (.left k) + truncatedIncrement m (.right k)) =
        if k < m then -2 * ((k : ℝ) * orientedJumpWeight k) else 0 := by
    by_cases hk : k < m <;>
      simp [truncatedIncrement, OrientedJump.loss, jumpIncrement, hk]
    ring
  unfold jumpMean
  rw [hg]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk =>
    ite_eq_right (fun h => hk (Finset.mem_range.mpr h)))]
  rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk)),
    ← Finset.mul_sum]
  have ht := orientedJumpWeight_first_summable.sum_add_tsum_nat_add m
  rw [(orientedJumpWeight_tail_first hm).tsum_eq] at ht
  have hn := orientedJumpWeight_normalized_centered.2
  rw [← ht] at hn
  linarith

private theorem jumpMean_truncatedSecond {m : ℕ} (hm : 1 ≤ m) :
    jumpMean (fun e => truncatedIncrement m e ^ 2) =
      1 / Real.sqrt 3 + 2 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 * orientedJumpWeight k := by
  have hg : truncatedIncrement m .grow = 1 := by
    simp [truncatedIncrement, OrientedJump.loss, jumpIncrement, Nat.ne_of_gt hm]
  have h (k : ℕ) : orientedJumpWeight k *
      (truncatedIncrement m (.left k) ^ 2 + truncatedIncrement m (.right k) ^ 2) =
        if k < m then 2 * ((k : ℝ) ^ 2 * orientedJumpWeight k) else 0 := by
    by_cases hk : k < m <;>
      simp [truncatedIncrement, OrientedJump.loss, jumpIncrement, hk]
    ring
  unfold jumpMean
  dsimp only
  rw [hg, one_pow, mul_one]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk =>
    ite_eq_right (fun h => hk (Finset.mem_range.mpr h)))]
  rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk)), Finset.mul_sum]

private theorem centeredTruncated_moments (m : ℕ) :
    jumpMean (centeredTruncatedIncrement m) = 0 ∧
      jumpMean (fun e => centeredTruncatedIncrement m e ^ 2) =
        jumpMean (fun e => truncatedIncrement m e ^ 2) -
          jumpMean (truncatedIncrement m) ^ 2 := by
  let X := truncatedIncrement m
  let μ := jumpMean X
  have hX := jumpSummable_bounded (abs_truncatedIncrement m)
  have hX2 : JumpSummable (fun e => X e ^ 2) :=
    jumpSummable_bounded (M := ((m : ℝ) + 1) ^ 2) (fun e => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncatedIncrement m e) 2)
  change jumpMean (fun e => X e - μ) = 0 ∧
    jumpMean (fun e => (X e - μ) ^ 2) = jumpMean (fun e => X e ^ 2) - μ ^ 2
  constructor
  · simp only [sub_eq_add_neg]
    rw [jumpMean_add hX (jumpSummable_const (-μ)), jumpMean_const, add_neg_cancel]
  · have he : (fun e => (X e - μ) ^ 2) =
        fun e => X e ^ 2 + (-(2 * μ) * X e + μ ^ 2) := by
      funext e
      ring
    rw [he, jumpMean_add hX2 ((hX.scale (-(2 * μ))).add (jumpSummable_const (μ ^ 2))),
      jumpMean_add (hX.scale (-(2 * μ))) (jumpSummable_const (μ ^ 2)), jumpMean_const,
      jumpMean_scale]
    change _ = jumpMean (fun e => X e ^ 2) - (jumpMean X) ^ 2
    dsimp only [μ]
    ring

/-- The maximal estimate for the actual centered truncated jump law. Its variance
is bounded uniformly by a constant times the square root of the cutoff. -/
theorem idealExit_centeredTruncated :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {r : ℝ}, 0 < r → ∀ n : ℕ,
      idealExit (centeredTruncatedIncrement m) r n 0 ≤ n * (C * Real.sqrt m) / r ^ 2 := by
  obtain ⟨C, hC, hsecond⟩ := orientedJumpWeight_truncated_second
  let D := 1 / Real.sqrt 3 + 2 * C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun {m} hm {r} hr n => ?_⟩
  have hroot : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  have hvar : jumpMean (fun e => centeredTruncatedIncrement m e ^ 2) ≤ D * Real.sqrt m := by
    rw [(centeredTruncated_moments m).2, jumpMean_truncatedSecond hm]
    dsimp [D]
    nlinarith [hsecond m, mul_nonneg (show 0 ≤ 1 / Real.sqrt (3 : ℝ) by positivity)
      (sub_nonneg.mpr hroot), mul_le_mul_of_nonneg_left (hsecond m) (by norm_num : (0 : ℝ) ≤ 2),
      sq_nonneg (jumpMean (truncatedIncrement m))]
  have hbound (e : OrientedJump) :
      |centeredTruncatedIncrement m e| ≤ (m : ℝ) + 1 + |jumpMean (truncatedIncrement m)| :=
    (abs_sub _ _).trans (add_le_add_left (abs_truncatedIncrement m e) _)
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
    idealExit_bound _ hr (by positivity) hbound (centeredTruncated_moments m).1 hvar n 0

/-- Suppressing large negative jumps produces a positive drift of order
the inverse square root of the cutoff. -/
theorem truncatedIncrement_drift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      0 ≤ jumpMean (truncatedIncrement m) ∧
        jumpMean (truncatedIncrement m) ≤ C * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨_, _, C, _, _, hC, h⟩ := orientedJumpWeight_tail_bounds
  refine ⟨2 * C, by positivity, fun {m} hm => ?_⟩
  rw [jumpMean_truncatedIncrement hm]
  refine ⟨?_, ?_⟩
  · unfold tailMoment
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (orientedJumpWeight_pos m).le)
  · have hh := (h m hm).2.2
    rw [(orientedJumpWeight_tail_first hm).tsum_eq] at hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)

/-- The indicator of an event on one oriented jump. -/
noncomputable def jumpIndicator (p : OrientedJump → Prop) (e : OrientedJump) : ℝ :=
  if p e then 1 else 0

/-- Per-step mass of suppressed jumps, counting both orientations. -/
theorem jumpMean_largeJump {m : ℕ} (hm : 1 ≤ m) :
    jumpMean (jumpIndicator (fun e => m ≤ e.loss)) = 2 * tailMass m := by
  have hg : jumpIndicator (fun e => m ≤ e.loss) .grow = 0 := by
    have hh : ¬ m ≤ OrientedJump.grow.loss := by
      change ¬ m ≤ 0
      omega
    simp [jumpIndicator, hh]
  have he (k : ℕ) :
      orientedJumpWeight k *
        (jumpIndicator (fun e => m ≤ e.loss) (.left k) +
          jumpIndicator (fun e => m ≤ e.loss) (.right k)) =
        if m ≤ k then 2 * orientedJumpWeight k else 0 := by
    by_cases hk : m ≤ k
    · simp [jumpIndicator, OrientedJump.loss, hk]
      ring
    · simp [jumpIndicator, OrientedJump.loss, hk]
  unfold jumpMean
  rw [hg, mul_zero, zero_add]
  simp_rw [he]
  have hs : Summable (fun k : ℕ => if m ≤ k then 2 * orientedJumpWeight k else 0) :=
    (orientedJumpWeight_summable.mul_left 2).of_nonneg_of_le
      (fun k => by split <;> have := (orientedJumpWeight_pos k).le <;> positivity)
      (fun k => by
        split
        · exact le_rfl
        · exact mul_nonneg (by norm_num) (orientedJumpWeight_pos k).le)
  have ht := hs.sum_add_tsum_nat_add m
  have hzero : (∑ k ∈ Finset.range m, if m ≤ k then 2 * orientedJumpWeight k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => ite_eq_right (not_le_of_gt (Finset.mem_range.mp hk))
  rw [hzero, zero_add] at ht
  simp only [Nat.le_add_left, ite_true, tsum_mul_left,
    (orientedJumpWeight_tail hm).tsum_eq] at ht
  exact ht.symm

/-- Comparison of two walks driven by the same oriented jumps. Outside a bad set the
increments differ by at most `δ`; the probability cost of the bad set is charged at
each step. The radius margin is allowed to accumulate deterministically. -/
theorem idealExit_compare (X Y : OrientedJump → ℝ) (bad : OrientedJump → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgood : ∀ e, ¬ bad e → |X e - Y e| ≤ δ)
    (n : ℕ) {r R x y : ℝ} (hgap : r + |x - y| + n * δ ≤ R) :
    idealExit X R n x ≤ idealExit Y r n y +
      n * jumpMean (jumpIndicator bad) := by
  let b := jumpMean (jumpIndicator bad)
  have hb : 0 ≤ b := by
    have hs : JumpSummable (jumpIndicator bad) :=
      jumpSummable_bounded (M := 1) (fun e => by unfold jumpIndicator; split <;> norm_num)
    exact (jumpMean_const 0).symm.trans_le
      (jumpMean_mono (jumpSummable_const 0) hs (fun e => by
        unfold jumpIndicator; split <;> norm_num))
  change _ ≤ _ + n * b
  induction n generalizing x y with
  | zero =>
    simp only [idealExit, Nat.cast_zero, zero_mul, add_zero] at hgap ⊢
    split
    · rename_i hx
      have hy : r ≤ |y| := by
        have hxy := abs_add_le (x - y) y
        rw [sub_add_cancel] at hxy
        linarith
      rw [ite_eq_left hy]
    · split <;> norm_num
  | succ n ih =>
    by_cases hy : r ≤ |y|
    · have hY : idealExit Y r (n + 1) y = 1 := by rw [idealExit, ite_eq_left hy]
      rw [hY]
      exact (idealExit_bounds X R _ _).2.trans (le_add_of_nonneg_right (by positivity))
    have hx : ¬ R ≤ |x| := by
      have hxy := abs_add_le (x - y) y
      rw [sub_add_cancel] at hxy
      have hnon : 0 ≤ (↑(n + 1 : ℕ) : ℝ) * δ := by positivity
      linarith [lt_of_not_ge hy]
    simp only [idealExit, ite_eq_right hx, ite_eq_right hy]
    let F (e : OrientedJump) := idealExit X R n (x + X e)
    let G (e : OrientedJump) := idealExit Y r n (y + Y e)
    let B := jumpIndicator bad
    have hF : JumpSummable F := jumpSummable_bounded (M := 1) (fun e => by
      obtain ⟨hl, hu⟩ := idealExit_bounds X R n (x + X e)
      rwa [abs_of_nonneg hl])
    have hG : JumpSummable G := jumpSummable_bounded (M := 1) (fun e => by
      obtain ⟨hl, hu⟩ := idealExit_bounds Y r n (y + Y e)
      rwa [abs_of_nonneg hl])
    have hB : JumpSummable B := jumpSummable_bounded (M := 1) (fun e => by
      unfold B jumpIndicator
      split <;> norm_num)
    have hstep (e : OrientedJump) : F e ≤ G e + ((n : ℝ) * b + B e) := by
      by_cases he : bad e
      · have hGb := (idealExit_bounds Y r n (y + Y e)).1
        have hFb := (idealExit_bounds X R n (x + X e)).2
        have hn : 0 ≤ (n : ℝ) * b := by positivity
        simp only [B, jumpIndicator, he, ite_true]
        dsimp only [F, G]
        linarith
      · simp only [B, jumpIndicator, he, ite_false, add_zero]
        apply ih
        have habs : |x + X e - (y + Y e)| ≤ |x - y| + δ := by
          rw [show x + X e - (y + Y e) = (x - y) + (X e - Y e) by ring]
          exact (abs_add_le ..).trans (add_le_add_right (hgood e he) _)
        push_cast at hgap
        linarith
    have hh := jumpMean_mono hF (hG.add ((jumpSummable_const ((n : ℝ) * b)).add hB)) hstep
    rw [jumpMean_add hG ((jumpSummable_const ((n : ℝ) * b)).add hB),
      jumpMean_add (jumpSummable_const ((n : ℝ) * b)) hB, jumpMean_const] at hh
    change jumpMean F ≤ jumpMean G + ((n : ℝ) * b + b) at hh
    push_cast
    linarith

/-- The exit estimate for the original walk follows from the centered truncated walk
with a deterministic drift allowance and a union bound for suppressed jumps. -/
theorem idealExit_truncation_compare {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {r R : ℝ}
    (hgap : r + n * |jumpMean (truncatedIncrement m)| ≤ R) :
    idealExit (fun e => (jumpIncrement e : ℝ)) R n 0 ≤
      idealExit (centeredTruncatedIncrement m) r n 0 +
        n * (2 * tailMass m) := by
  have he (e : OrientedJump) (h : ¬ m ≤ e.loss) :
      |(jumpIncrement e : ℝ) - centeredTruncatedIncrement m e| ≤
        |jumpMean (truncatedIncrement m)| := by
    unfold centeredTruncatedIncrement truncatedIncrement
    rw [ite_eq_left (Nat.lt_of_not_ge h)]
    rw [sub_sub_cancel]
  have h := idealExit_compare (fun e => (jumpIncrement e : ℝ))
    (centeredTruncatedIncrement m) (fun e => m ≤ e.loss) (abs_nonneg _) he n
    (r := r) (R := R) (x := 0) (y := 0) (by simpa only [sub_self, abs_zero, add_zero] using hgap)
  rwa [jumpMean_largeJump hm] at h

/-- Survival in the walk up to the horizon with jumps in a bad set disallowed. -/
noncomputable def idealRestrictedStay (X : OrientedJump → ℝ) (bad : OrientedJump → Prop)
    (r : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if r ≤ |x| then 0 else 1
  | n + 1, x => if r ≤ |x| then 0 else
      jumpMean fun e => if bad e then 0 else idealRestrictedStay X bad r n (x + X e)

/-- The killed-walk recursion takes values in the unit interval. -/
theorem idealRestrictedStay_bounds (X : OrientedJump → ℝ) (bad : OrientedJump → Prop)
    (r : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ idealRestrictedStay X bad r n x ∧ idealRestrictedStay X bad r n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [idealRestrictedStay]; split <;> norm_num
  | succ n ih =>
    rw [idealRestrictedStay]
    split
    · norm_num
    · let F (e : OrientedJump) := if bad e then 0 else idealRestrictedStay X bad r n (x + X e)
      have hF (e : OrientedJump) : 0 ≤ F e ∧ F e ≤ 1 := by
        unfold F
        split
        · norm_num
        · exact ih _
      have hs := jumpSummable_bounded (F := F)
        (fun e => by rw [abs_of_nonneg (hF e).1]; exact (hF e).2)
      change 0 ≤ jumpMean F ∧ jumpMean F ≤ 1
      refine ⟨?_, ?_⟩
      · rw [← jumpMean_const 0]
        exact jumpMean_mono (jumpSummable_const 0) hs (fun e => (hF e).1)
      · rw [← jumpMean_const 1]
        exact jumpMean_mono hs (jumpSummable_const 1) (fun e => (hF e).2)

/-- The probability that every jump is allowed and the path stays inside exceeds the
mass of allowed traces minus the mass of exits. -/
theorem idealRestrictedStay_lower (X : OrientedJump → ℝ) (bad : OrientedJump → Prop)
    (r : ℝ) (n : ℕ) (x : ℝ) :
    (1 - jumpMean (jumpIndicator bad)) ^ n ≤
      idealRestrictedStay X bad r n x + idealExit X r n x := by
  let G := fun e => (1 : ℝ) - jumpIndicator bad e
  let p := jumpMean G
  have hG (e : OrientedJump) : 0 ≤ G e ∧ G e ≤ 1 := by
    unfold G jumpIndicator
    split <;> norm_num
  have hsG := jumpSummable_bounded (F := G)
    (fun e => by rw [abs_of_nonneg (hG e).1]; exact (hG e).2)
  have hi : JumpSummable (jumpIndicator bad) := jumpSummable_bounded (M := 1)
    (by intro e; unfold jumpIndicator; split <;> norm_num)
  have he : p = 1 - jumpMean (jumpIndicator bad) := by
    simpa only [p, G, one_mul] using jumpMean_affine hi 1 1
  rw [← he]
  have hp0 : 0 ≤ p := (jumpMean_const 0).symm.trans_le
    (jumpMean_mono (jumpSummable_const 0) hsG (fun e => (hG e).1))
  have hp1 : p ≤ 1 := (jumpMean_mono hsG (jumpSummable_const 1) (fun e => (hG e).2)).trans_eq
    (jumpMean_const 1)
  induction n generalizing x with
  | zero => simp only [pow_zero, idealRestrictedStay, idealExit]; split <;> norm_num
  | succ n ih =>
    by_cases hx : r ≤ |x|
    · simp only [idealRestrictedStay, idealExit, ite_eq_left hx, zero_add]
      exact pow_le_one₀ hp0 hp1
    simp only [idealRestrictedStay, idealExit, ite_eq_right hx]
    let F (e : OrientedJump) := if bad e then 0 else idealRestrictedStay X bad r n (x + X e)
    let H (e : OrientedJump) := idealExit X r n (x + X e)
    have hF (e : OrientedJump) : 0 ≤ F e ∧ F e ≤ 1 := by
      unfold F
      split
      · norm_num
      · exact idealRestrictedStay_bounds X bad r n _
    have hsF := jumpSummable_bounded (fun e => by rw [abs_of_nonneg (hF e).1]; exact (hF e).2)
    have hsH := jumpSummable_bounded (F := H) (fun e => by
      rw [abs_of_nonneg (idealExit_bounds X r n _).1]
      exact (idealExit_bounds X r n _).2)
    change p ^ (n + 1) ≤ jumpMean F + jumpMean H
    rw [← jumpMean_add hsF hsH, pow_succ, ← jumpMean_scale]
    apply jumpMean_mono (hsG.scale _) (hsF.add hsH)
    intro e
    by_cases h : bad e
    · simpa [G, jumpIndicator, F, h] using (idealExit_bounds X r n (x + X e)).1
    · simpa [G, jumpIndicator, F, H, h] using ih (x + X e)

end LemmaF
end PlanarMapsGrowthFragmentations
