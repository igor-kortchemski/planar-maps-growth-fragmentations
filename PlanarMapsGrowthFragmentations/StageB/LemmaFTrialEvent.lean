/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import PlanarMapsGrowthFragmentations.StageB.LemmaFControlledMass

/-!
# Measurable independent phase-two events
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

private def jumpEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ OrientedJump where
  toFun
    | .inl _ => .grow
    | .inr (.inl k) => .left k
    | .inr (.inr k) => .right k
  invFun
    | .grow => .inl ()
    | .left k => .inr (.inl k)
    | .right k => .inr (.inr k)
  left_inv := by rintro (_ | k | k) <;> rfl
  right_inv := by intro e; cases e <;> rfl

instance : Countable OrientedJump := Function.Injective.countable jumpEquiv.symm.injective

private theorem tsum_jump (F : OrientedJump → ℝ≥0∞) :
    ∑' e, F e = F .grow + ∑' k, (F (.left k) + F (.right k)) := by
  rw [← jumpEquiv.tsum_eq F, Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, tsum_fintype, ENNReal.tsum_add]
  simp [jumpEquiv]

/-- The probability of a single oriented perimeter jump. -/
noncomputable def idealJumpLaw : PMF OrientedJump :=
  ⟨fun e => ENNReal.ofReal (match e with
      | .grow => 1 / Real.sqrt 3
      | .left k | .right k => orientedJumpWeight k), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [tsum_jump]
    change ENNReal.ofReal (1 / Real.sqrt 3) +
      (∑' k, (ENNReal.ofReal (orientedJumpWeight k) + ENNReal.ofReal (orientedJumpWeight k))) = 1
    have hh (k : ℕ) : ENNReal.ofReal (orientedJumpWeight k) +
        ENNReal.ofReal (orientedJumpWeight k) = ENNReal.ofReal (2 * orientedJumpWeight k) := by
      rw [two_mul, ENNReal.ofReal_add (orientedJumpWeight_pos k).le (orientedJumpWeight_pos k).le]
    simp_rw [hh]
    have hnon (k : ℕ) : 0 ≤ 2 * orientedJumpWeight k :=
      mul_nonneg (by norm_num) (orientedJumpWeight_pos k).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnon (orientedJumpWeight_summable.mul_left 2),
      tsum_mul_left,
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by norm_num) (tsum_nonneg fun k => (orientedJumpWeight_pos k).le)),
      orientedJumpWeight_normalized_centered.1, ENNReal.ofReal_one]⟩

/-- Integration of a bounded nonnegative function against the one-jump law. -/
theorem idealJumpLaw_expect (F : OrientedJump → ℝ) {M : ℝ}
    (hF : ∀ e, 0 ≤ F e) (hF' : ∀ e, F e ≤ M) :
    ∑' e, idealJumpLaw e * ENNReal.ofReal (F e) = ENNReal.ofReal (jumpMean F) := by
  rw [tsum_jump, jumpMean]
  have hw (k : ℕ) : 0 ≤ orientedJumpWeight k := (orientedJumpWeight_pos k).le
  have hh (k : ℕ) :
      idealJumpLaw (.left k) * ENNReal.ofReal (F (.left k)) +
        idealJumpLaw (.right k) * ENNReal.ofReal (F (.right k)) =
        ENNReal.ofReal (orientedJumpWeight k * (F (.left k) + F (.right k))) := by
    change ENNReal.ofReal (orientedJumpWeight k) * _ + ENNReal.ofReal (orientedJumpWeight k) * _ = _
    rw [← ENNReal.ofReal_mul (hw k), ← ENNReal.ofReal_mul (hw k),
      ← ENNReal.ofReal_add (mul_nonneg (hw k) (hF _)) (mul_nonneg (hw k) (hF _)), mul_add]
  simp_rw [hh]
  have hnon (k : ℕ) : 0 ≤ orientedJumpWeight k * (F (.left k) + F (.right k)) :=
    mul_nonneg (hw k) (add_nonneg (hF _) (hF _))
  have hs : Summable (fun k : ℕ => orientedJumpWeight k * (F (.left k) + F (.right k))) :=
    Summable.of_nonneg_of_le hnon (fun k =>
      mul_le_mul_of_nonneg_left (add_le_add (hF' _) (hF' _)) (hw k))
      (orientedJumpWeight_summable.mul_right (M + M))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs]
  change ENNReal.ofReal (1 / Real.sqrt 3) * _ + _ = _
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hF _)) (tsum_nonneg hnon)]

/-- The independent jump history, in chronological order. -/
noncomputable def idealTraceLaw : ℕ → PMF (List OrientedJump)
  | 0 => PMF.pure []
  | n + 1 => idealJumpLaw.bind fun e => (idealTraceLaw n).map (List.cons e)

instance idealTraceMeasurableSpace : MeasurableSpace (List OrientedJump) := ⊤

instance : DiscreteMeasurableSpace (List OrientedJump) := ⟨fun _ => trivial⟩

/-- The first jump of a nonempty independent trace has the one-jump law. -/
theorem idealTraceLaw_succ (n : ℕ) (S : Set (List OrientedJump)) :
    (idealTraceLaw (n + 1)).toMeasure S =
      ∑' e, idealJumpLaw e * (idealTraceLaw n).toMeasure (List.cons e ⁻¹' S) := by
  rw [idealTraceLaw, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  simp only [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete]

/-- The background event keeps every jump allowed and every prefix within the radius. -/
def BackgroundControlled (X : OrientedJump → ℝ) (bad : OrientedJump → Prop) (r : ℝ) :
    ℝ → List OrientedJump → Prop
  | x, [] => |x| < r
  | x, e :: trace => |x| < r ∧ ¬ bad e ∧ BackgroundControlled X bad r (x + X e) trace

/-- The background event has the mass given by the killed-walk recursion. -/
theorem idealTraceLaw_background (X : OrientedJump → ℝ) (bad : OrientedJump → Prop)
    (r : ℝ) (n : ℕ) (x : ℝ) :
    (idealTraceLaw n).toMeasure {trace | BackgroundControlled X bad r x trace} =
      ENNReal.ofReal (idealRestrictedStay X bad r n x) := by
  induction n generalizing x with
  | zero =>
    rw [idealTraceLaw, PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
    by_cases h : r ≤ |x| <;> simp [BackgroundControlled, idealRestrictedStay, h, ← not_le]
  | succ n ih =>
    rw [idealTraceLaw_succ, idealRestrictedStay]
    by_cases h : r ≤ |x|
    · have he (e : OrientedJump) :
          List.cons e ⁻¹' {trace | BackgroundControlled X bad r x trace} = ∅ := by
        ext t; simp [BackgroundControlled, not_lt_of_ge h]
      simp [h, he]
    · rw [ite_eq_right h]
      let F (e : OrientedJump) := if bad e then 0 else idealRestrictedStay X bad r n (x + X e)
      have he (e : OrientedJump) :
          (idealTraceLaw n).toMeasure
            (List.cons e ⁻¹' {trace | BackgroundControlled X bad r x trace}) =
            ENNReal.ofReal (F e) := by
        by_cases hb : bad e
        · have hs : List.cons e ⁻¹' {trace | BackgroundControlled X bad r x trace} = ∅ := by
            ext t; simp [BackgroundControlled, hb]
          simp [hs, F, hb]
        · have hs : List.cons e ⁻¹' {trace | BackgroundControlled X bad r x trace} =
              {trace | BackgroundControlled X bad r (x + X e) trace} := by
            ext t; simp [BackgroundControlled, hb, lt_of_not_ge h]
          simpa only [hs, F, ite_eq_right hb] using ih (x + X e)
      simp_rw [he]
      exact idealJumpLaw_expect F (M := 1) (fun e => by
        unfold F; split
        · exact le_rfl
        · exact (idealRestrictedStay_bounds X bad r n _).1) (fun e => by
        unfold F; split
        · norm_num
        · exact (idealRestrictedStay_bounds X bad r n _).2)

/-- A marked jump has size in the target window and the orientation prescribed
by the history immediately before the jump. -/
def TargetOriented (s : ℕ) (right : Bool) : OrientedJump → Prop
  | .grow => False
  | .left k => right = false ∧ k ∈ Finset.Ico (s ^ 2) (2 * s ^ 2)
  | .right k => right = true ∧ k ∈ Finset.Ico (s ^ 2) (2 * s ^ 2)

private theorem target_tsum (s : ℕ) (right : Bool) :
    (∑' e, if TargetOriented s right e then idealJumpLaw e else 0) =
      ENNReal.ofReal (targetJumpMass s) := by
  rw [tsum_jump]
  have hg : ¬ TargetOriented s right .grow := id
  rw [ite_eq_right hg, zero_add]
  cases right <;>
    simp only [TargetOriented, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
      ite_false, zero_add, add_zero] <;>
    rw [targetJumpMass, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => (orientedJumpWeight_pos k).le)] <;>
    rw [tsum_eq_sum (s := Finset.Ico (s ^ 2) (2 * s ^ 2)) (fun k hk => ite_eq_right hk)] <;>
    apply Finset.sum_congr rfl <;>
    intro k hk <;>
    rw [ite_eq_left hk] <;>
    rfl

/-- The trial event has exactly one marked jump. The background displacement is
tracked with that jump deleted. The orientation rule reads the reversed past. -/
def MarkedControlled (s : ℕ) (right : List OrientedJump → Bool) :
    List OrientedJump → ℝ → List OrientedJump → Prop
  | _, _, [] => False
  | past, x, e :: trace => |x| < (s ^ 2 : ℕ) ∧
      (if e.loss < s ^ 2 then
        MarkedControlled s right (e :: past) (x + (jumpIncrement e : ℝ)) trace
      else TargetOriented s (right past) e ∧
        BackgroundControlled (fun u => (jumpIncrement u : ℝ)) (fun u => s ^ 2 ≤ u.loss)
          (s ^ 2 : ℕ) x trace)

private noncomputable def bgMass (s n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (idealTraceLaw n).toMeasure {trace |
    BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun e => s ^ 2 ≤ e.loss)
      (s ^ 2 : ℕ) x trace}

private theorem bgMass_succ (s n : ℕ) (x : ℝ) (hx : |x| < (s ^ 2 : ℕ)) :
    bgMass s (n + 1) x = ∑' e, idealJumpLaw e *
      if e.loss < s ^ 2 then bgMass s n (x + (jumpIncrement e : ℝ)) else 0 := by
  rw [bgMass, idealTraceLaw_succ]
  congr 1
  funext e
  congr 1
  by_cases he : e.loss < s ^ 2
  · rw [ite_eq_left he, bgMass]
    congr 1
    ext t
    simp [BackgroundControlled, Nat.not_le.mpr he,
      show |x| < (s : ℝ) ^ 2 by simpa only [Nat.cast_pow] using hx]
  · rw [ite_eq_right he, ← measure_empty (μ := (idealTraceLaw n).toMeasure)]
    congr 1
    ext t
    simp [BackgroundControlled, Nat.le_of_not_gt he]

private theorem bgMass_zero_of_le (s n : ℕ) (x : ℝ) (hx : (s ^ 2 : ℕ) ≤ |x|) :
    bgMass s n x = 0 := by
  have he : {trace | BackgroundControlled (fun e => (jumpIncrement e : ℝ))
      (fun e => s ^ 2 ≤ e.loss) (s ^ 2 : ℕ) x trace} = ∅ := by
    ext trace
    have hn : ¬ |x| < (s : ℝ) ^ 2 := by simpa only [Nat.cast_pow] using not_lt_of_ge hx
    cases trace <;> simp [BackgroundControlled, hn]
  rw [bgMass, he, measure_empty]

private theorem marked_mass (s : ℕ) (right : List OrientedJump → Bool)
    (n : ℕ) (past : List OrientedJump) (x : ℝ) :
    (idealTraceLaw n).toMeasure {trace | MarkedControlled s right past x trace} =
      (n : ℝ≥0∞) * ENNReal.ofReal (targetJumpMass s) * bgMass s (n - 1) x := by
  induction n generalizing past x with
  | zero =>
    rw [idealTraceLaw, PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
    simp [MarkedControlled]
  | succ n ih =>
    rw [idealTraceLaw_succ]
    by_cases hx : |x| < (s ^ 2 : ℕ)
    swap
    · have he (e : OrientedJump) :
          List.cons e ⁻¹' {trace | MarkedControlled s right past x trace} = ∅ := by
        have hn : ¬ |x| < (s : ℝ) ^ 2 := by simpa only [Nat.cast_pow] using hx
        ext t; simp [MarkedControlled, hn]
      simp [he, bgMass_zero_of_le s _ x (le_of_not_gt hx)]
    have hx' : |x| < (s : ℝ) ^ 2 := by simpa only [Nat.cast_pow] using hx
    let c := ENNReal.ofReal (targetJumpMass s)
    let background := fun e => if e.loss < s ^ 2 then
      bgMass s (n - 1) (x + (jumpIncrement e : ℝ)) else 0
    have hlaw (e : OrientedJump) :
        (idealTraceLaw n).toMeasure (List.cons e ⁻¹'
          {trace | MarkedControlled s right past x trace}) =
          ((n : ℝ≥0∞) * c) * background e +
            (if TargetOriented s (right past) e then 1 else 0) * bgMass s n x := by
      by_cases he : e.loss < s ^ 2
      · have ht : ¬ TargetOriented s (right past) e := by
          cases e with
          | grow => exact id
          | left k => exact fun hh => (Nat.not_le_of_lt he) (Finset.mem_Ico.mp hh.2).1
          | right k => exact fun hh => (Nat.not_le_of_lt he) (Finset.mem_Ico.mp hh.2).1
        have hpre : List.cons e ⁻¹' {trace | MarkedControlled s right past x trace} =
            {trace | MarkedControlled s right (e :: past) (x + (jumpIncrement e : ℝ)) trace} := by
          ext t; simp [MarkedControlled, he, hx']
        rw [hpre, ih]
        simp [background, he, ht, c]
      · by_cases ht : TargetOriented s (right past) e
        · have hpre : List.cons e ⁻¹' {trace | MarkedControlled s right past x trace} =
              {trace | BackgroundControlled (fun u => (jumpIncrement u : ℝ))
                (fun u => s ^ 2 ≤ u.loss) (s ^ 2 : ℕ) x trace} := by
            ext t; simp [MarkedControlled, he, ht, hx']
          simp [hpre, background, he, ht, bgMass]
        · have hpre : List.cons e ⁻¹' {trace | MarkedControlled s right past x trace} = ∅ := by
            ext t; simp [MarkedControlled, he, ht]
          simp [hpre, background, he, ht]
    have hsplit (e : OrientedJump) :
        idealJumpLaw e * (((n : ℝ≥0∞) * c) * background e +
          (if TargetOriented s (right past) e then 1 else 0) * bgMass s n x) =
        ((n : ℝ≥0∞) * c) * (idealJumpLaw e * background e) +
          (if TargetOriented s (right past) e then idealJumpLaw e else 0) * bgMass s n x := by
      by_cases ht : TargetOriented s (right past) e <;> simp [ht, mul_add, mul_left_comm, mul_assoc]
    simp_rw [hlaw, hsplit]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, target_tsum]
    change _ = ((n + 1 : ℕ) : ℝ≥0∞) * c * bgMass s n x
    cases n with
    | zero => simp [c]
    | succ k =>
      have he : (∑' e, idealJumpLaw e * background e) = bgMass s (k + 1) x :=
        (bgMass_succ s k x hx).symm
      rw [he]
      change (↑(k + 1 : ℕ) * c) * bgMass s (k + 1) x + c * bgMass s (k + 1) x =
        ↑(k + 1 + 1 : ℕ) * c * bgMass s (k + 1) x
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- At the rounded-up phase-two horizon, the measurable marked event has uniformly
positive probability, for any choice of orientation based on the past. -/
theorem idealTraceLaw_phaseTwo_success :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ s : ℕ, 1 ≤ s →
      ∀ right : List OrientedJump → Bool,
        let n := ⌈a * (s : ℝ) ^ 3⌉₊
        let success := {trace | MarkedControlled s right [] 0 trace}
        MeasurableSet success ∧ ENNReal.ofReal ε ≤ (idealTraceLaw n).toMeasure success := by
  obtain ⟨a, ε, ha, hε, h⟩ := phaseTwo_controlled_mass
  refine ⟨a, ε, ha, hε, fun s hs right => ⟨MeasurableSet.of_discrete, ?_⟩⟩
  have hm : 0 ≤ targetJumpMass s :=
    Finset.sum_nonneg fun k _ => (orientedJumpWeight_pos k).le
  rw [marked_mass, bgMass, idealTraceLaw_background, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hm)]
  exact ENNReal.ofReal_le_ofReal (h s hs)

/-- Prepending a step adds the step to every nonempty prefix displacement. -/
def prefixDisplacements (X : OrientedJump → ℝ) : List OrientedJump → List ℝ
  | [] => [0]
  | e :: trace => 0 :: (prefixDisplacements X trace).map (fun d => X e + d)

private theorem background_prefix {X : OrientedJump → ℝ} {bad : OrientedJump → Prop}
    {r x : ℝ} {trace : List OrientedJump} (h : BackgroundControlled X bad r x trace)
    {d : ℝ} (hd : d ∈ prefixDisplacements X trace) : |x + d| < r := by
  induction trace generalizing x d with
  | nil =>
    have hd0 : d = 0 := by simpa [prefixDisplacements] using hd
    simpa [hd0, BackgroundControlled] using h
  | cons e t ih =>
    rcases List.mem_cons.mp hd with hd0 | hd'
    · simpa [hd0] using h.1
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd'
      simpa only [add_assoc] using ih h.2.2 hy

private theorem target_increment {s : ℕ} {right : Bool} {e : OrientedJump}
    (h : TargetOriented s right e) : |(jumpIncrement e : ℝ)| < 2 * ((s ^ 2 : ℕ) : ℝ) := by
  cases e with
  | grow => exact False.elim h
  | left k =>
    have hk := (Finset.mem_Ico.mp h.2).2
    simpa [jumpIncrement] using (show (k : ℝ) < 2 * ((s ^ 2 : ℕ) : ℝ) by exact_mod_cast hk)
  | right k =>
    have hk := (Finset.mem_Ico.mp h.2).2
    simpa [jumpIncrement] using (show (k : ℝ) < 2 * ((s ^ 2 : ℕ) : ℝ) by exact_mod_cast hk)

/-- Reinserting the marked jump gives a bound of three squared scales on every
prefix of the ordinary phase-two perimeter displacement. -/
theorem markedControlled_prefix {s : ℕ} {right : List OrientedJump → Bool}
    {past trace : List OrientedJump} {x d : ℝ}
    (h : MarkedControlled s right past x trace)
    (hd : d ∈ prefixDisplacements (fun e => (jumpIncrement e : ℝ)) trace) :
    |x + d| < 3 * ((s ^ 2 : ℕ) : ℝ) := by
  let m := ((s ^ 2 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  induction trace generalizing past x d with
  | nil => exact False.elim h
  | cons e t ih =>
    rcases List.mem_cons.mp hd with hd0 | hd'
    · simp only [hd0, add_zero]
      exact h.1.trans_le (by change m ≤ 3 * m; linarith)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd'
      have ht := h.2
      by_cases he : e.loss < s ^ 2
      · rw [ite_eq_left he] at ht
        simpa only [add_assoc] using ih ht hy
      · rw [ite_eq_right he] at ht
        have hpre := background_prefix ht.2 hy
        have hj := target_increment ht.1
        rw [show x + ((jumpIncrement e : ℝ) + y) = (x + y) + (jumpIncrement e : ℝ) by ring]
        exact (abs_add_le ..).trans_lt (by linarith)

/-- A trace sampled at horizon n has length n almost surely. -/
theorem idealTraceLaw_wrong_length (n : ℕ) :
    (idealTraceLaw n).toMeasure {trace | trace.length ≠ n} = 0 := by
  induction n with
  | zero =>
    rw [idealTraceLaw, PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
    simp
  | succ n ih =>
    rw [idealTraceLaw_succ]
    have he (e : OrientedJump) :
        List.cons e ⁻¹' {trace | trace.length ≠ n + 1} = {trace | trace.length ≠ n} := by
      ext t; simp
    simp [he, ih]

private theorem background_loss {X : OrientedJump → ℝ} {m : ℕ} {r x : ℝ}
    {trace : List OrientedJump}
    (h : BackgroundControlled X (fun e => m ≤ e.loss) r x trace)
    {e : OrientedJump} (he : e ∈ trace) : e.loss < m := by
  induction trace generalizing x with
  | nil => simp at he
  | cons a t ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.lt_of_not_ge h.2.1
    · exact ih h.2.2 he

/-- All jumps on a marked path have loss strictly below twice the squared scale. -/
theorem markedControlled_loss {s : ℕ} {right : List OrientedJump → Bool}
    {past trace : List OrientedJump} {x : ℝ} (h : MarkedControlled s right past x trace)
    {e : OrientedJump} (he : e ∈ trace) : e.loss < 2 * s ^ 2 := by
  induction trace generalizing past x with
  | nil => simp at he
  | cons a t ih =>
    have hh := h.2
    by_cases ha : a.loss < s ^ 2
    · rw [ite_eq_left ha] at hh
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact ih hh he
    · rw [ite_eq_right ha] at hh
      rcases List.mem_cons.mp he with rfl | he
      · cases e with
        | grow => exact False.elim hh.1
        | left k => exact (Finset.mem_Ico.mp hh.1.2).2
        | right k => exact (Finset.mem_Ico.mp hh.1.2).2
      · have hb := background_loss hh.2 he
        omega

/-- Integrating on a trace of length n+1 first samples the next oriented jump. -/
theorem idealTraceLaw_lintegral_succ (n : ℕ) (F : List OrientedJump → ℝ≥0∞) :
    ∫⁻ t, F t ∂(idealTraceLaw (n + 1)).toMeasure =
      ∑' e, idealJumpLaw e * ∫⁻ t, F (e :: t) ∂(idealTraceLaw n).toMeasure := by
  let m := (idealTraceLaw n).toMeasure
  have he : (idealTraceLaw (n + 1)).toMeasure =
      Measure.sum (fun e => idealJumpLaw e • m.map (List.cons e)) := by
    ext S hS
    rw [idealTraceLaw_succ, Measure.sum_apply _ hS]
    congr 1
    funext e
    rw [Measure.smul_apply, Measure.map_apply Measurable.of_discrete hS]
    rfl
  rw [he, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  rfl

end LemmaF
end PlanarMapsGrowthFragmentations
