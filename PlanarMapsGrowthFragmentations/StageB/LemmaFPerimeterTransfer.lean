/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFComparison
public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrial
public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrialEvent

/-!
# Transfer of oriented perimeter weights to the finite continuing cycle
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open PeelingD2 Proposition3Finite

/-- The locally largest successor perimeter of a grow or an oriented split. -/
def nextCyclePerimeter (p : ℕ) : OrientedJump → ℕ
  | .grow => p + 1
  | .left k | .right k => p - k

/-- The real mass of a single jump with its orientation specified. -/
noncomputable def idealJumpWeight : OrientedJump → ℝ
  | .grow => 1 / Real.sqrt 3
  | .left k | .right k => orientedJumpWeight k

/-- Both split orientations are admissible and have the same continuing perimeter
when the larger child is strict. No active-arc condition enters this calculation. -/
theorem finiteCycle_event {p : ℕ} (hp : 0 < p) {e : OrientedJump}
    (h : e = .grow ∨ 2 * e.loss + 1 < p) :
    Admissible p (finiteIntervalEvent p e) ∧
      (replacementPerimeters p (finiteIntervalEvent p e)).foldr max 0 =
        nextCyclePerimeter p e ∧
      eventWeight p (finiteIntervalEvent p e) =
        idealJumpWeight e * (perimeterWeight (nextCyclePerimeter p e) / perimeterWeight p) := by
  cases e with
  | grow =>
    exact ⟨trivial, Nat.max_eq_left (Nat.zero_le _), grow_weight_ratio hp⟩
  | left k =>
    have hk : 2 * k + 1 < p := h.resolve_left (by simp)
    have hkp : k < p := by omega
    refine ⟨by change p - 1 - k < p; omega, ?_, ?_⟩
    · change max (p - 1 - k + 1) (max (p - (p - 1 - k)) 0) = p - k
      rw [Nat.max_eq_left (Nat.zero_le _), Nat.max_eq_left (by omega)]
      omega
    · change bSplit p (p - 1 - k) =
        orientedJumpWeight k * (perimeterWeight (p - k) / perimeterWeight p)
      rw [split_opposite_weight hkp]
      exact split_weight_ratio hkp
  | right k =>
    have hk : 2 * k + 1 < p := h.resolve_left (by simp)
    have hkp : k < p := by omega
    exact ⟨hkp, by
      change max (k + 1) (max (p - k) 0) = p - k
      rw [Nat.max_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega)], split_weight_ratio hkp⟩

/-- Distinct allowed ideal jumps stay distinct in the ordered finite peeling events. -/
theorem finiteCycle_event_inj {p : ℕ} {a b : OrientedJump}
    (ha : a = .grow ∨ 2 * a.loss + 1 < p) (hb : b = .grow ∨ 2 * b.loss + 1 < p)
    (h : finiteIntervalEvent p a = finiteIntervalEvent p b) : a = b := by
  cases a <;> cases b <;> simp [finiteIntervalEvent, OrientedJump.loss] at ha hb h ⊢ <;> omega

/-- For paths on the finite continuing cycle, the product of ordered peeling weights
is the ideal path weight times the normalized partition-function endpoint ratio. -/
theorem finiteCycle_path_weight {n : ℕ} (p : ℕ → ℕ) (e : ℕ → OrientedJump)
    (hp : ∀ j ≤ n, 0 < p j) (hsize : ∀ j < n, e j = .grow ∨ 2 * (e j).loss + 1 < p j)
    (hper : ∀ j < n, p (j + 1) = nextCyclePerimeter (p j) (e j)) :
    (∏ j ∈ Finset.range n, eventWeight (p j) (finiteIntervalEvent (p j) (e j))) =
      (∏ j ∈ Finset.range n, idealJumpWeight (e j)) *
        (perimeterWeight (p n) / perimeterWeight (p 0)) := by
  apply path_weight_ratio p _ _ hp
  intro j hj
  rw [hper j hj]
  exact (finiteCycle_event (hp j hj.le) (hsize j hj)).2.2

/-- A compact relative range of endpoint perimeters costs a uniform factor in
the transfer from the ideal weights to the finite-cycle weights. -/
theorem perimeterWeight_ratio_lower {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q → (q : ℝ) ≤ A * p →
      c ≤ perimeterWeight q / perimeterWeight p := by
  obtain ⟨B, hB, D, hD, hZ⟩ := K1Weights.Z_bounds partitionFunction
  have hw (p : ℕ) (hp : 1 ≤ p) :
      B * (p : ℝ) ^ (-(5 / 2) : ℝ) ≤ perimeterWeight p ∧
      perimeterWeight p ≤ D * (p : ℝ) ^ (-(5 / 2) : ℝ) := by
    have hh := hZ p hp
    have hpos : (0 : ℝ) < 12 ^ p := by positivity
    unfold perimeterWeight
    constructor
    · apply (le_div_iff₀ hpos).mpr
      simpa only [mul_right_comm] using hh.1
    · apply (div_le_iff₀ hpos).mpr
      simpa only [mul_right_comm] using hh.2
  refine ⟨B * A ^ (-(5 / 2) : ℝ) / D, by positivity, fun {p q} hp hq h => ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ (perimeterWeight_pos hp)).mpr
  calc
    _ ≤ B * A ^ (-(5 / 2) : ℝ) / D * (D * (p : ℝ) ^ (-(5 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hw p hp).2 (by positivity)
    _ = B * (A * p) ^ (-(5 / 2) : ℝ) := by
      rw [Real.mul_rpow hA.le hp'.le]
      field_simp
    _ ≤ B * (q : ℝ) ^ (-(5 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq' h (by norm_num)) hB.le
    _ ≤ _ := (hw q hq).1

/-- Every split in this trace keeps a strictly larger child. -/
def FiniteCycleTrace : ℕ → List OrientedJump → Prop
  | p, [] => 0 < p
  | p, e :: t => 0 < p ∧ (e = .grow ∨ 2 * e.loss + 1 < p) ∧
      FiniteCycleTrace (nextCyclePerimeter p e) t

/-- The perimeter after applying the successive oriented jumps. -/
def endCyclePerimeter (p : ℕ) (trace : List OrientedJump) : ℕ :=
  trace.foldl nextCyclePerimeter p

/-- The product of finite ordered event weights along a specified trace. -/
noncomputable def finiteCycleTraceWeight : ℕ → List OrientedJump → ℝ≥0∞
  | _, [] => 1
  | p, e :: t => ENNReal.ofReal (eventWeight p (finiteIntervalEvent p e)) *
      finiteCycleTraceWeight (nextCyclePerimeter p e) t

/-- The mass of a trace factors into its first draw and the remaining draws. -/
theorem idealTraceLaw_cons_apply (e : OrientedJump) (t : List OrientedJump) :
    idealTraceLaw (t.length + 1) (e :: t) = idealJumpLaw e * idealTraceLaw t.length t := by
  rw [← PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, idealTraceLaw_succ]
  rw [tsum_eq_single e]
  · have he : List.cons e ⁻¹' ({e :: t} : Set (List OrientedJump)) = {t} := by
      ext t'; simp
    rw [he, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  · intro j hj
    have he : List.cons j ⁻¹' ({e :: t} : Set (List OrientedJump)) = ∅ := by
      ext t'; simp [hj]
    simp [he]

private theorem idealJumpLaw_apply (e : OrientedJump) :
    idealJumpLaw e = ENNReal.ofReal (idealJumpWeight e) := by
  cases e <;> rfl

/-- The exact endpoint likelihood ratio for the weight of an admissible trace. -/
theorem finiteCycleTraceWeight_eq {p : ℕ} {trace : List OrientedJump}
    (h : FiniteCycleTrace p trace) :
    finiteCycleTraceWeight p trace =
      idealTraceLaw trace.length trace *
        ENNReal.ofReal (perimeterWeight (endCyclePerimeter p trace) / perimeterWeight p) := by
  induction trace generalizing p with
  | nil =>
    have hp : 0 < p := h
    simp [finiteCycleTraceWeight, idealTraceLaw, endCyclePerimeter,
      (perimeterWeight_pos hp).ne']
  | cons e t ih =>
    obtain ⟨hp, hsize, htail⟩ := h
    let q := nextCyclePerimeter p e
    have hq : 0 < q := by
      change FiniteCycleTrace q t at htail
      cases t with
      | nil => exact htail
      | cons e t => exact htail.1
    have hratio : 0 ≤ perimeterWeight q / perimeterWeight p :=
      div_nonneg (perimeterWeight_pos hq).le (perimeterWeight_pos hp).le
    have hweight : 0 ≤ idealJumpWeight e := by
      cases e <;> first | exact (orientedJumpWeight_pos _).le | unfold idealJumpWeight; positivity
    rw [finiteCycleTraceWeight, (finiteCycle_event hp hsize).2.2, ih htail,
      ENNReal.ofReal_mul hweight, List.length_cons, idealTraceLaw_cons_apply, idealJumpLaw_apply]
    have he : endCyclePerimeter p (e :: t) = endCyclePerimeter q t := rfl
    rw [he]
    calc
      _ = (ENNReal.ofReal (idealJumpWeight e) * idealTraceLaw t.length t) *
          (ENNReal.ofReal (perimeterWeight q / perimeterWeight p) *
            ENNReal.ofReal (perimeterWeight (endCyclePerimeter q t) / perimeterWeight q)) := by
        dsimp only [q]
        ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul hratio]
        congr 2
        field_simp [(perimeterWeight_pos hq).ne', (perimeterWeight_pos hp).ne']

/-- Summing the endpoint change of weights gives a uniform lower bound for
admissible events whose final perimeters remain in a compact relative range. -/
theorem finiteCycleTrace_event_lower {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p n : ℕ} (S : Set (List OrientedJump)),
      1 ≤ p →
      (∀ trace ∈ S, trace.length = n ∧ FiniteCycleTrace p trace ∧
        1 ≤ endCyclePerimeter p trace ∧ (endCyclePerimeter p trace : ℝ) ≤ A * p) →
      ENNReal.ofReal c * (idealTraceLaw n).toMeasure S ≤
        ∑' trace, S.indicator (finiteCycleTraceWeight p) trace := by
  obtain ⟨c, hc, h⟩ := perimeterWeight_ratio_lower hA
  refine ⟨c, hc, fun {p n} S hp hs => ?_⟩
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t ∈ S
  · obtain ⟨hlen, hv, hq, hr⟩ := hs t ht
    rw [indicator_of_mem ht, indicator_of_mem ht, finiteCycleTraceWeight_eq hv, hlen, mul_comm]
    gcongr
    exact h hp hq hr
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

private theorem finiteCycleTrace_of_prefix {m p : ℕ} {base x : ℝ} {trace : List OrientedJump}
    (hm : 1 ≤ m) (hbase : 8 * (m : ℝ) ≤ base) (hp : (p : ℝ) = base + x)
    (hloss : ∀ e ∈ trace, e.loss < 2 * m)
    (hdisp : ∀ d ∈ prefixDisplacements (fun e => (jumpIncrement e : ℝ)) trace,
      |x + d| < 3 * (m : ℝ)) :
    FiniteCycleTrace p trace ∧
      base - 3 * (m : ℝ) < endCyclePerimeter p trace ∧
      (endCyclePerimeter p trace : ℝ) < base + 3 * (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx_of_disp (trace : List OrientedJump) (x : ℝ)
      (hd : ∀ d ∈ prefixDisplacements (fun e => (jumpIncrement e : ℝ)) trace,
        |x + d| < 3 * (m : ℝ)) : -(3 * (m : ℝ)) < x ∧ x < 3 * (m : ℝ) := by
    have hz : (0 : ℝ) ∈ prefixDisplacements (fun e => (jumpIncrement e : ℝ)) trace := by
      cases trace <;> simp [prefixDisplacements]
    exact abs_lt.mp (by simpa only [add_zero] using hd 0 hz)
  induction trace generalizing p x with
  | nil =>
    have hx := hx_of_disp [] x hdisp
    have hpn : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith [hx.1])
    exact ⟨hpn, by simpa [endCyclePerimeter] using (show base - 3 * (m : ℝ) < p by
      linarith [hx.1]), by simpa [endCyclePerimeter] using
      (show (p : ℝ) < base + 3 * (m : ℝ) by linarith [hx.2])⟩
  | cons e t ih =>
    have hx := hx_of_disp (e :: t) x hdisp
    have hpl : 5 * (m : ℝ) < p := by linarith [hx.1]
    have hpn : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
    have hlt : e.loss < 2 * m := hloss e List.mem_cons_self
    have hlt' : (e.loss : ℝ) < 2 * m := by exact_mod_cast hlt
    have hsize : 2 * e.loss + 1 < p := by
      exact_mod_cast (show 2 * (e.loss : ℝ) + 1 < p by linarith)
    have hq : (nextCyclePerimeter p e : ℝ) = base + (x + (jumpIncrement e : ℝ)) := by
      cases e with
      | grow => simp [nextCyclePerimeter, jumpIncrement, hp, add_assoc]
      | left k =>
        have hk : k ≤ p := by simp only [OrientedJump.loss] at hsize; omega
        simp [nextCyclePerimeter, jumpIncrement, Nat.cast_sub hk, hp, sub_eq_add_neg, add_assoc]
      | right k =>
        have hk : k ≤ p := by simp only [OrientedJump.loss] at hsize; omega
        simp [nextCyclePerimeter, jumpIncrement, Nat.cast_sub hk, hp, sub_eq_add_neg, add_assoc]
    have ht := ih hq (fun a ha => hloss a (List.mem_cons_of_mem _ ha)) (fun d hd => by
      rw [add_assoc]
      exact hdisp _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)))
    exact ⟨⟨hpn, Or.inr hsize, ht.1⟩, ht.2⟩

/-- At a starting perimeter at least eight squared scales, all marked paths are
valid for the finite continuing cycle and carry uniformly positive total finite
event weight. The orientation may be chosen from the finite contour history. -/
theorem finiteCycle_phaseTwo_mass :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ {s p : ℕ}, 1 ≤ s → 8 * s ^ 2 ≤ p →
      ∀ right : List OrientedJump → Bool,
        let n := ⌈a * (s : ℝ) ^ 3⌉₊
        let hit := {trace | trace.length = n ∧ MarkedControlled s right [] 0 trace}
        ENNReal.ofReal ε ≤ ∑' trace, hit.indicator (finiteCycleTraceWeight p) trace := by
  obtain ⟨a, δ, ha, hδ, hsuccess⟩ := idealTraceLaw_phaseTwo_success
  obtain ⟨c, hc, htransfer⟩ := finiteCycleTrace_event_lower (A := 2) (by norm_num)
  refine ⟨a, c * δ, ha, mul_pos hc hδ, fun {s p} hs hp right => ?_⟩
  let n := ⌈a * (s : ℝ) ^ 3⌉₊
  let hit := {trace | trace.length = n ∧ MarkedControlled s right [] 0 trace}
  let hit' := {trace | MarkedControlled s right [] 0 trace}
  have hm : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  have hpr : 8 * ((s ^ 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 ≤ p := by omega
  have hcont : ∀ trace ∈ hit, trace.length = n ∧ FiniteCycleTrace p trace ∧
      1 ≤ endCyclePerimeter p trace ∧ (endCyclePerimeter p trace : ℝ) ≤ 2 * p := by
    rintro trace ⟨hlen, hh⟩
    have hpath := finiteCycleTrace_of_prefix hm hpr (show (p : ℝ) = p + 0 by simp)
      (fun e he => markedControlled_loss hh he) (fun d hd => markedControlled_prefix hh hd)
    have hpos : (0 : ℝ) < endCyclePerimeter p trace := by
      have hm' : (1 : ℝ) ≤ (s ^ 2 : ℕ) := by exact_mod_cast hm
      linarith [hpath.2.1]
    have hnpos : 0 < endCyclePerimeter p trace := by exact_mod_cast hpos
    exact ⟨hlen, hpath.1, hnpos, by linarith [hpath.2.2]⟩
  have hdiff : hit' \ hit ⊆ {trace | trace.length ≠ n} := by
    rintro trace ⟨ht, ht'⟩ hh
    exact ht' ⟨hh, ht⟩
  have heq : (idealTraceLaw n).toMeasure hit' ≤ (idealTraceLaw n).toMeasure hit := by
    have hh := measure_le_inter_add_sdiff (idealTraceLaw n).toMeasure hit' hit
    have hz := (measure_mono hdiff).trans_eq (idealTraceLaw_wrong_length n)
    exact hh.trans (by
      simpa only [add_zero] using add_le_add (measure_mono Set.inter_subset_right) hz)
  rw [ENNReal.ofReal_mul hc.le]
  calc
    _ ≤ ENNReal.ofReal c * (idealTraceLaw n).toMeasure hit' := by
      gcongr
      exact (hsuccess s hs right).2
    _ ≤ ENNReal.ofReal c * (idealTraceLaw n).toMeasure hit := by gcongr
    _ ≤ _ := htransfer hit h₁ hcont

/-- Re-express the finite-path success lower bound under the ideal law. On the
controlled event the endpoint is at least half the initial perimeter, so the
finite weight is bounded above by a fixed multiple of the ideal weight. -/
theorem idealTraceLaw_phaseTwo_from_finite :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ {s p : ℕ}, 1 ≤ s → 8 * s ^ 2 ≤ p →
      ∀ right : List OrientedJump → Bool,
        let n := ⌈a * (s : ℝ) ^ 3⌉₊
        ENNReal.ofReal ε ≤ (idealTraceLaw n).toMeasure
          {trace | MarkedControlled s right [] 0 trace} := by
  obtain ⟨a, δ, ha, hδ, hfinite⟩ := finiteCycle_phaseTwo_mass
  obtain ⟨d, hd, hratio⟩ := perimeterWeight_ratio_lower (A := 2) (by norm_num)
  refine ⟨a, d * δ, ha, mul_pos hd hδ, fun {s p} hs hp right => ?_⟩
  let n := ⌈a * (s : ℝ) ^ 3⌉₊
  let S := {t | t.length = n ∧ MarkedControlled s right [] 0 t}
  let G := {t | MarkedControlled s right [] 0 t}
  have hm : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  have hp₁ : 1 ≤ p := by omega
  have hpr : 8 * ((s ^ 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
  have hw (t : List OrientedJump) (ht : t ∈ S) :
      ENNReal.ofReal d * finiteCycleTraceWeight p t ≤ idealTraceLaw n t := by
    obtain ⟨hlen, hh⟩ := ht
    have hpath := finiteCycleTrace_of_prefix hm hpr (show (p : ℝ) = p + 0 by simp)
      (fun e he => markedControlled_loss hh he) (fun u hu => markedControlled_prefix hh hu)
    let q := endCyclePerimeter p t
    have hq : 1 ≤ q := by
      have hm' : (1 : ℝ) ≤ (s ^ 2 : ℕ) := by exact_mod_cast hm
      exact_mod_cast (show (1 : ℝ) ≤ q by dsimp [q]; linarith [hpath.2.1])
    have hqp : (p : ℝ) ≤ 2 * q := by dsimp [q]; linarith [hpath.2.1]
    have hrat := hratio hq hp₁ hqp
    have hprod : d * (perimeterWeight q / perimeterWeight p) ≤ 1 := by
      calc
        _ ≤ (perimeterWeight p / perimeterWeight q) *
            (perimeterWeight q / perimeterWeight p) :=
          mul_le_mul_of_nonneg_right hrat
            (div_nonneg (perimeterWeight_pos hq).le (perimeterWeight_pos hp₁).le)
        _ = 1 := by
          field_simp [(perimeterWeight_pos hp₁).ne', (perimeterWeight_pos hq).ne']
    rw [finiteCycleTraceWeight_eq hpath.1, hlen, ← mul_left_comm, ← ENNReal.ofReal_mul hd.le]
    have hprod' : ENNReal.ofReal (d * (perimeterWeight q / perimeterWeight p)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hprod
    exact (by gcongr : idealTraceLaw n t * _ ≤ idealTraceLaw n t * 1).trans_eq (mul_one _)
  have hμ : ENNReal.ofReal d * (∑' t, S.indicator (finiteCycleTraceWeight p) t) ≤
      (idealTraceLaw n).toMeasure S := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      exact hw t ht
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  have hfinite' := hfinite hs hp right
  rw [ENNReal.ofReal_mul hd.le]
  refine (show _ ≤ ENNReal.ofReal d * (∑' t, S.indicator (finiteCycleTraceWeight p) t)
    by gcongr).trans (hμ.trans (measure_mono (show S ⊆ G from fun _ ht => ht.2)))

end LemmaF
end PlanarMapsGrowthFragmentations
