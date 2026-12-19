/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.ProjectiveLaw

/-!
# Transport of discrete ball laws through a conditioning event
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.UIPT.Transfer

open MeasureTheory
universe u v

/-- Coordinatewise lower bounds give convergence when the lower bounds already sum to one. -/
theorem tendsto_of_normalized_liminf {A : Type*} [Countable A]
    (m : ℕ → A → ℝ≥0∞) (q : A → ℝ≥0∞)
    (hm : ∀ n, ∑' a, m n a ≤ 1) (hq : ∑' a, q a = 1)
    (h : ∀ a, q a ≤ liminf (fun n => m n a) atTop) (b : A) :
    Tendsto (fun n => m n b) atTop (𝓝 (q b)) := by
  classical
  let c (n : ℕ) := ∑' a : {a : A // a ≠ b}, m n a.val
  let d := ∑' a : {a : A // a ≠ b}, q a.val
  have split (w : A → ℝ≥0∞) :
      w b + (∑' a : {a : A // a ≠ b}, w a.val) = ∑' a, w a := by
    have he := tsum_subtype {a : A | a ≠ b} w
    change (∑' a : {a : A // a ≠ b}, w a.val) = _ at he
    rw [he]
    rw [ENNReal.tsum_eq_add_tsum_ite (f := w) b]
    congr 1
    apply tsum_congr
    intro a
    by_cases h : a = b <;> simp [Set.indicator, h]
  have hd : d ≤ liminf c atTop := by
    let J := {a : A // a ≠ b}
    let _ : MeasurableSpace J := ⊤
    let _ : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
    have hf := lintegral_liminf_le (μ := Measure.count (α := J))
      (f := fun n a => m n a.val) (u := atTop) (fun _ => measurable_of_countable _)
    simp only [lintegral_count] at hf
    exact (ENNReal.tsum_le_tsum (fun a : J => h a.val)).trans hf
  have hc (n : ℕ) : m n b + c n ≤ 1 := (split (m n)).trans_le (hm n)
  have he : q b + d = 1 := (split q).trans hq
  have hc' (n : ℕ) : m n b ≤ 1 - c n :=
    ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((self_le_add_left _ _).trans (hc n))) (hc n)
  apply tendsto_of_le_liminf_of_limsup_le (h b)
  calc
    limsup (fun n => m n b) atTop ≤ limsup (fun n => 1 - c n) atTop :=
      limsup_le_limsup (.of_forall hc')
    _ = 1 - liminf c atTop :=
      (antitone_const_tsub.map_liminf_of_continuousAt (F := atTop) c
        (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt).symm
    _ ≤ 1 - d := antitone_const_tsub hd
    _ = q b := (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top he).symm

/-- The uniform fibre masses sum to one whenever the finite census is nonempty. -/
theorem sum_uniform_fibers {A : Type u} {B : Type v} [Finite A] (f : A → B) :
    (∑' b, (Nat.card {a // f a = b} : ℝ≥0∞) / (Nat.card A : ℝ≥0∞)) =
      (Nat.card A : ℝ≥0∞)⁻¹ * (Nat.card A : ℝ≥0∞) := by
  have hc {X : Type u} [Finite X] :
      (∑' _ : X, (1 : ℝ≥0∞)) = (Nat.card X : ℝ≥0∞) := by
    rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, mul_one]
    rfl
  calc
    (∑' b, (Nat.card {a // f a = b} : ℝ≥0∞) / (Nat.card A : ℝ≥0∞)) =
        ∑' b, (Nat.card A : ℝ≥0∞)⁻¹ * (∑' _ : {a // f a = b}, (1 : ℝ≥0∞)) := by
      apply tsum_congr
      intro b
      rw [hc (X := {a : A // f a = b}), div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_sigma
        (β := fun b => {a : A // f a = b}) (fun _ _ => (1 : ℝ≥0∞))]
      congr 1
      exact ((Equiv.sigmaFiberEquiv f).tsum_eq (fun _ => (1 : ℝ≥0∞))).trans hc

/-- A partial observation pushes a convergent sequence of discrete laws forward after
conditioning on its being defined, provided the conditioning probability has a positive limit. -/
theorem conditional_limits {A : Type*} {B : Type*} [Countable A]
    (m : ℕ → A → ℝ≥0∞) (q : A → ℝ≥0∞) (f : A → Option B)
    (u : ℕ → B → ℝ≥0∞) (c : ℕ → ℝ≥0∞) (k : ℝ≥0∞)
    (hm : ∀ n, ∑' a, m n a ≤ 1) (hq : ∑' a, q a = 1)
    (hlim : ∀ a, Tendsto (fun n => m n a) atTop (𝓝 (q a)))
    (hc : Tendsto c atTop (𝓝 k)) (hk : k ≠ 0) (hk' : k ≠ ⊤)
    (hu : ∀ᶠ n in atTop, (∑' b, u n b) = 1 ∧
      ∀ b, (∑' a, {a | f a = some b}.indicator (m n) a) = c n * u n b) :
    ∃ v : B → ℝ≥0∞, (∑' b, v b) = 1 ∧
      ∀ b, Tendsto (fun n => u n b) atTop (𝓝 (v b)) := by
  classical
  let L (w : A → ℝ≥0∞) (b : B) :=
    ∑' a, {a | f a = some b}.indicator w a
  let D : Set A := {a | (f a).isSome}
  have mass (w : A → ℝ≥0∞) : (∑' b, L w b) = ∑' a, D.indicator w a := by
    dsimp only [L]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro a
    cases h : f a with
    | none => simp [D, h, Set.indicator]
    | some b =>
      rw [tsum_eq_single b]
      · simp [D, h]
      · intro b' hb'
        simp [h, Ne.symm hb']
  have hD := tendsto_tsum_indicator_of_tendsto m q hm hq hlim D
  have hc' : c =ᶠ[atTop] fun n => ∑' a, D.indicator (m n) a := by
    filter_upwards [hu] with n hn
    rw [← mass, show L (m n) = fun b => c n * u n b from funext hn.2,
      ENNReal.tsum_mul_left, hn.1, mul_one]
  have hmass : (∑' b, L q b) = k := by
    rw [mass]
    exact tendsto_nhds_unique hD (hc.congr' hc')
  refine ⟨fun b => (k⁻¹ * L q b), ?_, fun b => ?_⟩
  · rw [ENNReal.tsum_mul_left, hmass, ENNReal.inv_mul_cancel hk hk']
  · have hb := tendsto_tsum_indicator_of_tendsto m q hm hq hlim {a | f a = some b}
    have ht : Tendsto (fun n => (c n)⁻¹ * L (m n) b) atTop (𝓝 (k⁻¹ * L q b)) :=
      ENNReal.Tendsto.mul (tendsto_inv_iff.2 hc) (Or.inl (by simpa using hk'))
        hb (Or.inr (by simpa using hk))
    apply ht.congr'
    filter_upwards [hu, hc.eventually_ne hk, hc.eventually_ne hk'] with n hn h₀ h₁
    rw [show L (m n) b = c n * u n b from hn.2 b, ← mul_assoc,
      ENNReal.inv_mul_cancel h₀ h₁, one_mul]

end PlanarMapsGrowthFragmentations.UIPT.Transfer
