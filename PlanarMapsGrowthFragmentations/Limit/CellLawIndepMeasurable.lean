/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawIndepCore
public import PlanarMapsGrowthFragmentations.Limit.GenerationsInputs

/-!
# Cell functionals on generation-tuple ranges

Joint measurability, regularity, ancestor restrictions and product-law formulas for the raw split
cell systems used in the independence recursions.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Independence

open CellLaw.Dependence CellLaw.Driving CellLaw.Generations CellLaw.Measurable LampertiPath

private theorem regular_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (ω₀ : Ω) :
    ∀ X : PastRange n ξ × GenerationRange n ξ,
      RegularCellDrivers γ (splitSystem ξ ω₀ X) := by
  rintro ⟨P, G⟩
  exact regularCellDrivers_splitSystem hreg ω₀ P G

theorem cellRegularity_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (X : PastRange n ξ × GenerationRange n ξ) :
    CellPathRegularity (cell γ c (splitSystem ξ ω₀ X) u) := by
  let hy := regularCellDrivers_splitSystem hreg ω₀ X.1 X.2
  exact cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime
    hy.nonneg hy.infinite hy.ties u

private theorem cell_cadlag_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (X : PastRange n ξ × GenerationRange n ξ) :
    IsCadlag (cell γ c (splitSystem ξ ω₀ X) u) := (cellRegularity_split hreg hc ω₀ u X).2.1

private theorem cell_absorbed_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (X : PastRange n ξ × GenerationRange n ξ) :
    ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c (splitSystem ξ ω₀ X) u t = 0 := by
  obtain ⟨T, -, -, habs, -⟩ := (cellRegularity_split hreg hc ω₀ u X).2.2.2.1
  exact ⟨T, habs⟩

private theorem cell_jumpSize_pos_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (j : ℕ) (X : PastRange n ξ × GenerationRange n ξ) :
    0 < jumpSize (cell γ c (splitSystem ξ ω₀ X) u) j := by
  obtain ⟨T, habs⟩ := cell_absorbed_split hreg hc ω₀ u X
  obtain ⟨t, ht⟩ := exists_isRankedJump (cell_cadlag_split hreg hc ω₀ u X) habs
    (cellRegularity_split hreg hc ω₀ u X).2.2.2.2.2 j
  rw [jumpSize_of_isRankedJump (cell_cadlag_split hreg hc ω₀ u X) habs ht]
  exact ht.1

/-- Cell paths on range tuples are jointly measurable in sample and age. -/
theorem measurable_cell_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (_hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {c : ℝ≥0} (hc : 0 < c)
    (ω₀ : Ω) (u : Ulam) : Measurable fun p : (PastRange n ξ × GenerationRange n ξ) × ℝ≥0 =>
      cell γ c (splitSystem ξ ω₀ p.1) u p.2 := by
  exact measurable_cell (fun X => (regular_split hreg ω₀ X).cadlag)
    (measurable_splitSystem ξ ω₀) hc (regular_split hreg ω₀) u

/-- Every fixed-time cell coordinate on range tuples is measurable. -/
theorem measurable_cell_apply_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {c : ℝ≥0} (hc : 0 < c)
    (ω₀ : Ω) (u : Ulam) (t : ℝ≥0) :
    Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      cell γ c (splitSystem ξ ω₀ X) u t :=
  (measurable_cell_split hreg hmeas hc ω₀ u).comp (measurable_id.prodMk measurable_const)

/-- Ranked cell jump sizes on range tuples are measurable. -/
theorem measurable_jumpSize_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {c : ℝ≥0} (hc : 0 < c)
    (ω₀ : Ω) (u : Ulam) (j : ℕ) :
    Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      jumpSize (cell γ c (splitSystem ξ ω₀ X) u) j := by
  exact CellLaw.Ranked.measurable_jumpSize (cell_cadlag_split hreg hc ω₀ u)
    (measurable_cell_apply_split hreg hmeas hc ω₀ u)
    (cell_absorbed_split hreg hc ω₀ u) j

/-- A cell of generation at most `n` depends only on the past coordinate. -/
theorem cell_split_eq_past {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (ω₀ : Ω) {u : Ulam} (hu : u.length ≤ n)
    (P : PastRange n ξ) (G G' : GenerationRange n ξ) :
    cell γ c (splitSystem ξ ω₀ (P, G)) u = cell γ c (splitSystem ξ ω₀ (P, G')) u := by
  apply cell_eq_of_suffix u
  intro v hv
  exact (splitSystem_apply_of_le (hv.length_le.trans hu)).trans
    (splitSystem_apply_of_le (hv.length_le.trans hu)).symm

/-- An initial cell of generation at most `n + 1` depends only on past-generation drivers. -/
theorem cell_zero_split_eq_past {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (_hc : 0 < c) (ω₀ : Ω) {u : Ulam} (hu : u.length ≤ n + 1)
    (P : PastRange n ξ) (G G' : GenerationRange n ξ) :
    cell γ c (splitSystem ξ ω₀ (P, G)) u 0 =
      cell γ c (splitSystem ξ ω₀ (P, G')) u 0 := by
  apply cell_zero_eq_of_strict_suffix
    (y := splitSystem ξ ω₀ (P, G)) (z := splitSystem ξ ω₀ (P, G'))
    (regular_split hreg ω₀ (P, G)).cadlag (regular_split hreg ω₀ (P, G)).zero
    (regular_split hreg ω₀ (P, G')).cadlag (regular_split hreg ω₀ (P, G')).zero
  intro v hv hvu
  have hvl := hv.length_le
  have hlt : v.length < u.length := lt_of_le_of_ne hvl (by
    intro hlen
    exact hvu (hv.eq_of_length hlen))
  have heq := splitSystem_apply_of_le (ω₀ := ω₀) (P := P) (G := G) (u := v) (by omega)
  have heq' := splitSystem_apply_of_le (ω₀ := ω₀) (P := P) (G := G') (u := v) (by omega)
  exact heq.trans heq'.symm

/-- Every regular cell is its driver scaled by its own positive initial size. -/
theorem cell_split_eq_scaled_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (X : PastRange n ξ × GenerationRange n ξ) :
    cell γ c (splitSystem ξ ω₀ X) u =
      LampertiPath.scaled γ (splitSystem ξ ω₀ X u)
        (cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal c := by
  cases u with
  | nil =>
      have hzero : cell γ c (splitSystem ξ ω₀ X) [] 0 = 1 := by
        simp [cell, lamperti_zero ((regular_split hreg ω₀ X).cadlag [])
          ((regular_split hreg ω₀ X).zero [])]
      rw [hzero]
      simpa only [Real.toNNReal_one] using
        (funext (CellScale.cell_nil_eq_scaled (y := splitSystem ξ ω₀ X)))
  | cons j v =>
      exact CellScale.cell_cons_eq_scaled_at_zero
        ((regular_split hreg ω₀ X).cadlag (j :: v))
        ((regular_split hreg ω₀ X).zero (j :: v))
        (cell_jumpSize_pos_split hreg hc ω₀ v j X)

/-- Absorption time of a regular cell in terms of its initial size and driver lifetime. -/
theorem absorptionTime_cell_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    {c : ℝ≥0} (hc : 0 < c) (ω₀ : Ω) (u : Ulam) (X : PastRange n ξ × GenerationRange n ξ) :
    CellScale.absorptionTime (cell γ c (splitSystem ξ ω₀ X) u) =
      ((cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal ^ γ / c) *
        (lifetime γ (splitSystem ξ ω₀ X u)).toNNReal := by
  calc
    _ = CellScale.absorptionTime (LampertiPath.scaled γ (splitSystem ξ ω₀ X u)
        (cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal c) :=
      congrArg CellScale.absorptionTime (cell_split_eq_scaled_zero hreg hc ω₀ u X)
    _ = _ := by
      have hy : IsCadlag (splitSystem ξ ω₀ X u) := (regular_split hreg ω₀ X).cadlag u
      have hl : lifetime γ (splitSystem ξ ω₀ X u) ≠ ⊤ := (regular_split hreg ω₀ X).lifetime u
      exact CellScale.absorptionTime_scaled' hy hl
        (Real.toNNReal_pos.mpr (cellRegularity_split hreg hc ω₀ u X).1) hc

private theorem measurable_rpow_pos {A : Type*} [MeasurableSpace A]
    {x : A → ℝ≥0} (hx : Measurable x) (hxpos : ∀ a, 0 < x a) (q : ℝ) :
    Measurable fun a => x a ^ q := by
  let X : A → {r : ℝ≥0 // r ≠ 0} := fun a => ⟨x a, (hxpos a).ne'⟩
  have hX : Measurable X := hx.subtype_mk
  have hcont : Continuous fun r : {r : ℝ≥0 // r ≠ 0} => (r.1 : ℝ≥0) ^ q :=
    continuous_iff_continuousAt.2 fun r => by
      simpa only [Function.comp_def] using
        (NNReal.continuousAt_rpow_const (Or.inl r.2)).comp continuousAt_subtype_val
  exact hcont.measurable.comp hX

private theorem measurable_iSup_rightContinuous {A : Type*} [MeasurableSpace A]
    {f : A → ℝ≥0 → ℝ} (hmeas : ∀ q : ℚ≥0, Measurable fun a => f a (q : ℝ≥0))
    (hright : ∀ a, IsRightContinuous (f a)) : Measurable fun a => ⨆ t, f a t := by
  let _ : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hrat : Measurable fun a => ⨆ q : ℚ≥0, f a (q : ℝ≥0) := Measurable.iSup hmeas
  convert hrat using 1
  funext a
  exact CellSup.iSup_eq_iSup_nnrat_of_rightContinuous (hright a)

private theorem bddAbove_rpow_split {f : ℝ≥0 → ℝ} {q : ℝ}
    (hf : CellPathRegularity f) (hq : 0 ≤ q) : BddAbove (range fun t => f t ^ q) := by
  obtain ⟨T, _, hpos, hzero, _⟩ := hf.2.2.2.1
  obtain ⟨B, hB⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hf.2.1 isCompact_Icc)).2
  refine ⟨max (B ^ q) 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : (t : ℝ) < T
  · apply le_max_of_le_left
    apply Real.rpow_le_rpow (hpos t ht).le _ hq
    exact hB ⟨t, ⟨bot_le, ht.le⟩, rfl⟩
  · apply le_max_of_le_right
    change f t ^ q ≤ 1
    rw [hzero t (le_of_not_gt ht)]
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Real.zero_rpow hq0]
      exact zero_le_one

theorem ofReal_iSup_rpow_split {f : ℝ≥0 → ℝ} {q : ℝ}
    (hf : CellPathRegularity f) (hq : 0 ≤ q) :
    ENNReal.ofReal (⨆ t, f t ^ q) = ⨆ t, ENNReal.ofReal (f t ^ q) :=
  Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    ENNReal.ofReal_mono (bddAbove_rpow_split hf hq)

/-- On the actual range pair, every prefix driver agrees with the original regular system. -/
theorem splitSystem_rangePair_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (ω₀ ω : Ω) {u : Ulam} (hu : u.length ≤ n + 1) :
    splitSystem ξ ω₀ (rangePair n ξ ω) u = ξ ω u := by
  by_cases hp : u.length ≤ n
  · exact splitSystem_apply_of_le hp
  · exact splitSystem_apply_of_eq (by omega)

/-- On the actual range pair, a prefix cell agrees with the original regular cell. -/
theorem cell_split_rangePair {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (ω₀ ω : Ω) {u : Ulam}
    (hu : u.length ≤ n + 1) :
    cell γ c (splitSystem ξ ω₀ (rangePair n ξ ω)) u = cell γ c (ξ ω) u := by
  apply cell_eq_of_suffix u
  intro v hv
  exact splitSystem_rangePair_apply ω₀ ω (hv.length_le.trans hu)

/-- Ranked root-jump power sums are measurable for any regular driving system. -/
theorem measurable_rootJumpSum {A : Type*} [MeasurableSpace A] {γ : ℝ}
    {Z : A → Ulam → ℝ≥0 → ℝ} (hZ : ∀ a, RegularCellDrivers γ (Z a))
    (hmeas : ∀ u t, Measurable fun a => Z a u t) {c : ℝ≥0} (hc : 0 < c)
    {q : ℝ} (hq : 0 < q) : Measurable fun a =>
      ∑' j, ENNReal.ofReal (jumpSize (cell γ c (Z a) []) j ^ q) := by
  have hreg (a : A) := cell_regularity_of_regular_drivers hc (hZ a).cadlag (hZ a).zero
    (hZ a).decay (hZ a).lifetime (hZ a).nonneg (hZ a).infinite (hZ a).ties []
  have hcell : Measurable fun p : A × ℝ≥0 => cell γ c (Z p.1) [] p.2 :=
    measurable_cell (fun a => (hZ a).cadlag) hmeas hc hZ []
  have heval : ∀ t, Measurable fun a => cell γ c (Z a) [] t :=
    fun t => hcell.comp (measurable_id.prodMk measurable_const)
  have habs (a : A) : ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c (Z a) [] t = 0 := by
    obtain ⟨T, -, -, habs, -⟩ := (hreg a).2.2.2.1
    exact ⟨T, habs⟩
  have hcont : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow continuous_const fun _ => Or.inr hq
  apply Measurable.tsum
  intro j
  exact Measurable.ennreal_ofReal (hcont.measurable.comp
    (CellLaw.Ranked.measurable_jumpSize (fun a => (hreg a).2.1) heval habs j))

/-- Root ranked-jump powers agree with the Lamperti drop-power sum. -/
theorem rootJumpSum_eq_drop_lamperti {A : Type*} {γ : ℝ} {Z : A → Ulam → ℝ≥0 → ℝ}
    (a : A) (hZ : RegularCellDrivers γ (Z a)) {c : ℝ≥0} (hc : 0 < c)
    {q : ℝ} (hq : 0 < q) :
    (∑' j, ENNReal.ofReal (jumpSize (cell γ c (Z a) []) j ^ q)) =
      ∑' t, ENNReal.ofReal (drop (lamperti γ (Z a [])) t ^ q) := by
  have hcell := cell_regularity_of_regular_drivers hc hZ.cadlag hZ.zero hZ.decay
    hZ.lifetime hZ.nonneg hZ.infinite hZ.ties []
  obtain ⟨T, -, -, habs, -⟩ := hcell.2.2.2.1
  calc
    _ = ∑' t, ENNReal.ofReal (drop (cell γ c (Z a) []) t ^ q) :=
      LampertiPath.tsum_jumpSize hcell.2.1 habs hcell.2.2.2.2.2 hcell.2.2.1
        (fun x => ENNReal.ofReal (x ^ q)) (by simp [Real.zero_rpow hq.ne'])
    _ = ∑' t, ENNReal.ofReal
        (drop (LampertiPath.scaled γ (Z a []) 1 c) t ^ q) := by
      rw [show cell γ c (Z a) [] = LampertiPath.scaled γ (Z a []) 1 c from
        funext (CellScale.cell_nil_eq_scaled (y := Z a))]
    _ = ∑' t, ENNReal.ofReal (drop (lamperti γ (Z a [])) t ^ q) :=
      CellMoments.tsum_drop_scaled_one (hZ.cadlag []) (hZ.decay [])
        (lt_top_iff_ne_top.mpr (hZ.lifetime [])) hc
        (fun t => (hZ.nonneg [] t)) hq
    _ = _ := rfl

/-- Initial-size and running-supremum powers on range tuples are measurable. -/
theorem measurable_iSup_cell_rpow_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {c : ℝ≥0} (hc : 0 < c)
    (ω₀ : Ω) (u : Ulam) {q : ℝ} (hq : 0 < q) :
    Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      ⨆ t, ENNReal.ofReal (cell γ c (splitSystem ξ ω₀ X) u t ^ q) := by
  have hcont : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow continuous_const fun _ => Or.inr hq
  have hreal : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      ⨆ t, cell γ c (splitSystem ξ ω₀ X) u t ^ q := by
    apply measurable_iSup_rightContinuous
    · intro r
      exact hcont.measurable.comp (measurable_cell_apply_split hreg hmeas hc ω₀ u r)
    · intro X
      exact (cell_cadlag_split hreg hc ω₀ u X).1.continuous_comp hcont
  have hofReal := ENNReal.continuous_ofReal.measurable.comp hreal
  convert hofReal using 1
  funext X
  exact (ofReal_iSup_rpow_split (cellRegularity_split hreg hc ω₀ u X) hq.le).symm

/-- Fifth powers of cell absorption times on range tuples are measurable. -/
theorem measurable_absorptionTime_five_split {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {c : ℝ≥0} (hc : 0 < c)
    (ω₀ : Ω) (u : Ulam) : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      ENNReal.ofReal ((CellScale.absorptionTime (cell γ c (splitSystem ξ ω₀ X) u) : ℝ) ^ 5) := by
  have hcell0 := measurable_cell_apply_split (n := n) hreg hmeas hc ω₀ u 0
  have hx : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      (cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal :=
    measurable_real_toNNReal.comp hcell0
  have hxpow : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      (cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal ^ γ :=
    measurable_rpow_pos hx
      (fun X => Real.toNNReal_pos.mpr (cellRegularity_split hreg hc ω₀ u X).1) γ
  have hlife : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      lifetime γ (splitSystem ξ ω₀ X u) :=
    CellMeasurable.measurable_lifetime (fun X => (regular_split hreg ω₀ X).cadlag u)
      (measurable_splitSystem ξ ω₀ u) γ
  have htime : Measurable fun (X : PastRange n ξ × GenerationRange n ξ) =>
      ((cell γ c (splitSystem ξ ω₀ X) u 0).toNNReal ^ γ / c) *
        (lifetime γ (splitSystem ξ ω₀ X u)).toNNReal :=
    (hxpow.div_const c).mul (ENNReal.measurable_toNNReal.comp hlife)
  convert Measurable.ennreal_ofReal
    ((NNReal.continuous_coe.measurable.comp htime).pow_const 5) using 1
  funext X
  rw [absorptionTime_cell_split hreg hc ω₀ u X]
  rfl

end PlanarMapsGrowthFragmentations.CellLaw.Independence
