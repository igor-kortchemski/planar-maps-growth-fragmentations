/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Statements on the limit process

Each statement is a proposition. Those on cell systems hold for all independent driving processes
`ξ u` with the law of `ξ`, on any probability space; `ExistsCellSystem` says that there are some.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations

/-! ## The exponents `Ψ` and `κ` -/

/-- The drift of `ξ`: `Ψ'(0) = -8/3 + ∫ (1 - x + log x) ν(dx) = -8/3 + (8/9)(17 - 6π) < 0`. The
paper prints `6π - 18` for `17 - 6π`. -/
def PsiDrift : Prop :=
  HasDerivAt Psi (-(8 / 3) + ∫ x, (1 - x + Real.log x) ∂nu) 0 ∧
    -(8 / 3) + ∫ x, (1 - x + Real.log x) ∂nu = -(8 / 3) + 8 / 9 * (17 - 6 * Real.pi) ∧
    -(8 / 3) + 8 / 9 * (17 - 6 * Real.pi) < 0

/-- The formulas for `κ`, and its sign. For `q > 3/2`,
`κ(q) = -(8/3) q + ∫ (x^q - 1 + q (1 - x) + (1 - x)^q) ν(dx) = (4√π/3) Γ(q - 3/2) / Γ(q - 3)`, where
`1 / Γ(0) = 1 / Γ(-1) = 0`, as in Mathlib; for `q ≤ 3/2`, `κ(q) = +∞`. The set of the `q > 0` with
`κ(q) ≤ 0` is `[2, 3]`. -/
def KappaFormula : Prop :=
  (∀ q : ℝ, 3 / 2 < q →
    kappa q = ((-(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂nu : ℝ) : EReal) ∧
    kappa q = ((4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) : ℝ) : EReal)) ∧
  (∀ q : ℝ, q ≤ 3 / 2 → kappa q = ⊤) ∧
  {q : ℝ | 0 < q ∧ kappa q ≤ 0} = Icc 2 3

/-! ## Existence and regularity -/

/-- There are a probability space and independent processes `ξ u`, `u ∈ 𝕌`, with the law of `ξ`;
hence there is a cell system for each choice of the parameters. -/
def ExistsCellSystem : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Ulam → ℝ≥0 → ℝ),
    IsProbabilityMeasure μ ∧ IsDriving ξ μ

/-- The Lévy–Khinchin formula `E[e^{iλξ(t)}] = e^{tΦ(λ)}`, for every process with the law of `ξ`. -/
def XiCharacteristicFunction : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → ∀ (t : ℝ≥0) (l : ℝ),
      ∫ ω, Complex.exp (Complex.I * l * ξ ω t) ∂μ = Complex.exp (t * charExponent l)

/-- The conventions of the definition of a cell system are never used: almost surely, every cell has
a positive initial size (so every cell has infinitely many jumps and all labels are used), is
càdlàg, has no upward jump, is absorbed at `0` in finite time and continuously, and has jumps of
distinct sizes. -/
def CellRegularity : Prop :=
  ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ᵐ ω ∂μ, ∀ u,
      0 < cell γ c (ξ ω) u 0 ∧ IsCadlag (cell γ c (ξ ω) u) ∧
      (∀ t, 0 ≤ drop (cell γ c (ξ ω) u) t) ∧
      (∃ T, 0 < T ∧ (∀ t < T, 0 < cell γ c (ξ ω) u t) ∧ (∀ t ≥ T, cell γ c (ξ ω) u t = 0) ∧
        drop (cell γ c (ξ ω) u) T = 0) ∧
      InjOn (drop (cell γ c (ξ ω) u)) {t | 0 < drop (cell γ c (ξ ω) u) t}

/-! ## Summability -/

/-- **Lemma 3 of Bertoin**, for `2 < q < 3`: the initial sizes of the cells satisfy
`E[∑_u 𝒳_u(0)^q] = Ψ(q) / κ(q) < ∞`. -/
def BertoinLemma3 : Prop :=
  ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ q ∈ Ioo (2 : ℝ) 3,
      ∫⁻ ω, ∑' u, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ =
        ENNReal.ofReal (Psi q / (kappa q).toReal)

/-- **Corollary 4 of Bertoin**, for `2 < q < 3`: `E[∑_u (sup_t 𝒳_u(t))^q] < ∞`. As a consequence,
almost surely, the sizes of the cells are cube-summable at all times and `t ↦ 𝐗(t)` is càdlàg with
values in `ℓ³↓`. -/
def BertoinCorollary4 : Prop :=
  ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ q ∈ Ioo (2 : ℝ) 3,
        ∫⁻ ω, ∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ < ⊤) ∧
      ∀ᵐ ω ∂μ, (∀ t, Summable fun u => cellAt γ c (ξ ω) u t ^ 3) ∧
        IsCadlag (growthFragmentation γ c (ξ ω))

/-- The assertion of Section 4.1: for every `t ≥ 0`, almost surely, the family of the sizes of the
cells alive at time `t` is `q`-summable for every `q ∈ [2, 3]`. -/
def FixedTimeSummability : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ t : ℝ≥0, ∀ᵐ ω ∂μ, ∀ q ∈ Icc (2 : ℝ) 3,
      Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ q

/-- **Lemma 20**: almost surely, `sup_t ∑_{u ∉ 𝕌_k} 𝒳̄_u(t)³ → 0` as `k → ∞`. -/
def Lemma20 : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ᵐ ω ∂μ,
      Tendsto (fun k => ⨆ t, ∑' u : ↥(ulamBlock k)ᶜ,
        ENNReal.ofReal (cell (1 / 2) (2 * tTri / aTri) (ξ ω) u t ^ 3)) atTop (𝓝 0)

/-- **Corollary 3 of Bertoin**: the extinction time of `𝐗` is almost surely finite. -/
def FiniteExtinction : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      ∀ᵐ ω ∂μ, extinctionTime (1 / 2) 1 (ξ ω) < ⊤

end PlanarMapsGrowthFragmentations
