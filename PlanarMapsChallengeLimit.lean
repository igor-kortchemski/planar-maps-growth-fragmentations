/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
/-!
# PlanarMapsChallengeLimit: limit-process entry
-/
@[expose] public section
set_option autoImplicit false
set_option linter.auxLemma false
namespace PlanarMapsGrowthFragmentations
section Skorokhod
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
instance fact_one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
theorem Ell3Dec._proof_1 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] Ell3Dec._proof_1
/-- `ℓ³↓`: the sequences `x₀ ≥ x₁ ≥ ⋯ ≥ 0` with `∑ xᵢ³ < ∞`, with the distance `(∑` … -/
def Ell3Dec : Type := {x : lp (fun _ : ℕ => ℝ) 3 // Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ (x : ℕ → ℝ) i}
namespace Ell3Dec
noncomputable instance instMetricSpace : MetricSpace Ell3Dec :=
  inferInstanceAs (MetricSpace (Subtype _))
noncomputable instance : MeasurableSpace Ell3Dec := borel _
instance : BorelSpace Ell3Dec := ⟨rfl⟩
noncomputable instance instFunLikeNatReal : FunLike Ell3Dec ℕ ℝ where
  coe x := x.1
  coe_injective _ _ h := Subtype.ext (lp.ext h)
noncomputable instance instZero : Zero Ell3Dec := ⟨⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩
end Ell3Dec
/-- The family `(x_j)` of nonnegative reals ranked in nonincreasing order, with … -/
noncomputable def ranked {J : Type*} (x : J → ℝ) : Ell3Dec := open Classical in
  if h : ∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard
  then h.choose else 0
end Skorokhod
section CellSystem
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
theorem nu._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem nu._proof_2 : (4 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 4
attribute [local instance] nu._proof_1 nu._proof_2
/-- The dislocation measure `ν(dx) = (x(1 - x))^{-5/2} dx` on `[1/2, 1)`. -/
noncomputable def nu : Measure ℝ := (volume.restrict (Ico (1 / 2) 1)).withDensity
    fun x => ENNReal.ofReal ((x * (1 - x)) ^ (-5 / 2 : ℝ))
theorem Psi._proof_1 : (7 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 7
theorem Psi._proof_2 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] Psi._proof_1 Psi._proof_2
/-- `Ψ(q) = -(8/3) q + ∫ (x^q - 1 + q (1 - x)) ν(dx)`. -/
noncomputable def Psi (q : ℝ) : ℝ := -(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu
/-- `κ(q) = Ψ(q) + ∫ (1 - x)^q ν(dx)`, with value `+∞` when the integral diverges. -/
noncomputable def kappa (q : ℝ) : EReal :=
  Psi q + ((∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu : ℝ≥0∞) : EReal)
/-- `Π`, the Lévy measure of `ξ`: the image of `ν` under the logarithm. -/
noncomputable def levyMeasure : Measure ℝ := nu.map Real.log
/-- The characteristic exponent `Φ(λ) = Ψ(iλ)`: `Φ(λ) = -(8/3) iλ + ∫ (e^{iλx} - 1 +` … -/
noncomputable def charExponent (l : ℝ) : ℂ := -(8 / 3) * (Complex.I * l) + ∫ x : ℝ,
    (Complex.exp (Complex.I * l * x) - 1 + Complex.I * l * (1 - Complex.exp x)) ∂levyMeasure
/-- `ξ` has the law of the Lévy process with Laplace exponent `Ψ`, started from `0` … -/
structure IsXi {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ≥0 → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable fun ω => ξ ω t
  cadlag : ∀ᵐ ω ∂μ, IsCadlag (ξ ω)
  zero : ∀ᵐ ω ∂μ, ξ ω 0 = 0
  indep : HasIndepIncrements (fun t ω => ξ ω t) μ
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
    mgf (fun ω => ξ ω t - ξ ω s) μ q = Real.exp (((t : ℝ) - s) * Psi q)
/-- `∫_0^u e^{γ y(s)} ds`. -/
noncomputable def clock (γ : ℝ) (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (u : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))
/-- `∫_0^∞ e^{γ y(s)} ds`. -/
noncomputable def lifetime (γ : ℝ) (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))
/-- The Lamperti transform of `y`, started from `1` if `y(0) = 0`: `e^{y(τ(t))}` for … -/
noncomputable def lamperti (γ : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := open Classical in
  if (t : ℝ≥0∞) < lifetime γ y then Real.exp (y (sInf {u | (t : ℝ≥0∞) < clock γ y u})) else 0
/-- The size `f(t-) - f(t)` of the downward jump of `f` at `t`. It is `0` at `t =` … -/
noncomputable def drop (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Function.leftLim f t - f t
/-- `t` is the time of the downward jump of `f` of rank `j = 0, 1, 2, …`: the jumps … -/
def IsRankedJump (f : ℝ≥0 → ℝ) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < drop f t ∧ {s | drop f t < drop f s ∨ (drop f s = drop f t ∧ s < t)}.encard = j
/-- The time of the jump of rank `j` of `f`, which is unique; `∞` if there is none. -/
noncomputable def jumpTime (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsRankedJump f j t), (t : ℝ≥0∞)
/-- The size of the jump of rank `j` of `f`; `0` if there is none, since then … -/
noncomputable def jumpSize (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ := drop f (jumpTime f j).toNNReal
/-- The Ulam tree `𝕌 = ⋃ ℕⁿ`. The word `(u₁, …, uₙ)` is the list `[uₙ, …, u₁]`, so … -/
abbrev Ulam : Type := List ℕ
/-- The size of the cell `u` as a function of its age, in the cell system driven by … -/
noncomputable def cell (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0 → ℝ
  | [], t => lamperti γ (y []) (c * t)
  | j :: u, t =>
    let x := jumpSize (cell γ c y u) j
    x * lamperti γ (y (j :: u)) (x.toNNReal ^ (-γ) * (c * t))
/-- `β_u`: the age of the mother of `u` at the birth of `u`, that is the time of the … -/
noncomputable def birthAge (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => jumpTime (cell γ c y u) j
/-- `b_u`, the birth time of `u`: the sum of `β_v` over the ancestors `v` of `u` … -/
noncomputable def birthTime (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => birthTime γ c y u + birthAge γ c y (j :: u)
/-- The size of the cell `u` at time `t`: `𝒳_u(t - b_u)` if `b_u ≤ t`, and `0` … -/
noncomputable def cellAt (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (u : Ulam) (t : ℝ≥0) : ℝ :=
  open Classical in
  if birthTime γ c y u ≤ t then cell γ c y u (t - (birthTime γ c y u).toNNReal) else 0
/-- The growth-fragmentation `t ↦ 𝐗(t)`: the sizes of the cells at time `t`, ranked … -/
noncomputable def growthFragmentation (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (t : ℝ≥0) : Ell3Dec :=
  ranked fun u => cellAt γ c y u t
/-- The random paths `ξ u`, `u ∈ 𝕌`, are independent with the law of `ξ`. The … -/
structure IsDriving {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (μ : Measure Ω) :
    Prop where
  isXi : ∀ u, IsXi (fun ω => ξ ω u) μ
  indep : iIndepFun (fun u ω => ξ ω u) μ
end CellSystem
section Limit
universe u
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
theorem PsiDrift._proof_2 : (7 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 7
theorem PsiDrift._proof_3 : (2 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 2
theorem PsiDrift._proof_4 : (8 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 8
theorem PsiDrift._proof_5 : (16 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 16
theorem PsiDrift._proof_6 : (5 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 5
attribute [local instance] PsiDrift._proof_2 PsiDrift._proof_3 PsiDrift._proof_4
  PsiDrift._proof_5 PsiDrift._proof_6
/-- The drift of `ξ`: `Ψ'(0) = -8/3 + ∫ (1 - x + log x) ν(dx) = -8/3 + (8/9)(17 -` … -/
def PsiDrift : Prop := HasDerivAt Psi (-(8 / 3) + ∫ x, (1 - x + Real.log x) ∂nu) 0 ∧
    -(8 / 3) + ∫ x, (1 - x + Real.log x) ∂nu = -(8 / 3) + 8 / 9 * (17 - 6 * Real.pi) ∧
    -(8 / 3) + 8 / 9 * (17 - 6 * Real.pi) < 0
/-- The drift of `ξ`: `Ψ'(0) = -8/3 + ∫ (1 - x + log x) ν(dx) = -8/3 + (8/9)(17 -` … -/
theorem psiDrift : PsiDrift := by sorry
theorem KappaFormula._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem KappaFormula._proof_2 : (3 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3
attribute [local instance] KappaFormula._proof_1 KappaFormula._proof_2
/-- The formulas for `κ`, and its sign. For `q > 3/2`, `κ(q) = -(8/3) q + ∫ (x^q - 1` … -/
def KappaFormula : Prop := (∀ q : ℝ, 3 / 2 < q →
    kappa q = ((-(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂nu : ℝ) : EReal) ∧
    kappa q = ((4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) : ℝ) : EReal)) ∧
  (∀ q : ℝ, q ≤ 3 / 2 → kappa q = ⊤) ∧
  {q : ℝ | 0 < q ∧ kappa q ≤ 0} = Icc 2 3
/-- The formulas for `κ`, and its sign. For `q > 3/2`, `κ(q) = -(8/3) q + ∫ (x^q - 1` … -/
theorem kappaFormula : KappaFormula := by sorry
/-- The Lévy–Khinchin formula `E[e^{iλξ(t)}] = e^{tΦ(λ)}`, for every process with … -/
def XiCharacteristicFunction : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → ∀ (t : ℝ≥0) (l : ℝ),
      ∫ ω, Complex.exp (Complex.I * l * ξ ω t) ∂μ = Complex.exp (t * charExponent l)
/-- The Lévy–Khinchin formula `E[e^{iλξ(t)}] = e^{tΦ(λ)}`, for every process with … -/
theorem xiCharacteristicFunction : XiCharacteristicFunction.{u} := by sorry
/-- **Lemma 3 of Bertoin**, for `2 < q < 3`: the initial sizes of the cells satisfy … -/
def BertoinLemma3 : Prop := ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ q ∈ Ioo (2 : ℝ) 3,
      ∫⁻ ω, ∑' u, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ =
        ENNReal.ofReal (Psi q / (kappa q).toReal)
/-- **Lemma 3 of Bertoin**, for `2 < q < 3`: the initial sizes of the cells satisfy … -/
theorem bertoinLemma3 : BertoinLemma3.{u} := by sorry
/-- **Corollary 4 of Bertoin**, for `2 < q < 3`: `E[∑_u (sup_t 𝒳_u(t))^q] < ∞`. As a … -/
def BertoinCorollary4 : Prop := ∀ (γ : ℝ) (c : ℝ≥0), 0 < γ → 0 < c →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ q ∈ Ioo (2 : ℝ) 3,
        ∫⁻ ω, ∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ < ⊤) ∧
      ∀ᵐ ω ∂μ, (∀ t, Summable fun u => cellAt γ c (ξ ω) u t ^ 3) ∧
        IsCadlag (growthFragmentation γ c (ξ ω))
/-- **Corollary 4 of Bertoin**, for `2 < q < 3`: `E[∑_u (sup_t 𝒳_u(t))^q] < ∞`. As a … -/
theorem bertoinCorollary4 : BertoinCorollary4.{u} := by sorry
end Limit
end PlanarMapsGrowthFragmentations
