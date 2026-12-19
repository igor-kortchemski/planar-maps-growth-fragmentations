/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import PlanarMapsGrowthFragmentations.Defs.Skorokhod

/-!
# The Lévy process `ξ`, its Lamperti transforms, cell systems, the growth-fragmentation

A path is a function of `ℝ≥0`. A process is a map `ω ↦ path`. Everything after the definition of
the law of `ξ` is a deterministic function of the paths of the driving processes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

/-! ## The Lévy process `ξ` -/

/-- The dislocation measure `ν(dx) = (x(1 - x))^{-5/2} dx` on `[1/2, 1)`. -/
noncomputable def nu : Measure ℝ :=
  (volume.restrict (Ico (1 / 2) 1)).withDensity
    fun x => ENNReal.ofReal ((x * (1 - x)) ^ (-5 / 2 : ℝ))

/-- `Ψ(q) = -(8/3) q + ∫ (x^q - 1 + q (1 - x)) ν(dx)`. -/
noncomputable def Psi (q : ℝ) : ℝ := -(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu

/-- `κ(q) = Ψ(q) + ∫ (1 - x)^q ν(dx)`, with value `+∞` when the integral diverges. -/
noncomputable def kappa (q : ℝ) : EReal :=
  Psi q + ((∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu : ℝ≥0∞) : EReal)

/-- `Π`, the Lévy measure of `ξ`: the image of `ν` under the logarithm. -/
noncomputable def levyMeasure : Measure ℝ := nu.map Real.log

/-- The characteristic exponent `Φ(λ) = Ψ(iλ)`:
`Φ(λ) = -(8/3) iλ + ∫ (e^{iλx} - 1 + iλ (1 - e^x)) Π(dx)`. -/
noncomputable def charExponent (l : ℝ) : ℂ :=
  -(8 / 3) * (Complex.I * l) + ∫ x : ℝ,
    (Complex.exp (Complex.I * l * x) - 1 + Complex.I * l * (1 - Complex.exp x)) ∂levyMeasure

/-- `ξ` has the law of the Lévy process with Laplace exponent `Ψ`, started from `0`: almost surely
càdlàg, with independent increments and `E[e^{q (ξ(t) - ξ(s))}] = e^{(t - s) Ψ(q)}` for `s ≤ t` and
`q ≥ 0`. These identities determine the law of the increments (the expectation is finite, since
`mgf` is `0` otherwise), hence that of `ξ`, which has almost surely no positive jump. -/
structure IsXi {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ≥0 → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable fun ω => ξ ω t
  cadlag : ∀ᵐ ω ∂μ, IsCadlag (ξ ω)
  zero : ∀ᵐ ω ∂μ, ξ ω 0 = 0
  indep : HasIndepIncrements (fun t ω => ξ ω t) μ
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
    mgf (fun ω => ξ ω t - ξ ω s) μ q = Real.exp (((t : ℝ) - s) * Psi q)

/-! ## Lamperti transforms -/

/-- `∫_0^u e^{γ y(s)} ds`. -/
noncomputable def clock (γ : ℝ) (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (u : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))

/-- `∫_0^∞ e^{γ y(s)} ds`. -/
noncomputable def lifetime (γ : ℝ) (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * y s.toNNReal))

/-- The Lamperti transform of `y`, started from `1` if `y(0) = 0`: `e^{y(τ(t))}` for
`t < ∫_0^∞ e^{γ y(s)} ds`, with `τ(t) = inf {u ≥ 0 : ∫_0^u e^{γ y(s)} ds > t}`, and `0` afterwards.
The index of self-similarity is `α = -γ`. -/
noncomputable def lamperti (γ : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  open Classical in
  if (t : ℝ≥0∞) < lifetime γ y then Real.exp (y (sInf {u | (t : ℝ≥0∞) < clock γ y u})) else 0

/-- `𝗍_△ = √3 / (8 √π)`. -/
noncomputable def tTri : ℝ≥0 := NNReal.sqrt 3 / (8 * NNReal.sqrt NNReal.pi)

/-- `𝖺_△ = 1 / (2 √3)`. -/
noncomputable def aTri : ℝ≥0 := 1 / (2 * NNReal.sqrt 3)

/-- `X`, started from `1`, of index `-1/2`: `X(t) = e^{ξ(τ(t))}` with `τ` the inverse of
`u ↦ ∫_0^u e^{ξ(s)/2} ds`. Here `y` is the path of `ξ`. -/
noncomputable def cellX (y : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := lamperti (1 / 2) y

/-- `X̃`, started from `1`, of index `-3/2`, with the same driving path `y`. -/
noncomputable def cellXTilde (y : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := lamperti (3 / 2) y

/-- `X̄(t) = X((2 𝗍_△ / 𝖺_△) t)`. -/
noncomputable def cellXBar (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := cellX y (2 * tTri / aTri * t)

/-! ## Ranked jumps of a path -/

/-- The size `f(t-) - f(t)` of the downward jump of `f` at `t`. It is `0` at `t = 0`, and also where
`f` has no left limit. -/
noncomputable def drop (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Function.leftLim f t - f t

/-- `t` is the time of the downward jump of `f` of rank `j = 0, 1, 2, …`: the jumps are ranked by
decreasing size and, for equal sizes, by increasing time, and exactly `j` jumps come before it. -/
def IsRankedJump (f : ℝ≥0 → ℝ) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < drop f t ∧ {s | drop f t < drop f s ∨ (drop f s = drop f t ∧ s < t)}.encard = j

/-- The time of the jump of rank `j` of `f`, which is unique; `∞` if there is none. -/
noncomputable def jumpTime (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsRankedJump f j t), (t : ℝ≥0∞)

/-- The size of the jump of rank `j` of `f`; `0` if there is none, since then
`(jumpTime f j).toNNReal = 0` and `drop f 0 = 0`. -/
noncomputable def jumpSize (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ := drop f (jumpTime f j).toNNReal

/-! ## Cell systems -/

/-- The Ulam tree `𝕌 = ⋃ ℕⁿ`. The word `(u₁, …, uₙ)` is the list `[uₙ, …, u₁]`, so `j :: u` is the
daughter `uj` of `u`, and the ancestors of `u` (`u` included) are its suffixes. The daughters of `u`
are numbered `0, 1, 2, …`, while the paper starts at `1`. -/
abbrev Ulam : Type := List ℕ

/-- `𝕌_k`: the words of length at most `k` with letters among the first `k`. -/
def ulamBlock (k : ℕ) : Set Ulam := {u | u.length ≤ k ∧ ∀ j ∈ u, j < k}

/-- The size of the cell `u` as a function of its age, in the cell system driven by the paths
`y u`, `u ∈ 𝕌`. A cell of initial size `x` has size `x 𝓛(x^{-γ} c t)` at age `t`, with `𝓛` the
Lamperti transform (parameter `γ`) of its own path. The ancestor `[]` has initial size `1`. The
daughter `j :: u` has for initial size the jump of rank `j` of `u`, and is `0` at all ages if there
is none. The cell systems of the paper have the parameters
* `𝒳`, which stems from `X`: `γ = 1/2`, `c = 1`;
* `𝒳'`, which stems from `X'(t) = X̃(2 𝗍_△ t)`: `γ = 3/2`, `c = 2 𝗍_△`;
* `𝒳̄`, which stems from `X̄`: `γ = 1/2`, `c = 2 𝗍_△ / 𝖺_△`. -/
noncomputable def cell (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0 → ℝ
  | [], t => lamperti γ (y []) (c * t)
  | j :: u, t =>
    let x := jumpSize (cell γ c y u) j
    x * lamperti γ (y (j :: u)) (x.toNNReal ^ (-γ) * (c * t))

/-- `β_u`: the age of the mother of `u` at the birth of `u`, that is the time of the corresponding
jump; `∞` if there is none, and `β_∅ = 0`. -/
noncomputable def birthAge (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => jumpTime (cell γ c y u) j

/-- `b_u`, the birth time of `u`: the sum of `β_v` over the ancestors `v` of `u`, `u` included. -/
noncomputable def birthTime (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => birthTime γ c y u + birthAge γ c y (j :: u)

/-- The size of the cell `u` at time `t`: `𝒳_u(t - b_u)` if `b_u ≤ t`, and `0` before its birth. -/
noncomputable def cellAt (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (u : Ulam) (t : ℝ≥0) : ℝ :=
  open Classical in
  if birthTime γ c y u ≤ t then cell γ c y u (t - (birthTime γ c y u).toNNReal) else 0

/-- The growth-fragmentation `t ↦ 𝐗(t)`: the sizes of the cells at time `t`, ranked in `ℓ³↓`. The
process `𝐗` of the paper has `γ = 1/2` and `c = 1`. The value is `0` if the sum of the cubes is
infinite. -/
noncomputable def growthFragmentation (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) (t : ℝ≥0) : Ell3Dec :=
  ranked fun u => cellAt γ c y u t

/-- The extinction time: the infimum of the times at which no cell is alive; `∞` if there is
none. -/
noncomputable def extinctionTime (γ : ℝ) (c : ℝ≥0) (y : Ulam → ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∀ u, cellAt γ c y u t = 0), (t : ℝ≥0∞)

/-- The random paths `ξ u`, `u ∈ 𝕌`, are independent with the law of `ξ`. The associated cells
`cell γ c (ξ ω) u` then form a cell system: given the cells of the first `n` generations, the cells
of the next one are independent, each with the law of the cell process started from its initial
size. Every cell system is, in law, of this form. -/
structure IsDriving {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (μ : Measure Ω) :
    Prop where
  isXi : ∀ u, IsXi (fun ω => ξ ω u) μ
  indep : iIndepFun (fun u ω => ξ ω u) μ

end PlanarMapsGrowthFragmentations
