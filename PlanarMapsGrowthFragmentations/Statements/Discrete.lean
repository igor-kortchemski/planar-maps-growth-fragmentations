/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Martingale.Basic
public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import PlanarMapsGrowthFragmentations.Defs.Layers

/-!
# Statements on peeling explorations of Boltzmann triangulations

Each statement is a proposition. `boltzmann p` is the law `ℙ^{(p)}`, and `ℙ_∞^{(p)}` is any law `μ`
with `IsUIPT p μ`; `UIPTExists` and `UIPTUnique` say that there is exactly one. A triangulation with
holes `𝐡` which arises after `n` steps of peeling is written `ℋ_n(T₀)` for some triangulation `T₀`.
The statements on the peeling by layers hold for every choice of the edges which it leaves free;
`LayersExist` says that there is such an algorithm.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Nat

namespace PlanarMapsGrowthFragmentations

/-! ## Enumeration and the infinite triangulation -/

/-- The exact count: `#𝒯_{n,p} = 4^{n-1} p (2p)! (2p + 3n - 5)!! / ((p!)² n! (2p + n - 1)!!)` for
`p ≥ 1` and `(n, p) ≠ (0, 1)`, with `(-1)!! = 1`. It is written without division. -/
def Enumeration : Prop := ∀ n p : ℕ, 1 ≤ p → (n, p) ≠ (0, 1) →
  4 * p ! ^ 2 * n ! * (2 * p + n - 1)‼ * (triangulations n p).ncard =
    4 ^ n * p * (2 * p)! * (2 * p + 3 * n - 5)‼

/-- `Z(1) = (2 - √3) / 4` and `Z(p) = 6^p (2p - 5)!! / (8 √3 p!)` for `p ≥ 2`, with `(-1)!! = 1`;
the series converge. -/
def PartitionFunction : Prop :=
  (∀ p, 1 ≤ p → Summable fun n => criticalWeight ^ n * ((triangulations n p).ncard : ℝ)) ∧
    Z 1 = (2 - √3) / 4 ∧ ∀ p, 2 ≤ p → Z p = 6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)

/-- For `p ≥ 1`, the Boltzmann law `ℙ^{(p)}` is a probability measure. -/
def BoltzmannProbability : Prop := ∀ p, 1 ≤ p → IsProbabilityMeasure (boltzmann p)

/-- The UIPT of the `p`-gon exists. -/
def UIPTExists : Prop := ∀ p, 1 ≤ p → ∃ μ, IsUIPT p μ

/-- The law of the UIPT of the `p`-gon is unique. -/
def UIPTUnique : Prop := ∀ p μ μ', IsUIPT p μ → IsUIPT p μ' → μ = μ'

/-! ## The law of a peeling exploration -/

/-- `(12 √3)^{-N} Z(p)^{-1} ∏ Z(ℓ_i)`, with `N` the number of inner vertices of `𝐡` and `ℓ_i` the
perimeters of its cycles. -/
noncomputable def boltzmannWeight {T : RootedMap} (p : ℕ) (h : WithHoles T) : ℝ :=
  criticalWeight ^ h.innerVertices / Z p * (h.holes.map fun c => Z c.length).prod

/-- `(12 √3)^{-N} C(p)^{-1} (∏ Z(ℓ_i)) ∑ C(ℓ_j) / Z(ℓ_j)`. -/
noncomputable def uiptWeight {T : RootedMap} (p : ℕ) (h : WithHoles T) : ℝ :=
  criticalWeight ^ h.innerVertices / C p * (h.holes.map fun c => Z c.length).prod *
    (h.holes.map fun c => C c.length / Z c.length).sum

/-- The event that `ℋ_n(T) = 𝐡` and that, for each `i`, the triangulation which fills the `i`-th
hole belongs to `B i`. -/
def fillingEvent (A : PeelingAlgorithm) (n : ℕ) {T₀ : RootedMap} (h : WithHoles T₀)
    (B : ℕ → Set Triangulation) : Set Triangulation :=
  {T | h.Same (A.explore T n) ∧
    ∀ i c, (A.explore T n).holes[i]? = some c → ∃ t ∈ B i, T.IsFilling c t}

/-- **Proposition 3.** Let `𝐡 = ℋ_n(T₀)`, with cycles of perimeters `ℓ_1, …, ℓ_k`.
* `ℙ^{(p)}(ℋ_n = 𝐡)` and `ℙ_∞^{(p)}(ℋ_n = 𝐡)` are given by the two weights.
* Under `ℙ^{(p)}`, given `ℋ_n = 𝐡`, the triangulations that fill the holes are independent, with
  laws `ℙ^{(ℓ_i)}`.
* Under `ℙ_∞^{(p)}`, given `ℋ_n = 𝐡`, the same holds except that the `J`-th one has the law
  `ℙ_∞^{(ℓ_J)}`, where `J` is chosen with probability proportional to `C(ℓ_J) / Z(ℓ_J)`.

Here `U q` is the law `ℙ_∞^{(q)}`. -/
def Proposition3 : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i => h.holes[i].length
    let w : Fin h.holes.length → ℝ := fun j => C (ℓ j) / Z (ℓ j)
    let S := {T : Triangulation | h.Same (A.explore T n)}
    (boltzmann p S = ENNReal.ofReal (boltzmannWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        boltzmann p (fillingEvent A n h B) = boltzmann p S * ∏ i, boltzmann (ℓ i) (B i)) ∧
    ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
      U p S = ENNReal.ofReal (uiptWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        U p (fillingEvent A n h B) = U p S * ∑ j, ENNReal.ofReal (w j / ∑ i, w i) *
          ∏ i, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i)

/-- **Corollary 4.** The two formulas of Proposition 3 hold at a stopping time `τ`, for every `𝐡`
such that `ℋ_τ = 𝐡` and `τ < ∞` with positive probability. -/
def Corollary4 : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
  ∀ τ : Triangulation → WithTop ℕ, IsStoppingTime A.filtration τ →
  ∀ (T₀ : Triangulation) (k : ℕ),
    let h := A.explore T₀ k
    let S := {T | τ T ≠ ⊤ ∧ h.Same (A.exploreAt T (τ T))}
    (0 < boltzmann p S → boltzmann p S = ENNReal.ofReal (boltzmannWeight p h)) ∧
      ∀ μ, IsUIPT p μ → 0 < μ S → μ S = ENNReal.ofReal (uiptWeight p h)

/-- The law of the fillings at a stopping time `τ`. Under `ℙ^{(p)}`, given `ℋ_τ = 𝐡` and `τ < ∞`,
the triangulations that fill the holes of `𝐡` are independent, with the Boltzmann laws of the
perimeters of the holes. -/
def FillingsAtStoppingTime : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
  ∀ τ : Triangulation → WithTop ℕ, IsStoppingTime A.filtration τ →
  ∀ (T₀ : Triangulation) (k : ℕ),
    let h := A.explore T₀ k
    let S := {T | τ T ≠ ⊤ ∧ h.Same (A.exploreAt T (τ T))}
    0 < boltzmann p S → ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
      boltzmann p {T ∈ S | ∀ i c, (A.exploreAt T (τ T)).holes[i]? = some c →
          ∃ t ∈ B i, T.IsFilling c t} =
        boltzmann p S * ∏ i : Fin h.holes.length, boltzmann h.holes[i].length (B i)

/-! ## The two martingales -/

/-- **Proposition 5.** `g(p)` is the mean number of inner vertices of a Boltzmann triangulation of
the `p`-gon. -/
def Proposition5 : Prop :=
  ∀ p, 1 ≤ p → ∫⁻ T, (T.innerVertices : ℝ≥0∞) ∂boltzmann p = ENNReal.ofReal (volumeWeight p)

/-- **Proposition 6.** Under `ℙ^{(p)}`, the process `(V_n)` is a nonnegative uniformly integrable
martingale with `V_0 = g(p)`. -/
def Proposition6 : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
    (∀ n T, 0 ≤ A.V n T) ∧ (∀ T : Triangulation, T.perimeter = p → A.V 0 T = volumeWeight p) ∧
      Martingale A.V A.filtration (boltzmann p) ∧ UniformIntegrable A.V 1 (boltzmann p)

/-- **Proposition 7.** Under `ℙ^{(p)}`, the process `(M_n)` is a nonnegative martingale with
`M_0 = f(p)`. -/
def Proposition7 : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ), 1 ≤ p →
    (∀ n T, 0 ≤ A.M n T) ∧ (∀ T : Triangulation, T.perimeter = p → A.M 0 T = cycleWeight p) ∧
      Martingale A.M A.filtration (boltzmann p)

/-- **Corollary 8.** If `τ_0 ≤ τ_1 ≤ ⋯` are stopping times which are almost surely finite under
`ℙ^{(p)}` and under `ℙ_∞^{(p)}`, then `(M_{τ_n})` is an `(ℱ_{τ_n})`-martingale
under `ℙ^{(p)}`. (The value of `stoppedValue` where `τ_n = ∞` is irrelevant.) -/
def Corollary8 : Prop :=
  ∀ (A : PeelingAlgorithm) (p : ℕ) (μ : Measure Triangulation), 1 ≤ p → IsUIPT p μ →
  ∀ (τ : ℕ → Triangulation → WithTop ℕ) (hτ : ∀ n, IsStoppingTime A.filtration (τ n))
    (hmono : Monotone τ), (∀ n, ∀ᵐ T ∂boltzmann p, τ n T ≠ ⊤) → (∀ n, ∀ᵐ T ∂μ, τ n T ≠ ⊤) →
    Martingale (fun n => stoppedValue A.M (τ n)) (stoppedFiltration hτ hmono) (boltzmann p)

/-! ## The chain of the locally largest cycle -/

/-- Let the algorithm stop only when there is no hole. Under `ℙ^{(p)}`, the perimeters of the
locally largest cycles, with the perimeters of the daughters, form the chain started from `p`
with the transition probabilities `markedKernel`. -/
def LocallyLargestChain : Prop :=
  ∀ A : PeelingAlgorithm, (∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = []) →
  ∀ (p : ℕ), 1 ≤ p → ∀ (n : ℕ) (x y : ℕ → ℕ), x 0 = p →
    boltzmann p {T | (∀ i ≤ n, (A.cycle T [] i).length = x i) ∧
        ∀ i < n, A.daughterSize T [] i = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i))

/-- **Lemma 10**, with a corrected constant in (ii).
* (i) `p^{3/2} ∫ F dΠ^{(p)} → 2 𝗍_△ ∫ F dΠ` for `F ≥ 0` continuous with compact support such that
  `F(x) = O(x²)` as `x → 0`.
* (ii) `p^{3/2} ∫_{[-1,1]} x Π^{(p)}(dx) → - 𝗍_△ 32 (3π - 7) / 9`. -/
def Lemma10 : Prop :=
  (∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → (∀ x, 0 ≤ F x) → F =O[𝓝 0] (fun x => x ^ 2) →
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x, F x ∂logStepLaw p) atTop
      (𝓝 (2 * tTri * ∫ x, F x ∂levyMeasure))) ∧
  Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Icc (-1) 1, x ∂logStepLaw p) atTop
    (𝓝 (-tTri * (32 * (3 * Real.pi - 7) / 9)))

/-! ## Peeling by layers -/

/-- For every `c` there is a peeling by layers frozen below level `c`. -/
def LayersExist : Prop := ∀ c : ℝ, ∃ A : PeelingAlgorithm, A.IsLayersFrozenBelow c

/-- **Equation (27)**: `B_r(T) = ℋ_{θ_r}(T)`, and `θ_r` is finite. The two triangulations with holes
have the same faces and the same cycles. -/
def BallEqLayers : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers → ∀ (T : Triangulation) (r : ℕ), A.theta r T ≠ ⊤ ∧
    let h := A.exploreAt T (A.theta r T)
    let cycles : List (Set T.Dart) := h.holes.map fun c => {d | d ∈ c}
    h.faces = T.ballFaces r ∧ cycles.Nodup ∧ {c | c ∈ cycles} = T.ballCycles r

/-- **Proposition 11**, with the filtration `(ℱ_{θ_r})_{r ≥ 0}`. For the peeling by layers, the
times `θ_r` are stopping times, nondecreasing in `r`, and `(M_{θ_r})` is an
`(ℱ_{θ_r})`-martingale under `ℙ^{(p)}`. -/
def Proposition11 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers → ∀ p, 1 ≤ p →
    ∃ (hθ : ∀ r, IsStoppingTime A.filtration (A.theta r)) (hmono : Monotone A.theta),
      Martingale (fun r => stoppedValue A.M (A.theta r)) (stoppedFiltration hθ hmono) (boltzmann p)

/-! ## The cutoff

In the next four statements `A c` is a peeling by layers frozen below level `c`, for each `c`, and
`(A c).final T` is `𝖢𝗎𝗍(T, c)`. The edges that the rule leaves free may be chosen in a different way
for each `c`. This includes the case of a single peeling by layers whose choices are restricted, for
each `c`, to the cycles of perimeter at least `c`. -/

/-- **Lemma 14.** As `ε → 0`, uniformly in `p ≥ 1`, `p^{-3} 𝔼^{(p)}[∑ f(|𝖢_i^{<εp}|)] → 0`, with
`𝖢_i^{<εp}` the cycles of `𝖢𝗎𝗍(T, εp)`. -/
def Lemma14 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), (∫⁻ T,
        ENNReal.ofReal (((A (ε * p)).final T).holes.map fun c => cycleWeight c.length).sum
          ∂boltzmann p) / (p : ℝ≥0∞) ^ 3)
      (𝓝[>] 0) (𝓝 0)

/-- **Proposition 15.** For every `δ > 0`, as `ε → 0`, uniformly in `p ≥ 1`, the probability that
`sup_r p^{-3} ∑ ℓ³ > δ` tends to `0`, where the sum is over the perimeters `ℓ` of the lost cycles at
height `r` for the cutoff level `εp`. -/
def Proposition15 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal δ <
        ⨆ r, (∑' c : T.lostCycles ((A (ε * p)).final T) r, ((c : Set T.Dart).ncard : ℝ≥0∞) ^ 3) /
          (p : ℝ≥0∞) ^ 3})
      (𝓝[>] 0) (𝓝 0)

/-- **Proposition 16.** For every `δ > 0`, as `ε → 0`, uniformly in `p ≥ 1`, the probability that
`p^{-2} sup_i |𝖳_i^{<εp}| > δ` tends to `0`, where `|𝖳_i^{<εp}|` is the number of inner vertices of
the triangulation that fills the `i`-th hole of `𝖢𝗎𝗍(T, εp)`. -/
def Proposition16 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal δ <
        ⨆ c ∈ ((A (ε * p)).final T).holes, (T.volumeInside c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 2})
      (𝓝[>] 0) (𝓝 0)

/-- **Theorem 2.** For every `δ > 0`, as `ε → 0`, uniformly in `p ≥ 1`, the probability that the
Hausdorff distance between `T` and `𝖢𝗎𝗍(T, εp)` is at least `δ √p` tends to `0`. -/
def Theorem2 : Prop :=
  ∀ A : ℝ → PeelingAlgorithm, (∀ c, (A c).IsLayersFrozenBelow c) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p {T | ENNReal.ofReal (δ * √p) ≤
        (T.hausdorffDist univ ((A (ε * p)).final T).vertices : ℝ≥0∞)})
      (𝓝[>] 0) (𝓝 0)

end PlanarMapsGrowthFragmentations
