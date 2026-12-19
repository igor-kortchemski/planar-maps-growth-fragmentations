/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import PlanarMapsGrowthFragmentations.Defs.Layers

/-!
# Statements on scaling limits

Each statement is a proposition. `boltzmann p` is the law `ℙ^{(p)}`, and `A` is any peeling by
layers. Heights and numbers of steps are integers: a rescaled path is `t ↦ Y ⌊a_p t⌋`. The limits
are functions of independent processes with the law of `ξ`, on any probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

universe u v

namespace PlanarMapsGrowthFragmentations

/-! ## The locally largest cycle -/

/-- The first time `t` at which `f t ≤ a`, where `c t` is the time `t` in `[0, ∞]`; `∞` if there is
none. -/
noncomputable def entrance {ι : Type*} (a : ℝ) (f : ι → ℝ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (t : ι) (_ : f t ≤ a), c t

/-- `L` is, under `μ`, a Markov chain started from `p` with the transition probabilities `𝐛` of the
perimeters of the locally largest cycles. -/
def IsLargestCycleChain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (L : Ω → ℕ → ℕ) : Prop :=
  (∀ n, Measurable fun ω => L ω n) ∧ ∀ (n : ℕ) (x : ℕ → ℕ), x 0 = p →
    μ {ω | ∀ i ≤ n, L ω i = x i} = ENNReal.ofReal (∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)))

/-- **Proposition 9.** For each `p ≥ 1` let `L̃^{(p)}` be a Markov chain started from `p` with
transition probabilities `𝐛`. Then `t ↦ p^{-1} L̃^{(p)}(⌊p^{3/2} t⌋)` converges in distribution
to `t ↦ X̃(2 𝗍_△ t)`. -/
def Proposition9 : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (L : ∀ p, Ω p → ℕ → ℕ),
    (∀ p, IsLargestCycleChain (P p) p (L p)) →
  ∀ (Ω' : Type v) [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
    (ξ : Ω' → ℝ≥0 → ℝ), IsXi ξ μ →
    TendstoInLaw atTop P (fun p ω t => (L p ω ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) / p) μ
      fun ω t => cellXTilde (ξ ω) (2 * tTri * t)

/-- For every `p` there is a Markov chain as in Proposition 9. -/
def ExistsLargestCycleChain : Prop :=
  ∀ p : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (L : Ω → ℕ → ℕ),
    IsProbabilityMeasure μ ∧ IsLargestCycleChain μ p L

/-- **Lemma 13.** Let `σ̃_ε^{(p)}` be the first time when `L̃^{(p)} ≤ εp`, and `σ̃_ε` the first time
when `X̃(2 𝗍_△ ·) ≤ ε`. Jointly with the convergence of Proposition 9 for `L̃^{(p)}(n) = |𝒞*(n)|`
and with `p^{-3/2} σ̃_ε^{(p)} → σ̃_ε`, the process `t ↦ p^{-1/2} H(⌊p^{3/2} t⌋ ∧ σ̃_ε^{(p)})`
converges in distribution to `t ↦ 𝖺_△ ∫_0^{t ∧ σ̃_ε} ds / X̃(2 𝗍_△ s)`. -/
def Lemma13 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → ∀ ε : ℝ, 0 < ε →
    let σp (p : ℕ) (T : Triangulation) : ℝ≥0∞ :=
      entrance (ε * p) (fun n => ((A.cycle T [] n).length : ℝ)) fun n => n
    let Y (ω : Ω) (t : ℝ≥0) : ℝ := cellXTilde (ξ ω) (2 * tTri * t)
    let σ (ω : Ω) : ℝ≥0∞ := entrance ε (Y ω) fun t => t
    TendstoInLawJoint atTop boltzmann
      (fun p T t => let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
        (((A.cycle T [] n).length : ℝ) / p,
          ((A.minHeight T ⌊(min (n : ℝ≥0∞) (σp p T)).toReal⌋₊).toNat : ℝ) / √(p : ℝ)))
      (fun p T => σp p T / ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ))) μ
      (fun ω t => (Y ω t,
        (aTri : ℝ) * ∫ s in (0 : ℝ)..(min (t : ℝ≥0∞) (σ ω)).toReal, 1 / Y ω s.toNNReal)) σ

/-- **Proposition 12.** `t ↦ p^{-1} L^{(p)}(⌊√p t⌋)` converges in distribution to
`t ↦ X((2 𝗍_△ / 𝖺_△) t)`. -/
def Proposition12 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ≥0 → ℝ),
    IsXi ξ μ → TendstoInLaw atTop boltzmann
      (fun p T t => (A.relativeSize T [] ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) μ fun ω => cellXBar (ξ ω)

/-! ## The left-twigs -/

/-- The daughter of rank `j = 0, 1, …` of a marked path `w`, whose step `k` is the pair (size, size
of the daughter born at this step, `0` if there is none): the largest `m ≥ 1` such that more than
`j` daughters have size at least `m`; `0` if there is none. -/
noncomputable def rankedDaughter (w : ℕ → ℕ × ℕ) (j : ℕ) : ℕ :=
  sSup {m | 0 < m ∧ (j : ℕ∞) < {k | m ≤ (w k).2}.encard}

/-- The discrete cell system started from a cell of size `p`, with births marked. The cell `u`
follows the marked path `D u m`, where `m` is its initial size, which is the size of the
corresponding daughter of its mother. -/
noncomputable def markedCell (p : ℕ) (D : Ulam → ℕ → ℕ → ℕ × ℕ) : Ulam → ℕ → ℕ × ℕ
  | [] => D [] p
  | j :: u => D (j :: u) (rankedDaughter (markedCell p D u) j)

/-- The paths `D u`, `u ∈ 𝕌`, are independent, and for every `m` the path `D u m` is the marked
chain of the locally largest cycle started from `m`: the sizes with, at each step, the size of the
daughter. -/
structure IsMarkedDriving {Ω : Type*} [MeasurableSpace Ω] (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ)
    (μ : Measure Ω) : Prop where
  measurable : ∀ u m k, Measurable fun ω => D ω u m k
  indep : iIndepFun (fun u ω => D ω u) μ
  chain : ∀ (u : Ulam) (m n : ℕ) (x y : ℕ → ℕ), x 0 = m →
    μ {ω | (∀ i ≤ n, (D ω u m i).1 = x i) ∧ ∀ i < n, (D ω u m i).2 = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i))

/-- **Lemma 17**, with the births marked.
* Under `ℙ^{(p)}`, the perimeters of the cycles of the left-twigs, with those of the daughters, have
  the law of the discrete cell system of the marked chain of the locally largest cycle. Since
  `L̃_u` is obtained from the left-twig `u` by giving to its cycles independent exponential times of
  mean `1`, this says that `(L̃_u)` is a discrete cell system whose cell process is this chain in
  continuous time. A split with a daughter of perimeter `1` does not change the size of the mother;
  it is a birth, which the marks record.
* `(p^{-1} L̃_u(p^{3/2} ·) : u ∈ 𝕌)` converges in distribution to `(𝒳'_u : u ∈ 𝕌)`, the cell system
  which stems from `X'(t) = X̃(2 𝗍_△ t)`. -/
def Lemma17 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers →
  (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ), IsMarkedDriving D μ →
    ∀ p, 1 ≤ p → ∀ (F : Finset Ulam) (n : ℕ) (w : Ulam → ℕ → ℕ × ℕ),
      boltzmann p {T | ∀ u ∈ F, ∀ k ≤ n, ((A.cycle T u k).length, A.daughterSize T u k) = w u k} =
        μ {ω | ∀ u ∈ F, ∀ k ≤ n, markedCell p (D ω) u k = w u k}) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop
      (fun p => (boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1))
      (fun p z u t => (A.sizeAtAge z.1 u (fun k => z.2 (u, k)) ((p : ℝ) ^ (3 / 2 : ℝ) * t) : ℝ) / p)
      (fun _ _ _ => ()) μ (fun ω => cell (3 / 2) (2 * tTri) (ξ ω)) fun _ _ => ()

/-- The discrete marked driving paths exist. -/
def ExistsMarkedDriving : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ),
    IsProbabilityMeasure μ ∧ IsMarkedDriving D μ

/-- **Corollary 18.** `((p^{-1} ℒ_u(√p ·), p^{-1/2} h_u) : u ∈ 𝕌)` converges in distribution
to `((𝒳̄_u, β̄_u) : u ∈ 𝕌)`. -/
def Corollary18 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop boltzmann
      (fun p T u t => (A.relativeSize T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p)
      (fun p T u => (A.birthHeight T u : ℝ≥0∞) / ENNReal.ofReal √(p : ℝ)) μ
      (fun ω => cell (1 / 2) (2 * tTri / aTri) (ξ ω))
      fun ω => birthAge (1 / 2) (2 * tTri / aTri) (ξ ω)

/-- **Corollary 19.** `(p^{-1} L_u(√p ·) : u ∈ 𝕌)` converges in distribution to `(X̄_u : u ∈ 𝕌)`,
with `X̄_u(t) = 𝒳̄_u(t - b_u)` after the birth of `u`, and `0` before. -/
def Corollary19 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → TendstoInLawFamily atTop boltzmann
      (fun p T u t => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) (fun _ _ _ => ()) μ
      (fun ω => cellAt (1 / 2) (2 * tTri / aTri) (ξ ω)) fun _ _ => ()

/-! ## Cycles at heights -/

/-- `𝔾(ε, p)`: the left-twigs `u` such that the first cycle of each ancestor of `u`, and that
of `u`, have perimeter greater than `εp`. -/
def good (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation) : Set Ulam :=
  {u | ∀ v, v <:+ u → ε * p < (A.cycle T v 0).length}

/-- **Lemma 21.** `lim_{k → ∞} lim_{p → ∞} ℙ^{(p)}(𝔾(ε, p) ⊆ 𝕌_k) = 1`; the inner limits exist. -/
def Lemma21 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers → ∀ ε : ℝ, 0 < ε → ∃ l : ℕ → ℝ≥0∞,
    (∀ k, 1 ≤ k → Tendsto (fun p => boltzmann p {T | good A ε p T ⊆ ulamBlock k}) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 1)

/-- **Lemma 22.** `lim_{k → ∞} lim_{p → ∞} ℙ^{(p)}(sup_r ∑_{u ∉ 𝕌_k} p^{-3} L_u(r)³ > δ) = 0`; the
inner limits exist. -/
def Lemma22 : Prop :=
  ∀ A : PeelingAlgorithm, A.IsLayers → ∀ δ : ℝ, 0 < δ → ∃ l : ℕ → ℝ≥0∞,
    (∀ k, 1 ≤ k → Tendsto (fun p => boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)}) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 0)

/-- **Theorem 1.** Let `𝐋^{(p)}(r)` be the ranked sequence of the perimeters of the cycles of
`B_r(T^{(p)})`, for `r ∈ ℕ`. Then `r ↦ p^{-1} 𝐋^{(p)}(⌊√p r⌋)` converges in distribution
to `r ↦ 𝐗((2 𝗍_△ / 𝖺_△) r)`, for the Skorokhod `J₁` topology on càdlàg paths in `ℓ³↓`. The first
assertion says that the limit is well defined: almost surely, at all times, the sum of the cubes of
the sizes of the cells is finite. -/
def Theorem1 : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ 3) ∧
      TendstoInLaw atTop boltzmann
        (fun p T r => ranked fun c : T.ballCycles ⌊√(p : ℝ) * r⌋₊ => (c.1.ncard : ℝ) / p) μ
        fun ω r => growthFragmentation (1 / 2) 1 (ξ ω) (2 * tTri / aTri * r)

/-- **Corollary 27.** The largest height of a vertex of `T^{(p)}`, divided by `√p`, converges in
distribution to `𝖺_△ / (2 𝗍_△)` times the extinction time of `𝐗`, which is almost surely finite. -/
def Corollary27 : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ →
      (∀ᵐ ω ∂μ, extinctionTime (1 / 2) 1 (ξ ω) < ⊤) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun p : ℕ => ∫ T, f (((⨆ x, T.height x : ℕ) : ℝ) / √(p : ℝ)) ∂boltzmann p) atTop
          (𝓝 (∫ ω, f (aTri / (2 * tTri) * (extinctionTime (1 / 2) 1 (ξ ω)).toReal) ∂μ))

end PlanarMapsGrowthFragmentations
