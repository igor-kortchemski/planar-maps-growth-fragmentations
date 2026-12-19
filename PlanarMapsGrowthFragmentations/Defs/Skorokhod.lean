/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Cadlag

/-!
# Convergence in distribution for the Skorokhod `J₁` topology

Paths are functions `ℝ≥0 → E` with `E` a metric space; `IsCadlag` is Mathlib's predicate. The
spaces `E` used are `ℝ`, `F → ℝ` with `F` a finite set (maximum distance), and the space `ℓ³↓`
of nonincreasing cube-summable sequences, defined at the end of the file.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

/-- `J₁` convergence on `[0, ∞)`: there are increasing bijections `c n` of `[0, ∞)` with
`c n → id` uniformly and `f n ∘ c n → g` uniformly on every `[0, T]`. For `E = F → ℝ` this is
joint convergence: the same time changes `c n` serve for all coordinates. -/
def J1Tendsto {E : Type*} [PseudoMetricSpace E] (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) : Prop :=
  ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
    ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T)

/-- `Φ` is continuous on `D(ℝ₊, E) × M`, with `J₁` on the first factor. Only its values at càdlàg
paths matter. The topology is metrizable when `M` is, so sequences suffice. -/
def J1Continuous {E M : Type*} [PseudoMetricSpace E] [TopologicalSpace M]
    (Φ : (ℝ≥0 → E) × M → ℝ) : Prop :=
  ∀ (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (x : ℕ → M) (y : M), (∀ n, IsCadlag (f n)) → IsCadlag g →
    J1Tendsto f g → Tendsto x atTop (𝓝 y) → Tendsto (fun n => Φ (f n, x n)) atTop (𝓝 (Φ (g, y)))

section Law

variable {E M ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace M]
  [MeasurableSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
  [MeasurableSpace Ω']

/-- Joint convergence in distribution, along the filter `l`, of random càdlàg paths `Y n`, for
`J₁`, and of random elements `S n` of `M`:
* for every `t`, `Y n (t)` and `S n` are measurable up to null sets, and so are the limits;
* all paths are almost surely càdlàg;
* `E[Φ(Y n, S n)] → E[Φ(Z, R)]` for every bounded continuous `Φ`.

Asking `Φ` to be measurable (for the evaluations of the path and the Borel sets of `M`) makes the
expectations meaningful and excludes nothing when `E` and `M` are separable and metrizable with
their Borel sets, as below: these maps then generate the Borel sets of `D(ℝ₊, E) × M`. -/
def TendstoInLawJoint (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (S : ∀ n, Ω n → M) (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) (R : Ω' → M) : Prop :=
  (∀ n, (∀ t, AEMeasurable (fun ω => Y n ω t) (μ n)) ∧ AEMeasurable (S n) (μ n)) ∧
    ((∀ t, AEMeasurable (fun ω => Z ω t) ν) ∧ AEMeasurable R ν) ∧
    (∀ n, ∀ᵐ ω ∂μ n, IsCadlag (Y n ω)) ∧ (∀ᵐ ω ∂ν, IsCadlag (Z ω)) ∧
    ∀ Φ : (ℝ≥0 → E) × M → ℝ, Measurable Φ → (∃ C, ∀ z, |Φ z| ≤ C) → J1Continuous Φ →
      Tendsto (fun n => ∫ ω, Φ (Y n ω, S n ω) ∂μ n) l (𝓝 (∫ ω, Φ (Z ω, R ω) ∂ν))

/-- Convergence in distribution of random càdlàg paths with values in `E`, for `J₁`. -/
def TendstoInLaw (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) : Prop :=
  TendstoInLawJoint l μ Y (fun _ _ => ()) ν Z fun _ => ()

/-- The convergence `(d)` for families of real paths indexed by a countable set `J`: for every
finite `F ⊆ J`, the paths `t ↦ (Y n (j, t))_{j ∈ F}` converge in distribution in `D(ℝ₊, ℝ^F)`, with
one time change for all coordinates, jointly with the marks `(S n (j))_{j ∈ F}`. -/
def TendstoInLawFamily {J : Type*} (l : Filter ι) (μ : ∀ n, Measure (Ω n))
    (Y : ∀ n, Ω n → J → ℝ≥0 → ℝ) (S : ∀ n, Ω n → J → M) (ν : Measure Ω')
    (Z : Ω' → J → ℝ≥0 → ℝ) (R : Ω' → J → M) : Prop :=
  ∀ F : Finset J, TendstoInLawJoint l μ (fun n ω t (j : F) => Y n ω j t)
    (fun n ω (j : F) => S n ω j) ν (fun ω t (j : F) => Z ω j t) fun ω (j : F) => R ω j

end Law

/-! ## The space `ℓ³↓` and the ranking of a family -/

instance fact_one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- `ℓ³↓`: the sequences `x₀ ≥ x₁ ≥ ⋯ ≥ 0` with `∑ xᵢ³ < ∞`, with the distance
`(∑ |xᵢ - yᵢ|³)^{1/3}` and its Borel sets. -/
def Ell3Dec : Type :=
  {x : lp (fun _ : ℕ => ℝ) 3 // Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ (x : ℕ → ℝ) i}

namespace Ell3Dec

noncomputable instance : MetricSpace Ell3Dec := inferInstanceAs (MetricSpace (Subtype _))
noncomputable instance : MeasurableSpace Ell3Dec := borel _
instance : BorelSpace Ell3Dec := ⟨rfl⟩
noncomputable instance : FunLike Ell3Dec ℕ ℝ where
  coe x := x.1
  coe_injective _ _ h := Subtype.ext (lp.ext h)
noncomputable instance : Zero Ell3Dec := ⟨⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩

end Ell3Dec

/-- The family `(x_j)` of nonnegative reals ranked in nonincreasing order, with repetitions and
completed by zeros: the only `y` in `ℓ³↓` that has, for every `a > 0`, as many terms greater than
`a` as the family. There is one if and only if `∑ x_j³ < ∞`; otherwise the value is `0`. -/
noncomputable def ranked {J : Type*} (x : J → ℝ) : Ell3Dec :=
  open Classical in
  if h : ∃ y : Ell3Dec, ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard
  then h.choose else 0

end PlanarMapsGrowthFragmentations
