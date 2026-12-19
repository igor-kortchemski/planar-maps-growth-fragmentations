/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutScaling
public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalCells

/-!
# Measurable relabeling of a root's post-cut forest
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellCanonical CellLaw.Measurable LampertiPath LampertiRestart

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

/-- The size at the cut raised to the Lamperti time exponent. -/
theorem sizeFactor_rpow (y : ℝ≥0 → ℝ) (s : ℝ≥0) :
    sizeFactor y s ^ γ = timeFactor γ y s := by
  apply NNReal.eq
  change Real.exp (y s) ^ γ = Real.exp (γ * y s)
  rw [← Real.exp_mul, mul_comm]

private theorem measurable_rootTimes (hc : 0 < c) (j : ℕ) :
    Measurable fun p : DLoc => (jumpTime (unitCell R c p) j).toNNReal := by
  apply Measurable.ennreal_toNNReal
  apply CellLaw.Time.measurable_jumpTime (fun p => (unitCell_regular R hc p).2.1)
  · intro t
    have hm : Measurable (fun (p : DLoc) (_ : Ulam) => p) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    exact (measurable_cell_apply R hc [] t).comp hm
  · intro p
    obtain ⟨T, -, -, hT, -⟩ := (unitCell_regular R hc p).2.2.2.1
    exact ⟨T, hT⟩

/-- A rank matched on regular versions of the root and its shifted path. -/
noncomputable def canonicalCutRank (c s : ℝ≥0) (p : DLoc) (j : ℕ) : ℕ :=
  matchingRank (fun i => (jumpTime (unitCell R c p) i).toNNReal)
    (rootCutTime γ c (R.path p).1 s + timeFactor γ (R.path p).1 s *
      (jumpTime (unitCell R c (DLoc.shift s p)) j).toNNReal)

private theorem measurable_canonicalCutRank (hc : 0 < c) (s : ℝ≥0) (j : ℕ) :
    Measurable fun p => canonicalCutRank R c s p j := by
  apply measurable_matchingRank (measurable_rootTimes R hc)
  apply Measurable.add
  · unfold rootCutTime elapsedTime
    apply Measurable.div_const
    apply Measurable.ennreal_toNNReal
    exact (CellMeasurable.measurable_clock (γ := γ) (fun p => (R.path p).2)
      (fun t => (DLoc.measurable_eval t).comp R.measurable_path)).comp
      (measurable_id.prodMk measurable_const)
  · apply Measurable.mul
    · unfold timeFactor
      exact (Real.measurable_exp.comp (measurable_const.mul
        ((DLoc.measurable_eval s).comp R.measurable_path))).subtype_mk
    · exact (measurable_rootTimes R hc j).comp
        (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id))

/-- The canonical rank matching on paths where both regular versions agree with the
original and restarted root. -/
theorem canonicalCutRank_spec (hc : 0 < c) (s : ℝ≥0) {p : DLoc}
    (hp : R.path p = p) (hps : R.path (DLoc.shift s p) = DLoc.shift s p) :
    let f := unitCell R c p
    let g := unitCell R c (DLoc.shift s p)
    let a := rootCutTime γ c p.1 s
    let r := canonicalCutRank R c s p
    Injective r ∧ range r = {i | a < (jumpTime f i).toNNReal} ∧
      ∀ j, (jumpTime f (r j)).toNNReal =
        a + timeFactor γ p.1 s * (jumpTime g j).toNNReal ∧
        jumpSize f (r j) = sizeFactor p.1 s * jumpSize g j := by
  dsimp only
  let f := unitCell R c p
  let g := unitCell R c (DLoc.shift s p)
  have hf := unitCell_regular R hc p
  have hg := unitCell_regular R hc (DLoc.shift s p)
  obtain ⟨_, -, -, hfabs, -⟩ := hf.2.2.2.1
  obtain ⟨_, -, -, hgabs, -⟩ := hg.2.2.2.1
  have hdrop (t : ℝ≥0) (ht : 0 < t) :
      drop f (rootCutTime γ c p.1 s + timeFactor γ p.1 s * t) =
        sizeFactor p.1 s * drop g t := by
    have hdecay := (R.regular p).decay []
    rw [hp] at hdecay
    dsimp only [f, g, unitCell, drivers]
    rw [hp, hps]
    exact drop_cell_nil_elapsed_add p.2 hdecay hc s ht
  have hr : canonicalCutRank R c s p =
      fun j => matchingRank (fun i => (jumpTime f i).toNNReal)
        (rootCutTime γ c p.1 s + timeFactor γ p.1 s * (jumpTime g j).toNNReal) := by
    funext j
    unfold canonicalCutRank
    rw [hp]
  rw [hr]
  exact matchingRank_postCut (Real.exp_pos _) (Real.exp_pos _) hf.2.1 hg.2.1
    hfabs hgabs hf.2.2.2.2.2 hg.2.2.2.2.2 hdrop

/-- Use the rank matching when it is injective, with the identity as its extension on
exceptional paths. -/
noncomputable def canonicalCutEmbedding (c s : ℝ≥0) (p : DLoc) : ℕ ↪ ℕ :=
  open Classical in
  if h : Injective (canonicalCutRank R c s p) then ⟨canonicalCutRank R c s p, h⟩
  else Function.Embedding.refl ℕ

private theorem measurable_canonicalCutEmbedding (hc : 0 < c) (s : ℝ≥0) (j : ℕ) :
    Measurable fun p => canonicalCutEmbedding R c s p j := by
  classical
  have hset : MeasurableSet {p | Injective (canonicalCutRank R c s p)} := by
    change MeasurableSet {p | ∀ m n, canonicalCutRank R c s p m = canonicalCutRank R c s p n →
      m = n}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
    by_cases h : m = n
    · simp [h]
    · simp only [h, imp_false]
      exact (measurableSet_eq_fun (measurable_canonicalCutRank R hc s m)
        (measurable_canonicalCutRank R hc s n)).compl
  have hm : Measurable fun p : DLoc => if Injective (canonicalCutRank R c s p) then
      canonicalCutRank R c s p j else j := (measurable_canonicalCutRank R hc s j).ite hset
    (measurable_const : Measurable fun _ : DLoc => j)
  convert hm using 1
  ext p
  by_cases h : Injective (canonicalCutRank R c s p) <;> simp [canonicalCutEmbedding, h]

/-- Joint evaluation of a non-root tuple after applying the measurable rank injection. -/
theorem measurable_canonicalRerank {E : Type*} [MeasurableSpace E]
    (hc : 0 < c) (s : ℝ≥0) :
    Measurable fun p : DLoc × (NonRoot → E) =>
      fun u => p.2 (relabelNonRoot (canonicalCutEmbedding R c s p.1) u) := by
  apply measurable_pi_iff.mpr
  intro u
  obtain ⟨v, j, hv⟩ : ∃ v j, u.1 = v ++ [j] := by
    revert u
    intro ⟨u, hu⟩
    induction u using List.reverseRecOn with
    | nil => exact (hu rfl).elim
    | append_singleton v j _ => exact ⟨v, j, rfl⟩
  let q (j : ℕ) : NonRoot := ⟨v ++ [j], by simp⟩
  let r (p : DLoc × (NonRoot → E)) := canonicalCutEmbedding R c s p.1 j
  have hr : Measurable r := (measurable_canonicalCutEmbedding R hc s j).comp measurable_fst
  have he (p : DLoc × (NonRoot → E)) :
      relabelNonRoot (canonicalCutEmbedding R c s p.1) u = q (r p) := by
    apply Subtype.ext
    change relabelWord (canonicalCutEmbedding R c s p.1) u.1 = v ++ [r p]
    rw [hv, relabelWord_append_singleton]
  simp only [he]
  intro A hA
  have hpre : (fun p : DLoc × (NonRoot → E) => p.2 (q (r p))) ⁻¹' A =
      ⋃ i, (r ⁻¹' {i}) ∩ ((fun p : DLoc × (NonRoot → E) => p.2 (q i)) ⁻¹' A) := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hp => ⟨r p, rfl, hp⟩, by rintro ⟨i, rfl, hi⟩; exact hi⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i => (hr (measurableSet_singleton i)).inter
    (((measurable_pi_apply (q i)).comp measurable_snd) hA)

end PlanarMapsGrowthFragmentations.TailAtomless
