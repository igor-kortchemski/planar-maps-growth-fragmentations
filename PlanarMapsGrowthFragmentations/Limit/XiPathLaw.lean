/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import PlanarMapsGrowthFragmentations.Proofs.XiCharacteristicFunction

/-!
# Uniqueness of the law of the driving paths
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem reconstruction_map {s : Finset ℝ≥0} {k : ℕ}
    {v : Fin (k + 1) → ℝ≥0} {idx : s → Fin (k + 1)}
    (hξ : IsXi ξ μ) (hv : Monotone v) (hv0 : v 0 = 0)
    (hend : ∀ q : s, v (idx q) = q.val) :
    μ.map (fun ω (q : s) => ξ ω q) =
      (Measure.pi fun i : Fin k =>
        μ.map (fun ω => ξ ω (v i.succ) - ξ ω (v i.castSucc))).map
        (fun x q => ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩) := by
  let recon (x : Fin k → ℝ) (q : s) :=
    ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩
  have hrec : Measurable recon := Measurable.of_eval fun _ => by
    dsimp only [recon]
    fun_prop
  let inc (ω : Ω) (i : Fin k) := ξ ω (v i.succ) - ξ ω (v i.castSucc)
  have hinc (i : Fin k) : Measurable (fun ω => inc ω i) :=
    (hξ.measurable _).sub (hξ.measurable _)
  have hae : (fun ω (q : s) => ξ ω q) =ᵐ[μ] recon ∘ inc := by
    filter_upwards [hξ.zero] with ω hω
    funext q
    let g (j : ℕ) := ξ ω (v ⟨min j k, by omega⟩)
    have hg (j : ℕ) (hj : j ≤ k) : g j = ξ ω (v ⟨j, by omega⟩) :=
      congrArg (fun i => ξ ω (v i)) (Fin.ext (min_eq_left hj))
    have hi : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
    have hsum : recon (inc ω) q = ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg (j.val + 1) (by omega), hg j.val (by omega)]
      rfl
    change ξ ω q = recon (inc ω) q
    have hg0 : g 0 = ξ ω (v 0) := hg 0 (Nat.zero_le k)
    rw [hsum, Finset.sum_range_sub, hg _ hi, hg0, hend q, hv0, hω, sub_zero]
  rw [Measure.map_congr hae, ← Measure.map_map hrec (Measurable.of_eval hinc)]
  exact congrArg (fun m => m.map recon)
    ((hξ.indep k v hv).map_fun_eq_pi_map (fun i => (hinc i).aemeasurable))

/-- The joint law at finitely many times is determined by the increment laws and the zero start. -/
theorem finiteDimensionalLaw_eq (hξ : IsXi ξ μ) (hξ' : IsXi ξ' μ')
    (s : Finset ℝ≥0) :
    μ.map (fun ω (q : s) => ξ ω q) = μ'.map (fun ω (q : s) => ξ' ω q) := by
  classical
  let r := insert (0 : ℝ≥0) s
  let k := r.card - 1
  have hr : 0 < r.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hk : r.card = k + 1 := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
  let v : Fin (k + 1) → ℝ≥0 := fun i => (e i).val
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = 0 := by
    let iz : r := ⟨0, Finset.mem_insert_self _ _⟩
    have hmin := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = 0 := congrArg Subtype.val (e.apply_symm_apply iz)
    rw [he] at hmin
    exact le_antisymm hmin zero_le
  let idx (q : s) : Fin (k + 1) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
  have hend (q : s) : v (idx q) = q.val := congrArg Subtype.val (e.apply_symm_apply _)
  refine (reconstruction_map hξ hv hv0 hend).trans
    (Eq.trans ?_ (reconstruction_map hξ' hv hv0 hend).symm)
  congr 1
  apply congrArg Measure.pi
  funext i
  exact incrementLaw_eq hξ hξ' (hv (Fin.castSucc_le_succ i))

/-- The law of a driver on the path space with the evaluation σ-algebra is unique. -/
theorem pathLaw_eq (hξ : IsXi ξ μ) (hξ' : IsXi ξ' μ') : μ.map ξ = μ'.map ξ' := by
  have hm := measurable_pi_iff.mpr hξ.measurable
  have hm' := measurable_pi_iff.mpr hξ'.measurable
  let P (s : Finset ℝ≥0) := μ.map (fun ω (q : s) => ξ ω q)
  have (s : Finset ℝ≥0) : IsProbabilityMeasure (P s) := by
    dsimp [P]
    infer_instance
  have hp : IsProjectiveLimit (μ.map ξ) P := by
    intro s
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm]
    rfl
  have hp' : IsProjectiveLimit (μ'.map ξ') P := by
    intro s
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm']
    exact (finiteDimensionalLaw_eq hξ hξ' s).symm
  exact hp.unique hp'

end PlanarMapsGrowthFragmentations.Xi
