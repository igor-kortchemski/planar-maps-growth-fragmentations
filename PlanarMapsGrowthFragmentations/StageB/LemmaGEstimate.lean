/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGLargeFilling
public import PlanarMapsGrowthFragmentations.StageB.LemmaGCases

/-!
# The root-ball estimate for uniform triangulations in the monogon representation
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingAlgorithm MartingaleNode

private theorem rootSmallBall_cover (A : PeelingAlgorithm) (hA : A.IsLayers) (r m : ℕ) (L : ℝ)
    (R s : ℕ) : rootSmallBall R s ⊆
      (rootSmallBall R s ∩ layerCase A r m L) ∪ (rootSmallBall R s ∩ meanBarrierCase A r m L) ∪
        (rootSmallBall R s ∩ largeHoleCase A r m L) := by
  intro T hbad
  obtain ⟨k, hk, _, hlarge | ⟨hsmall, hlayer | hmean⟩⟩ := stoppingLine_cases hA T r m L
  · exact Or.inr ⟨hbad, k, hk, hlarge⟩
  · exact Or.inl (Or.inl ⟨hbad, k, hk, hsmall k le_rfl, hlayer⟩)
  · exact Or.inl (Or.inr ⟨hbad, k, hk, hmean, hsmall k le_rfl⟩)

private theorem inverse_volume_mass : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (boltzmann 1 (exactMonogonVolume (n - 1)))⁻¹ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := volumeProbability_lower
  let b := c * cycleWeight 1
  have hb : 0 < b := mul_pos hc (cycleWeight_pos le_rfl)
  refine ⟨b⁻¹, by positivity, fun n hn => ?_⟩
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn' : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hlow : b * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ volumeProbability (n - 1) 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hb.le).trans (h (n - 1) 1 le_rfl (by norm_num; omega))
    refine Real.rpow_le_rpow_of_nonpos hn' ?_ (by norm_num)
    exact_mod_cast Nat.sub_le n 1
  have hpos : 0 < b * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
  rw [show boltzmann 1 (exactMonogonVolume (n - 1)) =
    ENNReal.ofReal (volumeProbability (n - 1) 1) from boltzmann_volume_eq (n - 1) 1 le_rfl]
  refine (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hlow)).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hpos, mul_inv, Real.rpow_neg hn₀.le, inv_inv]

private theorem large_uniform_bound {A : PeelingAlgorithm} (hA : A.IsLayers)
    {r R s n m : ℕ} (hr : r ≤ R) (hm : 1 ≤ m) (hn : 2 ≤ n) {L b : ℝ}
    (E : LemmaF.ReservoirExploration m 0 (R - r) s b) {F J B : ℝ}
    (_hnon : 0 ≤ F) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hLocal : ∀ a, boltzmann m (E.failure ∩ Lemma24.exactVolume a m) ≤ ENNReal.ofReal F)
    (hLarge : boltzmann 1 (largeHoleCase A r m L) ≤ ENNReal.ofReal J)
    (hInv : (boltzmann 1 (exactMonogonVolume (n - 1)))⁻¹ ≤
      ENNReal.ofReal (B * (n : ℝ) ^ (5 / 2 : ℝ))) :
    uniformLaw (n - 1) 1 (rootSmallBall R s ∩ largeHoleCase A r m L) ≤
      ENNReal.ofReal (B * (n : ℝ) ^ (5 / 2 : ℝ) * (J * F)) := by
  have hmeas : MeasurableSet (exactMonogonVolume (n - 1)) :=
    measurableSet_finite_perimeter_innerVertices (n - 1) 1
  rw [← cond_exactMonogon_eq_uniformLaw (by omega : 1 ≤ n - 1),
    ProbabilityTheory.cond_apply hmeas, Set.inter_comm]
  calc
    _ ≤ ENNReal.ofReal (B * (n : ℝ) ^ (5 / 2 : ℝ)) *
        (ENNReal.ofReal J * ENNReal.ofReal F) := by
      refine mul_le_mul' hInv ?_
      exact (largeHole_badBall_exact_le hA hr hm E hLocal).trans (mul_le_mul' hLarge le_rfl)
    _ = _ := by rw [← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_mul (by positivity)]

private theorem sqrt_ratio {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    R / √(R * s) = (R / s) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div hR.le, Real.sqrt_mul hR.le]
  calc
    _ = (√R * √R) / (√R * √s) := by rw [Real.mul_self_sqrt hR.le]
    _ = _ := by field_simp [Real.sqrt_ne_zero'.mpr hR, Real.sqrt_ne_zero'.mpr hs]

/-- The layer and mean barriers and the reservoir estimate give the uniform root-ball tail. -/
theorem rootBallEstimate (hE1 : E1) (hE2 : E2) (hF : F) : RootBallEstimate := by
  obtain ⟨A, hA⟩ := layersExist 0
  obtain ⟨μ, hμ⟩ := uiptExists 1 le_rfl
  obtain ⟨γ, K₁, hγ, hK₁, htransfer⟩ := two_smallPerimeter_cases_le hE1
  obtain ⟨a, ha, hlayer⟩ := layerCase_uipt_le
  obtain ⟨c, K₂, hc, hK₂, hmean⟩ := meanBarrierCase_le hE2
  obtain ⟨K₃, hK₃, hlarge⟩ := largeHoleCase_boltzmann_le
  obtain ⟨B, hB, hInv⟩ := inverse_volume_mass
  obtain ⟨C_F, b, hCF, hb, hF⟩ := hF
  obtain ⟨B_F, hBF, hreservoir⟩ := reservoir_failure_exact_le hb
  let C₀ := max (max 4 (2 * C_F)) (max (24 / γ) (4 * K₂ / γ))
  have hC4 : 4 ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hCF' : 2 * C_F ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hCγ : 24 / γ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : 4 * K₂ / γ ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀, by linarith, fun D hD => ?_⟩
  obtain ⟨J, hJ, htrial⟩ := hF (D + 7) (by linarith)
  let C₁ := 2 * K₁
  let C₂ := K₁ * K₂
  let C₃ := B * K₃ * B_F * J * (2 : ℝ) ^ (D + 7)
  obtain ⟨K, hK, hterms⟩ := three_case_terms (c₁ := a / 4) (c₂ := c * γ / 4)
    (by positivity) (by positivity) (B₁ := C₁) (B₂ := C₂) (B₃ := C₃)
    (by dsimp [C₁]; positivity) (by dsimp [C₂]; positivity) (by dsimp [C₃]; positivity) D
  refine ⟨K, hK, fun n R s hn hs hscale hvol => ?_⟩
  let r := R / 2
  let m := R * s
  let L : ℝ := γ * ((n - 1 : ℕ) : ℝ) / 2
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast hs
  have hR4 : 4 ≤ R := by
    have h₁ := (mul_le_mul_of_nonneg_right hC4 hs₀.le).trans hscale
    exact_mod_cast (show (4 : ℝ) ≤ R by linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs])
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr : r ≤ R := by dsimp [r]; omega
  have hrs : s ≤ R := by
    have h₁ := (mul_le_mul_of_nonneg_right hC4 hs₀.le).trans hscale
    exact_mod_cast (show (s : ℝ) ≤ R by linarith)
  have hm : 1 ≤ m := Nat.mul_pos (by omega : 0 < R) hs
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmCast : (m : ℝ) = (R : ℝ) * s := Nat.cast_mul _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsep : 2 * s ≤ R := by
    have h₁ := (mul_le_mul_of_nonneg_right hC4 hs₀.le).trans hscale
    exact_mod_cast (show (2 : ℝ) * (s : ℝ) ≤ R by linarith)
  have hhalf : R ≤ 2 * (R - r) := by dsimp [r]; omega
  have hquarter : R ≤ 4 * r := by dsimp [r]; omega
  have hn₂ : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  have hbudget (x : ℝ) (hx : x ≤ C₀) : x * (m : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsR : (s : ℝ) ≤ R := by exact_mod_cast hrs
    have hh := (mul_le_mul_of_nonneg_right hx hs₀.le).trans hscale
    have h₂ : x * (s : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      have hh' := mul_le_mul_of_nonneg_right hh hs₀.le
      nlinarith [mul_le_mul_of_nonneg_left hsR hR₀.le]
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (R : ℝ))
    rw [hmCast]
    exact (show x * ((R : ℝ) * s) ^ 2 ≤ (R : ℝ) ^ 4 by nlinarith).trans (by exact_mod_cast hvol)
  have hbudgetγ : L + 6 * (m : ℝ) ^ 2 ≤ γ * ((n - 1 : ℕ) : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (hbudget _ hCγ) hγ.le
    have h₁ : γ * (24 / γ * (m : ℝ) ^ 2) = 24 * (m : ℝ) ^ 2 := by field_simp
    rw [h₁] at hh
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left hn₂ hγ.le, sq_nonneg (m : ℝ)]
  have hbudgetK : K₂ * (m : ℝ) ^ 2 ≤ L := by
    have hh := mul_le_mul_of_nonneg_left (hbudget _ hCK) hγ.le
    have h₁ : γ * (4 * K₂ / γ * (m : ℝ) ^ 2) = 4 * K₂ * (m : ℝ) ^ 2 := by field_simp
    rw [h₁] at hh
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left hn₂ hγ.le]
  obtain ⟨ht₁, ht₂⟩ := htransfer A hA μ hμ r R s n m L (by omega) hr hs hsep hvol hm hL hbudgetγ
  have hsR : (s : ℝ) ≤ R := by exact_mod_cast hrs
  have hrad₁ : a / 4 * ((R : ℝ) / s) ^ (1 / 2 : ℝ) ≤ a / √(m : ℝ) * r := by
    rw [← sqrt_ratio hR₀ hs₀, ← hmCast]
    have h : (R : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hquarter
    calc
      _ = (a / √(m : ℝ)) * ((R : ℝ) / 4) := by ring
      _ ≤ _ := by gcongr; linarith
  have he₁ : uniformLaw (n - 1) 1 (rootSmallBall R s ∩ layerCase A r m L) ≤
      ENNReal.ofReal (C₁ * Real.exp (-(a / 4) * ((R : ℝ) / s) ^ (1 / 2 : ℝ))) := by
    refine ht₁.trans ((mul_le_mul' le_rfl (hlayer A hA μ hμ r m hm L)).trans ?_)
    rw [← ENNReal.ofReal_mul hK₁.le]
    apply ENNReal.ofReal_le_ofReal
    unfold C₁
    rw [← mul_assoc, mul_comm K₁ 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg hrad₁
  have hrad₂ : c * γ / 4 * ((R : ℝ) / s) ^ 2 ≤ c * L / (m : ℝ) ^ 2 := by
    have hRvol : (R : ℝ) ^ 4 ≤ n := by exact_mod_cast hvol
    have h₁ : c * γ / 4 * ((R : ℝ) / s) ^ 2 =
        (c * γ / 4 * (R : ℝ) ^ 4) / (m : ℝ) ^ 2 := by rw [hmCast]; field_simp
    rw [h₁]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp [L]
    have hcg : 0 ≤ c * γ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hRvol.trans hn₂) hcg]
  have he₂ : uniformLaw (n - 1) 1 (rootSmallBall R s ∩ meanBarrierCase A r m L) ≤
      ENNReal.ofReal (C₂ * Real.exp (-(c * γ / 4) * ((R : ℝ) / s) ^ (2 : ℝ))) := by
    refine ht₂.trans ((mul_le_mul' le_rfl (hmean A hA μ hμ r m L hm hbudgetK)).trans ?_)
    rw [← ENNReal.ofReal_mul hK₁.le]
    apply ENNReal.ofReal_le_ofReal
    unfold C₂
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hpow : ((R : ℝ) / s) ^ (2 : ℝ) = ((R : ℝ) / s) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [hpow]
    simpa only [neg_mul, neg_div] using neg_le_neg hrad₂
  have hroom : 1 ≤ R - r := by omega
  have hroom₀ : 0 < ((R - r : ℕ) : ℝ) := by exact_mod_cast hroom
  have hroom₂ : (R : ℝ) ≤ 2 * ((R - r : ℕ) : ℝ) := by exact_mod_cast hhalf
  have hFscale : C_F * (s : ℝ) ≤ ((R - r : ℕ) : ℝ) := by
    have h₁ := (mul_le_mul_of_nonneg_right hCF' hs₀.le).trans hscale
    linarith
  have hFperim : (R - r) * s ≤ m := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  obtain ⟨E, hE⟩ := htrial (R - r) s m hroom hs hFscale hFperim ⟨0, hm⟩
  have hratio : (s : ℝ) / ((R - r : ℕ) : ℝ) ≤ 2 * ((s : ℝ) / R) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hroom₀ hR₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroom₂ hs₀.le]
  have hpower : ((s : ℝ) / ((R - r : ℕ) : ℝ)) ^ (D + 7) ≤
      (2 : ℝ) ^ (D + 7) * ((s : ℝ) / R) ^ (D + 7) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hratio (by linarith)
  let F₀ := (J * B_F * (2 : ℝ) ^ (D + 7)) * (((s : ℝ) / R) ^ (D + 7)) / (s : ℝ) ^ 4
  have hlocal (k : ℕ) : boltzmann m (E.failure ∩ Lemma24.exactVolume k m) ≤ ENNReal.ofReal F₀ := by
    refine (hreservoir hs hm E k).trans ?_
    refine (mul_le_mul' hE le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold F₀
    calc
      _ ≤ J * ((2 : ℝ) ^ (D + 7) * ((s : ℝ) / R) ^ (D + 7)) * (B_F / (s : ℝ) ^ 4) := by gcongr
      _ = _ := by ring
  have he₃ : uniformLaw (n - 1) 1 (rootSmallBall R s ∩ largeHoleCase A r m L) ≤
      ENNReal.ofReal (C₃ * ((n : ℝ) ^ (5 / 2 : ℝ) * ((s : ℝ) / R) ^ (D + 7) /
        ((m : ℝ) ^ 3 * (s : ℝ) ^ 4))) := by
    refine (large_uniform_bound hA hr hm (by omega) E (by dsimp [F₀]; positivity)
      (by positivity : 0 ≤ K₃ / (m : ℝ) ^ 3) hB.le hlocal (hlarge A hA r m hm L)
      (hInv n (by omega))).trans_eq ?_
    congr 1
    dsimp [C₃, F₀]
    ring
  refine (measure_mono (rootSmallBall_cover A hA r m L R s)).trans ?_
  refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add he₁ he₂)) he₃)).trans ?_
  rw [← ENNReal.ofReal_add (by dsimp [C₁]; positivity) (by dsimp [C₂]; positivity),
    ← ENNReal.ofReal_add (by dsimp [C₁, C₂]; positivity) (by dsimp [C₃]; positivity)]
  exact ENNReal.ofReal_le_ofReal (hterms n R s m hn₀ hs₀ hsR (by rw [hmCast]))

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
