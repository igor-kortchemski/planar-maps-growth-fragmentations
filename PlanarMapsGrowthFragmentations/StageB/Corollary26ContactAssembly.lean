/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Corollary26Assembly
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3NoContactMass
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Inputs
public import PlanarMapsGrowthFragmentations.Proofs.UIPTExists
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ActualContact
public import PlanarMapsGrowthFragmentations.StageB.AnnulusOpeningIso

/-!
# Reduction to the weighted first-contact census

The pointed-disk estimate splits into the proved no-contact bound and the
first-contact census bound.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26

/-- Bad annuli whose layer exploration reaches the old outer boundary. -/
def contactCensus (n p R s : ℕ) : Set (Annulus.census n 1 p) :=
  sdiff (badMonogonCensus n p R s) (noContactCensus n p R s)

/-- Each annulus in the contact census produces a bad terminal H1 class
in the actual layer exploration. -/
theorem contactCensus_has_badTerminal {v p R s : ℕ} (a : Annulus.census v 1 p)
    (ha : a ∈ contactCensus v p R s) (hR : 6 ≤ R) (hs : 1 ≤ s) :
    ∃ (m k : ℕ) (b : Annulus.BoundedAnnuli m k p),
      Annulus.BadTerminalBounded b (R / 2) (2 * s) := by
  let A := Quotient.out a.val
  let B := PeelingD2.layersAlgorithm PeelingD2.reachableRegions 0
  have hB := PeelingD2.layersAlgorithm_isLayers PeelingD2.reachableRegions 0
  have h₁ : A.innerPerimeter = 1 := (Annulus.census_out a).2.1
  have hfar : ¬ ∀ z ∈ A.boundaryVertices,
      R / 3 < A.graph.dist (A.origin A.innerRoot) z := fun h => ha.2 ⟨ha.1, h⟩
  obtain ⟨n, d, x, hn, hd, hx, hnew, hold⟩ := A.exists_first_touch B hB h₁ hfar
  obtain ⟨c, _, D, hD, hDp, hDk, hb⟩ :=
    A.first_touch_small_terminal B hB h₁ hR hs ha.1 hn hd hx hnew hold
  have hp : D.perimeter = p := hDp.trans (Annulus.census_out a).2.2
  let m := Nat.card D.Dart
  let k := c.length
  have hsize : m = 6 * D.volume + 4 * (p + k) := by
    change Nat.card D.Dart = _
    rw [D.card_dart, hp, hDk]
  let b : Annulus.BoundedAnnuli m k p :=
    ⟨⟨D.volume, by omega⟩, ⟨⟨Quotient.mk _ D, ⟨D, ⟨rfl, hDk, hp⟩, rfl⟩⟩, hsize.ge⟩⟩
  have hi : D.Iso (Annulus.boundedRep b) := Quotient.exact (Quotient.out_eq b.2.1.val).symm
  exact ⟨m, k, b, Annulus.badTerminalBounded_of_representative b hi hD hb⟩

/-- Only exponent 12 is needed for the first-contact part of the assembly. -/
def ContactMassBound : Prop :=
  ∃ (C₀ K : ℝ), 0 < K ∧ ∀ p R s : ℕ, 1 ≤ p → 1 ≤ s → R ^ 2 ≤ p → C₀ * (s : ℝ) ≤ R →
    ENNReal.ofReal (1 / Z p) *
      (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (contactCensus n p R s).ncard) ≤
      ENNReal.ofReal (K * (p : ℝ) ^ 2 * ((s : ℝ) / R) ^ (12 : ℝ))

private theorem census_ncard_add (n p R s : ℕ) :
    (badMonogonCensus n p R s).ncard =
      (noContactCensus n p R s).ncard + (contactCensus n p R s).ncard := by
  have : Finite (Annulus.census n 1 p) := (Annulus.census_finite n 1 p).to_subtype
  have hh : noContactCensus n p R s ⊆ badMonogonCensus n p R s := fun _ h => h.1
  have he : noContactCensus n p R s ∪ contactCensus n p R s = badMonogonCensus n p R s := by
    ext x
    constructor
    · exact fun h => h.elim (fun h => hh h) fun h => h.1
    · intro h
      by_cases hx : x ∈ noContactCensus n p R s
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  rw [← he, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ h hn => hn.2 h

/-- Corollary 26 follows from H2 and the first-contact weighted census bound. -/
theorem corollary26_of_h2_of_contact_mass (h₂ : H2) (hcontact : ContactMassBound) :
    PlanarMapsGrowthFragmentations.Corollary26 := by
  obtain ⟨μ, hμ⟩ := UIPT.Transfer.exists_monogon_uipt
  obtain ⟨C₀, _, hf⟩ := noContactMass_le hμ (rootVolumeLowerTail_of_h2 h₂ μ hμ)
  obtain ⟨K, hK, hn⟩ := hf 12 (by norm_num)
  obtain ⟨D₀, L, hL, hc⟩ := hcontact
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  apply corollary26_of_interior_moment (C₀ := max 1 (max C₀ D₀))
    (mul_nonneg hw (add_nonneg hK.le hL.le))
  intro R s p hs hscale hR
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hRp : 1 ≤ R := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_left 1 (max C₀ D₀))
      (Nat.cast_nonneg s)).trans hscale
    exact_mod_cast (show (1 : ℝ) ≤ R by linarith)
  have hp : 1 ≤ p := (one_le_pow₀ hRp).trans hR
  have hscale₁ : C₀ * (s : ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right 1 _))
      (Nat.cast_nonneg _)).trans hscale
  have hscale₂ : D₀ * (s : ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right 1 _))
      (Nat.cast_nonneg _)).trans hscale
  have hz : 0 ≤ Z p := (K1Weights.Z_pos partitionFunction hp).le
  have hl := lintegral_interiorCount_le_annular p R s hp
  simp_rw [census_ncard_add, Nat.cast_add, mul_add] at hl
  rw [ENNReal.tsum_add, show criticalWeight / Z p = criticalWeight * (1 / Z p) by ring,
    ENNReal.ofReal_mul hw, mul_assoc, mul_add] at hl
  refine hl.trans ((mul_right_mono (add_le_add (hn p R s hp hs hscale₁)
    (hc p R s hp hs hR hscale₂))).trans_eq ?_)
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hw]
  congr 1
  ring

end PlanarMapsGrowthFragmentations.StageB.Corollary26
