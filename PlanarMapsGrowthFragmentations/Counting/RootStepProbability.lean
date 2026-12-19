/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepMass

/-!
# One peeling step of a Boltzmann triangulation
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2 Counting BoltzmannProbability Triangulation

/-- The growth event with a filling in a prescribed set. -/
def growEvent (q k : ℕ) (B : Set Triangulation) : Set Triangulation :=
  {U | U.perimeter = q ∧ ∃ t ∈ B, GrowsAt k U t}

/-- The split event with fillings in the two prescribed sets in contour order. -/
def splitEvent (q k j : ℕ) (B B' : Set Triangulation) : Set Triangulation :=
  {U | U.perimeter = q ∧ ∃ s ∈ B, ∃ t ∈ B', SplitsAt k U j s t}

private theorem growsTo_fill_iso (huniq : FillingUnique) {U s t : Triangulation}
    (hs : GrowsTo U s) (ht : GrowsTo U t) : s.Iso t := by
  obtain ⟨_, c, hc, hfill⟩ := hs
  obtain ⟨_, d, hd, hfill'⟩ := ht
  rw [hc] at hd
  obtain rfl := (List.cons.inj hd).1
  exact (huniq _ _ _ _ hfill).mp hfill'

private theorem splitsTo_fill_iso (huniq : FillingUnique) {U s t s' t' : Triangulation}
    {j : ℕ} (h : SplitsTo U j s t) (h' : SplitsTo U j s' t') : s.Iso s' ∧ t.Iso t' := by
  obtain ⟨_, c, d, hcd, hc, hd⟩ := h
  obtain ⟨_, c', d', hcd', hc', hd'⟩ := h'
  rw [hcd] at hcd'
  obtain ⟨rfl, he⟩ := List.cons.inj hcd'
  obtain rfl := (List.cons.inj he).1
  exact ⟨(huniq _ _ _ _ hc).mp hc', (huniq _ _ _ _ hd).mp hd'⟩

private theorem growsTo_congr_fill (huniq : FillingUnique) {U s t : Triangulation}
    (h : GrowsTo U s) (hi : s.Iso t) : GrowsTo U t := by
  obtain ⟨he, c, hc, hfill⟩ := h
  exact ⟨he, c, hc, (huniq _ _ _ _ hfill).mpr hi⟩

private theorem splitsTo_congr_fill (huniq : FillingUnique) {U s t s' t' : Triangulation}
    {j : ℕ} (h : SplitsTo U j s t) (hs : s.Iso s') (ht : t.Iso t') :
    SplitsTo U j s' t' := by
  obtain ⟨he, c, d, hcd, hc, hd⟩ := h
  exact ⟨he, c, d, hcd, (huniq _ _ _ _ hc).mpr hs, (huniq _ _ _ _ hd).mpr ht⟩

private theorem grow_family (huniq : FillingUnique) {q k : ℕ} (hk : k < q)
    (t : Triangulation) [Finite t.Dart] (hp : t.perimeter = q + 1) :
    ∃ V : Triangulation, Finite V.Dart ∧ V.perimeter = q ∧
      V.innerVertices = t.innerVertices + 1 ∧
      ∀ (U : Triangulation) [Finite U.Dart], U.perimeter = q →
        (V.Iso U ↔ GrowsAt k U t) := by
  classical
  let := Fintype.ofFinite t.Dart
  have hp' : 2 ≤ t.perimeter := by omega
  let W := insertTriangle t hp'
  let : Finite W.Dart := inferInstanceAs (Finite (t.Dart ⊕ Bool))
  let V := reroot W (q - k)
  have hsize := insertTriangle_size t hp'
  have hW : W.perimeter = q := by
    have hh : W.perimeter + 1 = t.perimeter := hsize.1
    omega
  refine ⟨V, ‹Finite W.Dart›, (reroot_size W _).1.trans hW,
    (reroot_size W _).2.trans hsize.2, ?_⟩
  intro U inst hU
  have hk' : k < U.perimeter := by rwa [hU]
  let : Finite (reroot U k).Dart := inst
  exact (inverse_shift_iso hk.le hW hU).trans
    ((growsTo_iff_iso_insert huniq hp').symm.trans (growsAt_iff_reroot hk').symm)

private theorem split_family (huniq : FillingUnique) {q k j : ℕ} (hk : k < q) (hj : j < q)
    (s t : Triangulation) [Finite s.Dart] [Finite t.Dart]
    (hs : s.perimeter = j + 1) (ht : t.perimeter = q - j) :
    ∃ V : Triangulation, Finite V.Dart ∧ V.perimeter = q ∧
      V.innerVertices = s.innerVertices + t.innerVertices ∧
      ∀ (U : Triangulation) [Finite U.Dart], U.perimeter = q →
        (V.Iso U ↔ SplitsAt k U j s t) := by
  classical
  let := Fintype.ofFinite s.Dart
  let := Fintype.ofFinite t.Dart
  let W := splitTriangle s t
  let : Finite W.Dart := inferInstanceAs (Finite ((t.Dart ⊕ s.Dart) ⊕ Bool))
  let V := reroot W (q - k)
  have hsize := splitTriangle_size s t
  have hW : W.perimeter = q := by
    have hh : W.perimeter + 1 = s.perimeter + t.perimeter := hsize.1
    omega
  refine ⟨V, ‹Finite W.Dart›, (reroot_size W _).1.trans hW,
    (reroot_size W _).2.trans hsize.2, ?_⟩
  intro U inst hU
  have hk' : k < U.perimeter := by rwa [hU]
  let : Finite (reroot U k).Dart := inst
  exact (inverse_shift_iso hk.le hW hU).trans
    ((splitsTo_iff_iso_split huniq hs).symm.trans (splitsAt_iff_reroot hk').symm)

/-- In a growth event the filling has the Boltzmann law of the enlarged polygon. -/
theorem boltzmann_grow (huniq : FillingUnique) {q k : ℕ} (hk : k < q)
    {B : Set Triangulation} (hB : MeasurableSet B) :
    boltzmann q (growEvent q k B) = ENNReal.ofReal (bNew q) * boltzmann (q + 1) B := by
  classical
  let I := {x : Census (q + 1) // x.rep ∈ B}
  have hex (x : I) := @grow_family huniq q k hk x.val.rep x.val.spec.1 x.val.spec.2.1
  choose f hfin hp hn hf using hex
  have hinj (x y : I) (h : (f x).Iso (f y)) : x = y := by
    let : Finite (f y).Dart := hfin y
    have h₁ := (hf x (f y) (hp y)).mp h
    have h₂ := (hf y (f y) (hp y)).mp (isoSetoid.iseqv.refl _)
    have hlt : k < (f y).perimeter := (hp y).symm ▸ hk
    exact Subtype.ext (Census.eq_of_iso (growsTo_fill_iso huniq
      ((growsAt_iff_reroot hlt).mp h₁) ((growsAt_iff_reroot hlt).mp h₂)))
  rw [boltzmann_of_class_family q _ f hfin hp hinj ?_, boltzmann_census _ hB,
    ← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro x
    rw [hn, x.val.spec.2.2, grow_atom q _ (by omega)]
  · intro U hU hq
    have hlt : k < U.perimeter := hq.symm ▸ hk
    let V := reroot U k
    let : Finite V.Dart := hU
    constructor
    · rintro ⟨_, t, htB, hAt⟩
      have h := (growsAt_iff_reroot hlt).mp hAt
      obtain ⟨s, fs, ds, hs, hps, _, hi⟩ := decompose_grow V h.1
      have hCan := @growsTo_of_iso_insert V s ‹Finite V.Dart› fs ds hs hi
      have hsB := (mem_iff_of_measurableSet hB (growsTo_fill_iso huniq h hCan)).mp htB
      have hp' : s.perimeter = q + 1 := hps.trans
        (congrArg (· + 1) ((reroot_size U k).1.trans hq))
      obtain ⟨x, hx⟩ := Census.exists_rep s (@Finite.of_fintype _ fs) hp'
      let z : I := ⟨x, (mem_iff_of_measurableSet hB hx).mpr hsB⟩
      exact ⟨z, (hf z U hq).mpr ((growsAt_iff_reroot hlt).mpr
        (growsTo_congr_fill huniq hCan (isoSetoid.iseqv.symm hx)))⟩
    · rintro ⟨x, hx⟩
      exact ⟨hq, x.val.rep, x.property, (hf x U hq).mp hx⟩

/-- In a split the two ordered fillings have independent Boltzmann laws of perimeters
j + 1 and q - j. -/
theorem boltzmann_split (huniq : FillingUnique) {q k j : ℕ} (hk : k < q) (hj : j < q)
    {B B' : Set Triangulation} (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    boltzmann q (splitEvent q k j B B') =
      ENNReal.ofReal (bSplit q j) * boltzmann (j + 1) B * boltzmann (q - j) B' := by
  classical
  let I := {x : Census (j + 1) // x.rep ∈ B}
  let J := {x : Census (q - j) // x.rep ∈ B'}
  have hex (x : I × J) := @split_family huniq q k j hk hj x.1.val.rep x.2.val.rep
    x.1.val.spec.1 x.2.val.spec.1 x.1.val.spec.2.1 x.2.val.spec.2.1
  choose f hfin hp hn hf using hex
  have hinj (x y : I × J) (h : (f x).Iso (f y)) : x = y := by
    let : Finite (f y).Dart := hfin y
    have h₁ := (hf x (f y) (hp y)).mp h
    have h₂ := (hf y (f y) (hp y)).mp (isoSetoid.iseqv.refl _)
    have hlt : k < (f y).perimeter := (hp y).symm ▸ hk
    obtain ⟨hi, hj'⟩ := splitsTo_fill_iso huniq
      ((splitsAt_iff_reroot hlt).mp h₁) ((splitsAt_iff_reroot hlt).mp h₂)
    exact Prod.ext (Subtype.ext (Census.eq_of_iso hi)) (Subtype.ext (Census.eq_of_iso hj'))
  rw [boltzmann_of_class_family q _ f hfin hp hinj ?_,
    boltzmann_census (j + 1) hB, boltzmann_census (q - j) hB', ENNReal.tsum_prod']
  · calc
      _ = ∑' x : I, ∑' y : J, ENNReal.ofReal (bSplit q j) *
          atomWeight (j + 1) x.val.1 * atomWeight (q - j) y.val.1 := by
        apply tsum_congr
        intro x
        apply tsum_congr
        intro y
        rw [hn (x, y), x.val.spec.2.2, y.val.spec.2.2, split_atom q j _ _ hj]
      _ = _ := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  · intro U hU hq
    have hlt : k < U.perimeter := hq.symm ▸ hk
    let V := reroot U k
    let : Finite V.Dart := hU
    constructor
    · rintro ⟨_, s, hsB, t, htB, hAt⟩
      have h := (splitsAt_iff_reroot hlt).mp hAt
      obtain ⟨s', t', fs, ft, ds, dt, hps, hpt, _, hi⟩ := decompose_split V h.1
      have hCan := @splitsTo_of_iso_split V s' t' ‹Finite V.Dart› fs ft ds dt hi
      rw [hps, Nat.add_sub_cancel] at hCan
      obtain ⟨hIs, hIt⟩ := splitsTo_fill_iso huniq h hCan
      have hs'B := (mem_iff_of_measurableSet hB hIs).mp hsB
      have ht'B := (mem_iff_of_measurableSet hB' hIt).mp htB
      have hp' : t'.perimeter = q - j := hpt.trans
        (congrArg (· - j) ((reroot_size U k).1.trans hq))
      obtain ⟨x, hx⟩ := Census.exists_rep s' (@Finite.of_fintype _ fs) hps
      obtain ⟨y, hy⟩ := Census.exists_rep t' (@Finite.of_fintype _ ft) hp'
      let a : I := ⟨x, (mem_iff_of_measurableSet hB hx).mpr hs'B⟩
      let b : J := ⟨y, (mem_iff_of_measurableSet hB' hy).mpr ht'B⟩
      exact ⟨(a, b), (hf (a, b) U hq).mpr ((splitsAt_iff_reroot hlt).mpr
        (splitsTo_congr_fill huniq hCan (isoSetoid.iseqv.symm hx) (isoSetoid.iseqv.symm hy)))⟩
    · rintro ⟨x, hx⟩
      exact ⟨hq, x.1.val.rep, x.1.property, x.2.val.rep, x.2.property, (hf x U hq).mp hx⟩

end RootStep
end PlanarMapsGrowthFragmentations
