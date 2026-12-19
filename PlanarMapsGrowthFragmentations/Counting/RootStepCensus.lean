/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepReroot

/-!
# The one-step events and their fixed-size fibers
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2 Counting Triangulation

/-- Peeling the dart of index k gives one hole filled by the given triangulation. -/
def GrowsAt (k : ℕ) (U t : Triangulation) : Prop :=
  ∃ d : U.Dart, U.boundary[k]? = some d ∧
    event d (WithHoles.after d U.boundary) = .grow ∧
    ∃ c, ((WithHoles.start U.toRootedMap).peel d).holes = [c] ∧ U.IsFilling c t

/-- Peeling the dart of index k gives the two specified ordered fillings. -/
def SplitsAt (k : ℕ) (U : Triangulation) (j : ℕ) (s t : Triangulation) : Prop :=
  ∃ d : U.Dart, U.boundary[k]? = some d ∧
    event d (WithHoles.after d U.boundary) = .split j ∧
    ∃ c₁ c₂, ((WithHoles.start U.toRootedMap).peel d).holes = [c₁, c₂] ∧
      U.IsFilling c₁ s ∧ U.IsFilling c₂ t

theorem growsAt_iff_reroot {U t : Triangulation} [Finite U.Dart] {k : ℕ}
    (hk : k < U.perimeter) : GrowsAt k U t ↔ GrowsTo (reroot U k) t := by
  let V := reroot U k
  have hd : U.boundary[k]? = some V.root := by
    have hlen : k < U.boundary.length := by simpa [RootedMap.boundary] using hk
    rw [reroot_root U hk]
    exact List.getElem?_eq_getElem hlen
  have ⟨he, hh⟩ := peel_reroot U hk
  unfold GrowsAt GrowsTo
  constructor
  · rintro ⟨d, h, hEv, c, hc, hfill⟩
    rw [hd] at h
    obtain rfl := Option.some.inj h
    exact ⟨he ▸ hEv, c, hh ▸ hc, hfill⟩
  · rintro ⟨hEv, c, hc, hfill⟩
    exact ⟨V.root, hd, he.symm ▸ hEv, c, hh.symm ▸ hc, hfill⟩

theorem splitsAt_iff_reroot {U s t : Triangulation} [Finite U.Dart] {k j : ℕ}
    (hk : k < U.perimeter) : SplitsAt k U j s t ↔ SplitsTo (reroot U k) j s t := by
  let V := reroot U k
  have hd : U.boundary[k]? = some V.root := by
    have hlen : k < U.boundary.length := by simpa [RootedMap.boundary] using hk
    rw [reroot_root U hk]
    exact List.getElem?_eq_getElem hlen
  have ⟨he, hh⟩ := peel_reroot U hk
  unfold SplitsAt SplitsTo
  constructor
  · rintro ⟨d, h, hEv, c₁, c₂, hc, h₁, h₂⟩
    rw [hd] at h
    obtain rfl := Option.some.inj h
    exact ⟨he ▸ hEv, c₁, c₂, hh ▸ hc, h₁, h₂⟩
  · rintro ⟨hEv, c₁, c₂, hc, h₁, h₂⟩
    exact ⟨V.root, hd, he.symm ▸ hEv, c₁, c₂, hh.symm ▸ hc, h₁, h₂⟩

theorem shiftCensus_out_iso (n p k : ℕ) (hk : k ≤ p) (x : triangulations n p) :
    let t := Quotient.out x.val
    let _ : Finite t.Dart := (out_spec x).1
    (reroot t k).Iso (Quotient.out ((shiftCensus n p k hk) x).val) :=
  isoSetoid.iseqv.symm (Quotient.exact (Quotient.out_eq _))

private theorem census_class_count (U : Triangulation) [Finite U.Dart] (n q : ℕ) :
    {x : triangulations n q | Quotient.mk isoSetoid U = x.val}.ncard =
      if U.perimeter = q ∧ U.innerVertices = n then 1 else 0 := by
  classical
  split_ifs with h
  · let u : triangulations n q :=
      ⟨Quotient.mk _ U, (mk_mem_triangulations_iff U n q).mpr ⟨‹Finite U.Dart›, h⟩⟩
    have hu : {x : triangulations n q | Quotient.mk isoSetoid U = x.val} = {u} := by
      ext x
      exact ⟨fun hx => (Subtype.ext hx.symm : x = u), fun hx => congrArg Subtype.val hx.symm⟩
    rw [hu, Set.ncard_singleton]
  · have he : {x : triangulations n q | Quotient.mk isoSetoid U = x.val} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hm : Quotient.mk isoSetoid U ∈ triangulations n q :=
        (show Quotient.mk isoSetoid U = x.val from hx).symm ▸ x.property
      exact h ((mk_mem_triangulations_iff U _ _).mp hm).2
    rw [he, Set.ncard_empty]

/-- At fixed size the growth event with prescribed filling has exactly one class at the
required volume, and no classes at the other volumes. -/
theorem grow_count (huniq : FillingUnique) {q k n n₁ : ℕ} (hk : k < q)
    (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : t.perimeter = q + 1) (hn : t.innerVertices = n₁) :
    {x : triangulations n q | GrowsAt k (Quotient.out x.val) t}.ncard =
      if n = n₁ + 1 then 1 else 0 := by
  classical
  have h₂ : 2 ≤ t.perimeter := by omega
  let W := insertTriangle t h₂
  let e := shiftCensus n q k hk.le
  let : Finite W.Dart := inferInstanceAs (Finite (t.Dart ⊕ Bool))
  have hs := insertTriangle_size t h₂
  have hpW : W.perimeter = q := by
    have hp' : W.perimeter + 1 = t.perimeter := hs.1
    omega
  have hnW : W.innerVertices = n₁ + 1 := hs.2.trans (congrArg (· + 1) hn)
  have he (x : triangulations n q) :
      GrowsAt k (Quotient.out x.val) t ↔ Quotient.mk isoSetoid W = (e x).val := by
    let V := Quotient.out x.val
    let : Finite V.Dart := (out_spec x).1
    let : Finite (reroot V k).Dart := ‹Finite V.Dart›
    rw [growsAt_iff_reroot (U := V) (by rwa [(out_spec x).2.1]),
      growsTo_iff_iso_insert huniq h₂]
    have hi := shiftCensus_out_iso n q k hk.le x
    exact ⟨fun hx => (Quotient.sound (isoSetoid.iseqv.trans hx hi)).trans (Quotient.out_eq _),
      fun hx => isoSetoid.iseqv.trans (Quotient.exact (hx.trans (Quotient.out_eq _).symm))
        (isoSetoid.iseqv.symm hi)⟩
  have hcard : {x : triangulations n q | GrowsAt k (Quotient.out x.val) t}.ncard =
      {x : triangulations n q | Quotient.mk isoSetoid W = x.val}.ncard :=
    Nat.card_congr (e.subtypeEquiv he)
  simp only [hcard, census_class_count W, hpW, hnW, true_and, eq_self, eq_comm (a := n₁ + 1)]

/-- At fixed size a specified ordered split has exactly one class at the sum of the
filling volumes, and no classes at the other volumes. -/
theorem split_count (huniq : FillingUnique) {q k j n n₁ n₂ : ℕ} (hk : k < q) (hj : j < q)
    (s t : Triangulation) [Fintype s.Dart] [Fintype t.Dart] [DecidableEq s.Dart]
    [DecidableEq t.Dart] (hs : s.perimeter = j + 1) (ht : t.perimeter = q - j)
    (hn₁ : s.innerVertices = n₁) (hn₂ : t.innerVertices = n₂) :
    {x : triangulations n q | SplitsAt k (Quotient.out x.val) j s t}.ncard =
      if n = n₁ + n₂ then 1 else 0 := by
  classical
  let W := splitTriangle s t
  let e := shiftCensus n q k hk.le
  let : Finite W.Dart := inferInstanceAs (Finite ((t.Dart ⊕ s.Dart) ⊕ Bool))
  have hW := splitTriangle_size s t
  have hpW : W.perimeter = q := by have := hW.1; change W.perimeter + 1 = _ at this; omega
  have hnW : W.innerVertices = n₁ + n₂ := hW.2.trans (congrArg₂ (· + ·) hn₁ hn₂)
  have he (x : triangulations n q) :
      SplitsAt k (Quotient.out x.val) j s t ↔ Quotient.mk isoSetoid W = (e x).val := by
    let V := Quotient.out x.val
    let : Finite V.Dart := (out_spec x).1
    let : Finite (reroot V k).Dart := ‹Finite V.Dart›
    rw [splitsAt_iff_reroot (U := V) (by rwa [(out_spec x).2.1]),
      splitsTo_iff_iso_split huniq hs]
    have hi := shiftCensus_out_iso n q k hk.le x
    exact ⟨fun hx => (Quotient.sound (isoSetoid.iseqv.trans hx hi)).trans (Quotient.out_eq _),
      fun hx => isoSetoid.iseqv.trans (Quotient.exact (hx.trans (Quotient.out_eq _).symm))
        (isoSetoid.iseqv.symm hi)⟩
  have hcard : {x : triangulations n q | SplitsAt k (Quotient.out x.val) j s t}.ncard =
      {x : triangulations n q | Quotient.mk isoSetoid W = x.val}.ncard :=
    Nat.card_congr (e.subtypeEquiv he)
  simp only [hcard, census_class_count W, hpW, hnW, true_and, eq_self, eq_comm (a := n₁ + n₂)]

end RootStep
end PlanarMapsGrowthFragmentations
