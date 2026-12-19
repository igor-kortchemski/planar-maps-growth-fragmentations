/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Bounded
public import PlanarMapsGrowthFragmentations.StageB.AnnulusSplitOutcome

/-!
# An injective one-step record for bounded annuli

A record stores the opened disk and outer-root index at contact, the grown
annulus at creation, or the two ordered children at a split. The orientation
in the split record distinguishes which child retained the old outer face.
-/

@[expose] public section

open Set PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

private theorem boundedRep_injective {m k p : ℕ} {a b : BoundedAnnuli m k p}
    (h : (boundedRep a).Iso (boundedRep b)) : a = b := by
  obtain ⟨_, _, hv⟩ := h.size
  have hn : a.1 = b.1 := Fin.ext ((boundedRep_size a).1.symm.trans (hv.trans (boundedRep_size b).1))
  have hq : a.2.1.val = b.2.1.val :=
    (Quotient.out_eq a.2.1.val).symm.trans ((Quotient.sound h).trans (Quotient.out_eq b.2.1.val))
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at hn
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext hq))

private noncomputable def boundedAnnulusOf (A : Annulus) {m k p : ℕ}
    (hk : A.innerPerimeter = k) (hp : A.perimeter = p) (hD : Nat.card A.Dart ≤ m) :
    BoundedAnnuli m k p := by
  have hsize := A.card_dart
  rw [hk, hp] at hsize
  have hv : A.volume < m + 1 := by omega
  have hcut : 6 * A.volume + 4 * (p + k) ≤ m := hsize.symm.trans_le hD
  exact ⟨⟨A.volume, hv⟩, ⟨⟨Quotient.mk _ A, ⟨A, ⟨rfl, hk, hp⟩, rfl⟩⟩, hcut⟩⟩

private noncomputable def boundedDiskOf (T : Triangulation) (hf : Finite T.Dart)
    {m p : ℕ} (hm : T.innerVertices ≤ m) (hp : T.perimeter = p) : BoundedDisks m p :=
  ⟨⟨T.innerVertices, Nat.lt_succ_of_le hm⟩, ⟨Quotient.mk _ T, ⟨T, ⟨hf, hp, rfl⟩, rfl⟩⟩⟩

/-- Each split parameter indexes the disk perimeter minus one. Its orientation
has exactly two possible values, including at equal perimeters. -/
abbrev SplitCode (m k p : ℕ) :=
  Σ i : Fin k, Bool × (BoundedAnnuli m (k - i.val) p × BoundedDisks (m + 1) (i.val + 1))

/-- The three alternatives of annular peeling, with their corresponding finite cutoffs. -/
abbrev PeelCode (m k p : ℕ) :=
  (Fin p × BoundedDisks (m + 1) (k + p + 1)) ⊕
    (BoundedAnnuli m (k + 1) p ⊕ SplitCode m k p)

/-- The Boltzmann weight of an annular peeling record. A creation uses one
previously interior vertex. -/
noncomputable def codeWeight {m k p : ℕ} : PeelCode m k p → ℝ
  | .inl a => criticalWeight ^ a.2.1.val
  | .inr (.inl a) => criticalWeight * criticalWeight ^ a.1.val
  | .inr (.inr a) => criticalWeight ^ a.2.2.1.1.val * criticalWeight ^ a.2.2.2.1.val

theorem codeWeight_nonneg {m k p : ℕ} (a : PeelCode m k p) : 0 ≤ codeWeight a := by
  rcases a with a | (a | a) <;> unfold codeWeight criticalWeight <;> positivity

/-- Outer adjacency supplies a first-contact corner with the original outer face on its left. -/
theorem firstContact_of_outer (A : Annulus)
    (h : A.origin A.deleted.t2.val ∈ A.boundaryVertices) : Nonempty A.FirstContact := by
  obtain ⟨x, hx, hx'⟩ := h
  exact ⟨⟨⟨x, A.outer_survives x hx'⟩, hx', (Quotient.exact hx).symm⟩⟩

private theorem innerPerimeter_pos (A : Annulus) : 0 < A.innerPerimeter := by
  change 0 < Nat.card {d // A.leftFace d = A.innerFace}
  exact Nat.card_pos_iff.mpr ⟨⟨⟨A.edge A.innerRoot, rfl⟩⟩, inferInstance⟩

private noncomputable def terminalCode {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p)
    (h : (boundedRep a).FirstContact) : Fin p × BoundedDisks (m + 1) (k + p + 1) := by
  obtain ⟨hn, hk, hp⟩ := boundedRep_size a
  exact ⟨finCongr hp ((boundedRep a).openContact_index h),
    boundedDiskOf ((boundedRep a).openContact h) (inferInstanceAs (Finite (boundedRep a).Remaining))
      (by rw [(boundedRep a).openContact_volume h, hn]; exact Nat.le_of_lt_succ a.1.isLt)
      ((boundedRep a).openContact_perimeter h |>.trans (by rw [hk, hp]))⟩

private noncomputable def growthCode {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p)
    (h : (boundedRep a).IsGrowth) : BoundedAnnuli m (k + 1) p := by
  obtain ⟨h₁, h₂, h₃⟩ := (boundedRep a).grow_size h
  obtain ⟨_, hk, hp⟩ := boundedRep_size a
  have hd := ((boundedRep a).grow h).card_dart
  have ha := (boundedRep a).card_dart
  have hbound := boundedRep_darts a
  exact boundedAnnulusOf _ (h₁.trans (congrArg (· + 1) hk)) (h₂.trans hp) (by omega)

private noncomputable def splitCode {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p)
    {g : (boundedRep a).Remaining} (h : AnnularSplit.SplitData (boundedRep a).deleted g) :
    SplitCode m k p := by
  let A := boundedRep a
  let B := splitAnnulus h
  let T := splitDisk h
  obtain ⟨hp', hper, hv, hlt⟩ := split_sizes h
  have hT : 1 ≤ T.perimeter := T.perimeter_pos
  have hB := innerPerimeter_pos B
  obtain ⟨hn, hk, hp⟩ := boundedRep_size a
  have hbound := boundedRep_darts a
  have hn' := a.1.isLt
  change B.perimeter = A.perimeter at hp'
  change T.perimeter + B.innerPerimeter = A.innerPerimeter + 1 at hper
  change B.volume + T.innerVertices = A.volume at hv
  change Nat.card B.Dart < Nat.card A.Dart at hlt
  change A.volume = a.1.val at hn
  change A.innerPerimeter = k at hk
  change A.perimeter = p at hp
  change Nat.card A.Dart ≤ m + 1 at hbound
  have hi : T.perimeter - 1 < k := by omega
  have hki : B.innerPerimeter = k - (T.perimeter - 1) := by omega
  have hD : Nat.card B.Dart ≤ m := by omega
  have hvol : T.innerVertices ≤ m + 1 := by omega
  have hkd : T.perimeter = T.perimeter - 1 + 1 := by omega
  exact ⟨⟨T.perimeter - 1, hi⟩, decide (sP A.deleted g A.remainingOuterRoot),
    boundedAnnulusOf B hki (hp'.trans hp) hD, boundedDiskOf T (splitDisk_finite h) hvol hkd⟩

private noncomputable def chooseContact (A : Annulus)
    (h : A.origin A.deleted.t2.val ∈ A.boundaryVertices) : A.FirstContact :=
  Classical.choice (firstContact_of_outer A h)

private noncomputable def choosePinch (A : Annulus)
    (h : A.origin A.deleted.t2.val ∈ A.innerBoundaryVertices) : A.Remaining :=
  (A.split_exists h).choose

private theorem choosePinch_data (A : Annulus)
    (h : A.origin A.deleted.t2.val ∈ A.innerBoundaryVertices) :
    Nonempty (AnnularSplit.SplitData A.deleted (choosePinch A h)) :=
  (A.split_exists h).choose_spec

/-- Encode a bounded annulus by its first peeling step. -/
@[no_expose] noncomputable def peelCode {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p) :
    PeelCode m k p :=
  let A := boundedRep a
  if ho : A.origin A.deleted.t2.val ∈ A.boundaryVertices then
    .inl (terminalCode a (chooseContact A ho))
  else if hi : A.origin A.deleted.t2.val ∈ A.innerBoundaryVertices then
    .inr (.inr (splitCode a (Classical.choice (choosePinch_data A hi))))
  else .inr (.inl (growthCode a (fun h => h.elim ho hi)))

/-- The terminal tag records exactly whether the third vertex is on the
old outer boundary. -/
theorem peelCode_isLeft_iff {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p) :
    (peelCode a).isLeft ↔
      (boundedRep a).origin (boundedRep a).deleted.t2.val ∈ (boundedRep a).boundaryVertices := by
  unfold peelCode
  dsimp only
  split
  · simp_all
  · split <;> simp_all

/-- A growth code records the rooted annular growth child. -/
theorem peelCode_growth_child {m k p : ℕ} {a : BoundedAnnuli (m + 1) k p}
    {b : BoundedAnnuli m (k + 1) p} (he : peelCode a = .inr (.inl b)) :
    ∃ h : (boundedRep a).IsGrowth, ((boundedRep a).grow h).Iso (boundedRep b) := by
  unfold peelCode at he
  dsimp only at he
  split at he
  · contradiction
  split at he
  · cases Sum.inr.inj he
  next ho hi =>
    let h : (boundedRep a).IsGrowth := fun hh => hh.elim ho hi
    have hb : growthCode a h = b := Sum.inl.inj (Sum.inr.inj he)
    rw [← hb]
    exact ⟨h, Quotient.exact (Quotient.out_eq (growthCode a h).2.1.val).symm⟩

/-- A split code records its rooted annular child, rooted disk sibling and
the side of the pinch that retains the outer rim. -/
theorem peelCode_split_children {m k p : ℕ} {a : BoundedAnnuli (m + 1) k p}
    {b : SplitCode m k p} (he : peelCode a = .inr (.inr b)) :
    ∃ (g : (boundedRep a).Remaining) (h : AnnularSplit.SplitData (boundedRep a).deleted g),
      (splitAnnulus h).Iso (boundedRep b.2.2.1) ∧
      (splitDisk h).Iso (Quotient.out b.2.2.2.2.val) ∧
      b.2.1 = decide (sP (boundedRep a).deleted g (boundedRep a).remainingOuterRoot) := by
  unfold peelCode at he
  dsimp only at he
  split at he
  · contradiction
  split at he
  next ho hi =>
    let g := choosePinch (boundedRep a) hi
    let h : AnnularSplit.SplitData (boundedRep a).deleted g :=
      Classical.choice (choosePinch_data (boundedRep a) hi)
    have hb : splitCode a h = b := Sum.inr.inj (Sum.inr.inj he)
    rw [← hb]
    refine ⟨g, h, ?_, ?_, rfl⟩
    · exact Quotient.exact (Quotient.out_eq (splitCode a h).2.2.1.2.1.val).symm
    · exact Quotient.exact (Quotient.out_eq (splitCode a h).2.2.2.2.val).symm
  · cases Sum.inr.inj he

private theorem terminalCode_inj {m k p : ℕ} {a b : BoundedAnnuli (m + 1) k p}
    {h : (boundedRep a).FirstContact} {h' : (boundedRep b).FirstContact}
    (he : terminalCode a h = terminalCode b h') : a = b := by
  let A := boundedRep a
  let B := boundedRep b
  have heq := congrArg (fun x : Fin p × BoundedDisks (m + 1) (k + p + 1) => x.2.2.val) he
  have hs : (A.openContact h).Iso (B.openContact h') := Quotient.exact heq
  obtain ⟨e⟩ := Counting.iso_mapIso hs
  have hi := congrArg (fun x : Fin p × BoundedDisks (m + 1) (k + p + 1) => x.1.val) he
  have hk : A.innerPerimeter = B.innerPerimeter :=
    (boundedRep_size a).2.1.trans (boundedRep_size b).2.1.symm
  exact boundedRep_injective (openContact_iso hk hi e)

private theorem growthCode_inj {m k p : ℕ} {a b : BoundedAnnuli (m + 1) k p}
    {h : (boundedRep a).IsGrowth} {h' : (boundedRep b).IsGrowth}
    (he : growthCode a h = growthCode b h') : a = b := by
  have heq := congrArg (fun x : BoundedAnnuli m (k + 1) p => x.2.1.val) he
  have hs : ((boundedRep a).grow h).Iso ((boundedRep b).grow h') := Quotient.exact heq
  exact boundedRep_injective (grow_iso hs)

private theorem splitCode_inj {m k p : ℕ} {a b : BoundedAnnuli (m + 1) k p}
    {g : (boundedRep a).Remaining} {g' : (boundedRep b).Remaining}
    {h : AnnularSplit.SplitData (boundedRep a).deleted g}
    {h' : AnnularSplit.SplitData (boundedRep b).deleted g'}
    (he : splitCode a h = splitCode b h') : a = b := by
  have heA := congrArg (fun x : SplitCode m k p => x.2.2.1.2.1.val) he
  have hA : (splitAnnulus h).Iso (splitAnnulus h') := Quotient.exact heA
  have heT := congrArg (fun x : SplitCode m k p => x.2.2.2.2.val) he
  have hT : (splitDisk h).Iso (splitDisk h') := Quotient.exact heT
  have hb := congrArg (fun x : SplitCode m k p => x.2.1) he
  change decide (sP (boundedRep a).deleted g (boundedRep a).remainingOuterRoot) =
    decide (sP (boundedRep b).deleted g' (boundedRep b).remainingOuterRoot) at hb
  have hor : sP (boundedRep a).deleted g (boundedRep a).remainingOuterRoot ↔
      sP (boundedRep b).deleted g' (boundedRep b).remainingOuterRoot := by
    simpa only [decide_eq_decide] using hb
  exact boundedRep_injective (split_iso hor hA hT)

/-- The three codes uniquely determine the original bounded annulus. -/
theorem peelCode_injective (m k p : ℕ) : Function.Injective (@peelCode m k p) := by
  intro a b he
  by_cases ha : (boundedRep a).origin (boundedRep a).deleted.t2.val ∈
      (boundedRep a).boundaryVertices <;>
  by_cases hb : (boundedRep b).origin (boundedRep b).deleted.t2.val ∈
      (boundedRep b).boundaryVertices <;>
  by_cases ha' : (boundedRep a).origin (boundedRep a).deleted.t2.val ∈
      (boundedRep a).innerBoundaryVertices <;>
  by_cases hb' : (boundedRep b).origin (boundedRep b).deleted.t2.val ∈
      (boundedRep b).innerBoundaryVertices <;>
  simp [peelCode, *] at he <;>
  first | exact terminalCode_inj he | exact growthCode_inj he | exact splitCode_inj he

/-- The peeling record preserves the parent weight, with the creation factor included. -/
theorem peelCode_weight {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p) :
    codeWeight (peelCode a) = criticalWeight ^ a.1.val := by
  have hn := (boundedRep_size a).1
  unfold peelCode
  dsimp only
  split
  · rename_i ho
    change criticalWeight ^
      ((boundedRep a).openContact (chooseContact (boundedRep a) ho)).innerVertices = _
    rw [(boundedRep a).openContact_volume, hn]
  · split
    · rename_i hi
      let h := Classical.choice (choosePinch_data (boundedRep a) hi)
      change criticalWeight ^ (splitAnnulus h).volume *
        criticalWeight ^ (splitDisk h).innerVertices = _
      rw [← pow_add, (split_sizes h).2.2.1, hn]
    · rename_i ho hi
      let h : (boundedRep a).IsGrowth := fun hh => hh.elim ho hi
      change criticalWeight * criticalWeight ^ ((boundedRep a).grow h).volume = _
      rw [← pow_succ', ((boundedRep a).grow_size h).2.2, hn]

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
