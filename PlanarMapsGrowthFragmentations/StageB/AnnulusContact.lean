/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Annulus

/-!
# Cutting at a contact between two faces

A swap at two corners of a single vertex separates the vertex into two. If the corners
belong to distinct faces, the same swap merges those faces and preserves planarity.
-/

@[expose] public section

open Set Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Open a vertex at two specified corners, keeping the edges and root dart. -/
def cutContact (M : AMap D) (a b : D) : AMap D :=
  ⟨M.edge, Equiv.swap a b * M.vertex, M.root⟩

omit [Fintype D] in
/-- The vertex cut acts by the same swap on the face permutation. -/
theorem cutContact_face (M : AMap D) (a b : D) :
    (cutContact M a b).face = Equiv.swap a b * M.face := by
  ext d
  rfl

/-- A cut at two corners of one vertex adds a vertex and merges the two distinct
incident faces, with no change to the dart count. -/
theorem cutContact_counts (M : AMap D) {a b : D}
    (hv : M.vertex.SameCycle a b) (hf : ¬ M.face.SameCycle a b) :
    Nat.card (OrbitClass (cutContact M a b).vertex) = Nat.card (OrbitClass M.vertex) + 1 ∧
    Nat.card (OrbitClass (cutContact M a b).face) + 1 = Nat.card (OrbitClass M.face) := by
  have hn : a ≠ b := fun he => hf (he ▸ SameCycle.refl _ _)
  exact ⟨card_split hn hv, by rw [cutContact_face]; exact card_merge hn hf⟩

/-- Opening a contact between distinct faces leaves a connected genus-zero rotation system. -/
theorem cutContact_valid (M : AMap D) (hM : M.Valid) {a b : D}
    (hv : M.vertex.SameCycle a b) (hf : ¬ M.face.SameCycle a b) :
    (cutContact M a b).Valid := by
  let N := cutContact M a b
  refine ⟨hM.1, hM.2.1, (rc_iff _ _).mpr ?_, ?_⟩
  · intro P hP x hx y
    have hclosedFace (d : D) (hd : P d) : P (N.face d) :=
      (hP (N.edge d) (hP d hd).1).2
    have hmerge : N.face.SameCycle a b := by
      change (cutContact M a b).face.SameCycle a b
      rw [cutContact_face, merge_sameCycle hf]
      exact Or.inr ⟨Or.inl (SameCycle.refl _ _), Or.inr (SameCycle.refl _ _)⟩
    have hswap (d : D) (hd : P d) : P (Equiv.swap a b d) := by
      by_cases ha : d = a
      · rw [ha, Equiv.swap_apply_left]
        exact closed_sameCycle hclosedFace (ha ▸ hd) hmerge
      by_cases hb : d = b
      · rw [hb, Equiv.swap_apply_right]
        exact closed_sameCycle hclosedFace (hb ▸ hd) hmerge.symm
      rwa [Equiv.swap_apply_of_ne_of_ne ha hb]
    apply (rc_iff _ _).mp hM.2.2.1 P _ x hx y
    intro d hd
    refine ⟨(hP d hd).1, ?_⟩
    simpa [N, cutContact] using hswap (N.vertex d) (hP d hd).2
  · have hc := cutContact_counts M hv hf
    have he := hM.2.2.2
    change 2 * (Nat.card (OrbitClass N.vertex) + Nat.card (OrbitClass N.face)) =
      Nat.card D + 4
    change Nat.card (OrbitClass N.vertex) = _ ∧ Nat.card (OrbitClass N.face) + 1 = _ at hc
    omega

/-- Two boundary face orbits that meet at just their specified corners become one
simple boundary after the cut. -/
theorem cutContact_simple (M : AMap D) {b : D}
    (hv : M.vertex.SameCycle M.t2 b) (hf : ¬ M.face.SameCycle M.t2 b)
    (hin : ∀ x y, M.IsExt x → M.IsExt y → M.vertex.SameCycle x y → x = y)
    (hout : ∀ x y, M.face.SameCycle b x → M.face.SameCycle b y →
      M.vertex.SameCycle x y → x = y)
    (hcontact : ∀ x y, M.IsExt x → M.face.SameCycle b y →
      M.vertex.SameCycle x y → x = M.t2 ∧ y = b) :
    (cutContact M M.t2 b).Simple := by
  let N := cutContact M M.t2 b
  have hn : M.t2 ≠ b := fun he => hf (he ▸ SameCycle.refl _ _)
  have hsplit : ¬ N.vertex.SameCycle M.t2 b := by
    intro h
    have hc₁ := (cutContact_counts M hv hf).1
    have hc₂ := card_split hn h
    change Nat.card (OrbitClass N.vertex) = Nat.card (OrbitClass M.vertex) + 1 at hc₁
    change Nat.card (OrbitClass (Equiv.swap M.t2 b * (Equiv.swap M.t2 b * M.vertex))) =
      Nat.card (OrbitClass N.vertex) + 1 at hc₂
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at hc₂
    omega
  have hext (x : D) : N.IsExt x ↔ M.IsExt x ∨ M.face.SameCycle b x := by
    change (cutContact M M.t2 b).face.SameCycle M.t2 x ↔ _
    rw [cutContact_face, merge_sameCycle hf]
    unfold AMap.IsExt
    change _ ↔ M.face.SameCycle M.t2 x ∨ _
    simp [SameCycle.refl]
  apply (AMap.simple_iff _).mpr
  intro x y hx hy hxy
  have hxy' : M.vertex.SameCycle x y := split_imp hv hxy
  rcases (hext x).mp hx with hx | hx <;> rcases (hext y).mp hy with hy | hy
  · exact hin x y hx hy hxy'
  · obtain ⟨rfl, rfl⟩ := hcontact x y hx hy hxy'
    exact (hsplit hxy).elim
  · obtain ⟨rfl, rfl⟩ := hcontact y x hy hx hxy'.symm
    exact (hsplit hxy.symm).elim
  · exact hout x y hx hy hxy'

/-- The perimeter of the cut is the sum of the lengths of the two faces being merged. -/
theorem cutContact_perim (M : AMap D) {b : D} (hf : ¬ M.face.SameCycle M.t2 b) :
    (cutContact M M.t2 b).perim = M.perim + {d | M.face.SameCycle b d}.ncard := by
  have hext : {x | (cutContact M M.t2 b).IsExt x} =
      {x | M.IsExt x} ∪ {x | M.face.SameCycle b x} := by
    ext x
    change (cutContact M M.t2 b).face.SameCycle M.t2 x ↔
      M.face.SameCycle M.t2 x ∨ M.face.SameCycle b x
    rw [cutContact_face, merge_sameCycle hf]
    simp [SameCycle.refl]
  have hdisj : Disjoint {x | M.IsExt x} {x | M.face.SameCycle b x} :=
    Set.disjoint_left.mpr fun _ hx hy => hf (hx.trans hy.symm)
  exact (congrArg Set.ncard hext).trans (Set.ncard_union_eq hdisj)


/-- Realize the opened disk when the two incident faces are simple, touch only at the
cut vertex, and all other faces are triangles. -/
def cutContact_disk (M : AMap D) (hM : M.Valid) {b : D}
    (hv : M.vertex.SameCycle M.t2 b) (hf : ¬ M.face.SameCycle M.t2 b)
    (hin : ∀ x y, M.IsExt x → M.IsExt y → M.vertex.SameCycle x y → x = y)
    (hout : ∀ x y, M.face.SameCycle b x → M.face.SameCycle b y →
      M.vertex.SameCycle x y → x = y)
    (hcontact : ∀ x y, M.IsExt x → M.face.SameCycle b y →
      M.vertex.SameCycle x y → x = M.t2 ∧ y = b)
    (htri : ∀ x, ¬ M.IsExt x → ¬ M.face.SameCycle b x →
      Nat.card {y // M.face.SameCycle x y} = 3) : Triangulation := by
  let N := cutContact M M.t2 b
  refine RootStep.realize N (cutContact_valid M hM hv hf)
    (cutContact_simple M hv hf hin hout hcontact) ((N.tri_iff).mpr ?_)
  intro x hx
  have hext (z : D) : N.IsExt z ↔ M.IsExt z ∨ M.face.SameCycle b z := by
    change (cutContact M M.t2 b).face.SameCycle M.t2 z ↔ _
    rw [cutContact_face, merge_sameCycle hf]
    unfold AMap.IsExt
    change _ ↔ M.face.SameCycle M.t2 z ∨ _
    simp [SameCycle.refl]
  have hx₁ : ¬ M.IsExt x := fun h => hx ((hext x).mpr (Or.inl h))
  have hx₂ : ¬ M.face.SameCycle b x := fun h => hx ((hext x).mpr (Or.inr h))
  rw [← htri x hx₁ hx₂]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun y => ?_
  change (cutContact M M.t2 b).face.SameCycle x y ↔ _
  rw [cutContact_face, merge_sameCycle hf]
  simp [show ¬ M.face.SameCycle M.t2 x from hx₁, hx₂]

omit [Fintype D] in
/-- Indexing a face cycle from a dart gives one index for each dart of that face. -/
noncomputable def cycleIndexEquiv [Finite D] (f : Equiv.Perm D) (a : D) :
    Fin (Function.minimalPeriod f a) ≃ {x // f.SameCycle a x} := by
  let F : Fin (Function.minimalPeriod f a) → {x // f.SameCycle a x} :=
    fun i => ⟨(f ^ (i : ℕ)) a, (SameCycle.refl f a).pow_right⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro i j h
    apply Fin.ext
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
    simpa only [f.iterate_eq_pow] using congrArg Subtype.val h
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    have hr := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a)
    refine ⟨⟨n % Function.minimalPeriod f a, Nat.mod_lt _ hr⟩, Subtype.ext ?_⟩
    change (f ^ (n % Function.minimalPeriod f a)) a = x
    rw [← f.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, f.iterate_eq_pow, hn]

omit [DecidableEq D] [Fintype D] in
theorem card_cycle [Finite D] (f : Equiv.Perm D) (a : D) :
    Nat.card {x // f.SameCycle a x} = Function.minimalPeriod f a := by
  rw [← Nat.card_congr (cycleIndexEquiv f a), Nat.card_fin]

/-- From the first corner, the cut boundary visits the whole first face before
entering the second face at the second corner. -/
theorem cutContact_second_corner (M : AMap D) {a b : D} (h : ¬ M.face.SameCycle a b) :
    ((cutContact M a b).face ^ Nat.card {x // M.face.SameCycle a x}) a = b := by
  let f := M.face
  let g := (cutContact M a b).face
  let r := Function.minimalPeriod f a
  have hr : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a)
  have heq (k : ℕ) (hk : k < r) : (g ^ k) a = (f ^ k) a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ih (by omega)]
      change (Equiv.swap a b * f) ((f ^ k) a) = f ((f ^ k) a)
      rw [mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro he
        have hp : Function.IsPeriodicPt f (k + 1) a := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, f.iterate_eq_pow, pow_succ', mul_apply]
          exact he
        exact (Nat.not_dvd_of_pos_of_lt (by omega) hk) hp.minimalPeriod_dvd
      · intro he
        apply h
        exact ⟨(k + 1 : ℕ), by exact_mod_cast
          (show (f ^ (k + 1)) a = b by rwa [pow_succ', mul_apply])⟩
  rw [card_cycle]
  change (g ^ r) a = b
  have hp : (f ^ r) a = a := by
    rw [← f.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod f a
  have hs : r - 1 + 1 = r := by omega
  calc
    (g ^ r) a = g ((g ^ (r - 1)) a) := by
      conv_lhs => rw [← hs, pow_succ', mul_apply]
    _ = Equiv.swap a b ((f ^ r) a) := by
      rw [heq _ (by omega)]
      conv_rhs => rw [← hs, pow_succ', mul_apply]
      rfl
    _ = b := by rw [hp, Equiv.swap_apply_left]

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
