/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Theta

/-!
# The ball is the state at the time `θ_r`

Let `h` be the state of a peeling by layers at the time `θ_r`, that is `BallState r h`. The faces of
`h` are those of the ball `B_r`, the darts of its holes are those of the cycles of `B_r`, and the
next dart on a hole is the next dart on the cycle of `B_r`.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T : RootedMap} {h : WithHoles T} {R : List T.Dart → Set T.Face} {c : List T.Dart}
  {d : T.Dart} {r : ℕ}

/-- The end of a hole dart is the origin of a dart of the same hole. -/
theorem IsRegions.exists_origin_eq_target (hr : IsRegions h R) (hc : c ∈ h.holes) (hd : d ∈ c) :
    ∃ e ∈ c, T.origin e = T.target d :=
  ⟨c.formPerm d, List.formPerm_apply_mem_of_mem hd, (hr.simple c hc).origin_formPerm hd⟩

/-- If all the holes are at height at least `r`, every face with a vertex below `r` is revealed. -/
theorem ballFaces_subset (hr : IsRegions h R) (hv : Valid h)
    (ha : ∀ c ∈ h.holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) : T.ballFaces r ⊆ h.faces := by
  rintro F (rfl | ⟨d, rfl, hd⟩)
  · exact hv.external
  · by_contra hn
    obtain ⟨c, hc, hm⟩ := (hr.cover _).mp hn
    rw [← hr.inside_eq hv.external hc] at hm
    rcases mem_cycle_or_isInterior hm with ⟨e, he, ho⟩ | hi
    · have := ha c hc e he
      rw [ho] at this
      omega
    · have := (hr.encloses hv.external hc).height_interior (ha c hc) hi
      omega

namespace BallState

/-- The faces are those of the ball. -/
theorem faces_eq (hb : BallState r h) (hr : IsRegions h R) (hv : Valid h) :
    h.faces = T.ballFaces r :=
  hb.faces.antisymm (ballFaces_subset hr hv hb.above)

/-- The darts of the holes are those of the cycles of the ball. -/
theorem mem_ballDarts_iff (hb : BallState r h) (hr : IsRegions h R) (hv : Valid h) :
    d ∈ T.ballDarts r ↔ OnHole h d := by
  change T.leftFace (T.edge d) ∈ T.ballFaces r ∧ (T.leftFace d ∉ T.ballFaces r ∨
    T.height (T.origin d) = r ∧ T.height (T.target d) = r) ↔ _
  rw [← hb.faces_eq hr hv]
  constructor
  · rintro ⟨hs', hd⟩
    by_cases hs : d ∈ h.sides
    · obtain ⟨h₁, h₂⟩ := hd.resolve_left (not_not.mpr hs)
      by_contra hn
      by_cases hn' : OnHole h (T.edge d)
      · obtain ⟨c, hc, hm⟩ := hn'
        have := (hr.side_iff_opposite_mem hv hc hm).mp hs'
        rw [T.edge_edge] at this
        exact hn ⟨c, hc, this⟩
      · have := hb.glued d ⟨hs, hs', hn, hn'⟩
        omega
    · exact hv.frontier d hs' hs
  · rintro ⟨c, hc, hd⟩
    obtain ⟨e, he, ho⟩ := hr.exists_origin_eq_target hc hd
    exact ⟨hv.right_side c hc d hd, Or.inr ⟨hb.height_eq hc hd, ho ▸ hb.height_eq hc he⟩⟩

/-- Turning around the end of a hole dart, one stays in the region of the hole until one meets a
dart of a hole. -/
theorem turn_mem_region (hr : IsRegions h R) (hc : c ∈ h.holes)
    (hd : T.leftFace d ∈ R c) {k : ℕ} (hk : ∀ m < k, (T.vertex ^ m) (T.face d) ∉ c) :
    T.leftFace ((T.vertex ^ k) (T.face d)) ∈ R c := by
  induction k with
  | zero =>
    change T.leftFace (T.face d) ∈ R c
    rwa [leftFace_face]
  | succ k ih =>
    have hm := ih fun m hm => hk m (hm.trans (Nat.lt_succ_self k))
    rw [pow_succ', Equiv.Perm.mul_apply, vertex_eq_face_edge, leftFace_face]
    by_contra hn
    exact hk k (Nat.lt_succ_self k) ((hr.bound c hc _).mp ⟨hm, hn⟩).1

private theorem exists_turn {x y : T.Dart} (ho : T.origin x = T.origin y) :
    ∃ k : ℕ, (T.vertex ^ k) x = y := by
  have hs : T.vertex.IsCycleOn {z | T.vertex.SameCycle x z} :=
    ⟨T.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
      fun a ha b hb => ha.symm.trans hb⟩
  exact hs.exists_pow_eq' (T.locallyFinite x) (Equiv.Perm.SameCycle.refl _ _)
    (show y ∈ {z | T.vertex.SameCycle x z} from Quotient.exact ho)

/-- **The next dart on a hole is the next dart on the cycle of the ball.** -/
theorem ballNext_eq (hb : BallState r h) (hr : IsRegions h R) (hv : Valid h)
    (hc : c ∈ h.holes) (hd : d ∈ c) : T.ballNext r d = c.formPerm d := by
  have hs := hr.simple c hc
  have hmem := List.formPerm_apply_mem_of_mem hd
  have hori := hs.origin_formPerm hd
  by_cases he : T.edge d ∈ T.ballDarts r
  · rw [RootedMap.ballNext, ite_eq_left he]
    obtain ⟨q, hq, hm⟩ := (hb.mem_ballDarts_iff hr hv).mp he
    have hside : d ∈ h.sides := by simpa only [T.edge_edge] using hv.right_side q hq _ hm
    exact hs.origin_injOn ((hr.side_iff_opposite_mem hv hc hd).mp hside) hmem hori.symm
  · have hec : T.edge d ∉ c := fun hm => he ((hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hm⟩)
    have hreg : T.leftFace d ∈ R c := ((hr.bound c hc d).mpr ⟨hd, hec⟩).1
    have hex : ∃ k : ℕ, (T.vertex ^ k) (T.face d) ∈ T.ballDarts r := by
      obtain ⟨k, hk⟩ := exists_turn ((origin_face_eq_target d).trans hori.symm)
      exact ⟨k, hk ▸ (hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hmem⟩⟩
    rw [RootedMap.ballNext, ite_eq_right he, dite_eq_left hex]
    have hspec := Nat.find_spec hex
    have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
    generalize Nat.find hex = k at hspec hmin ⊢
    have hin := turn_mem_region hr hc hreg (k := k)
      fun m hm hmc => hmin m hm ((hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hmc⟩)
    obtain ⟨q, hq, hkq⟩ := (hb.mem_ballDarts_iff hr hv).mp hspec
    have hns : (T.vertex ^ k) (T.face d) ∉ h.sides := (hr.cover _).mpr ⟨c, hc, hin⟩
    have hkq' : T.edge ((T.vertex ^ k) (T.face d)) ∉ q :=
      fun hm => hns ((hr.side_iff_opposite_mem hv hq hkq).mpr hm)
    have hin' := ((hr.bound q hq _).mpr ⟨hkq, hkq'⟩).1
    have hqc : c = q := by
      by_contra hne
      exact Set.disjoint_left.mp (hr.disjoint c hc q hq hne) hin hin'
    subst hqc
    refine hs.origin_injOn hkq hmem ?_
    have hturn : T.origin ((T.vertex ^ k) (T.face d)) = T.origin (T.face d) :=
      Quotient.sound ((Equiv.Perm.SameCycle.refl T.vertex (T.face d)).pow_left)
    rw [hturn, hori, origin_face_eq_target]

/-- The darts of a hole form an orbit of the successor on the cycles of the ball. -/
theorem orbit_eq (hb : BallState r h) (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) : {e | ∃ k : ℕ, (T.ballNext r)^[k] d = e} = {e | e ∈ c} := by
  have hit (k : ℕ) : (T.ballNext r)^[k] d = (c.formPerm ^ k) d ∧ (c.formPerm ^ k) d ∈ c := by
    induction k with
    | zero => exact ⟨rfl, hd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih.1, pow_succ', Equiv.Perm.mul_apply,
        hb.ballNext_eq hr hv hc ih.2]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  ext e
  constructor
  · rintro ⟨k, rfl⟩
    rw [(hit k).1]
    exact (hit k).2
  · intro he
    obtain ⟨k, hk⟩ := (List.Nodup.isCycleOn_formPerm (hr.simple c hc).nodup).exists_pow_eq'
      (List.finite_toSet c) hd he
    exact ⟨k, (hit k).1.trans hk⟩

/-- **The holes are the cycles of the ball.** -/
theorem holes_eq (hb : BallState r h) (hr : IsRegions h R) (hv : Valid h) :
    {s | s ∈ h.holes.map fun c => {d | d ∈ c}} = T.ballCycles r := by
  ext s
  constructor
  · intro hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (hv.nonempty c hc)
    exact ⟨d, (hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hd⟩, (hb.orbit_eq hr hv hc hd).symm⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨c, hc, hdc⟩ := (hb.mem_ballDarts_iff hr hv).mp hd
    rw [hb.orbit_eq hr hv hc hdc]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩

end BallState

/-- Distinct holes have distinct sets of darts. -/
theorem IsRegions.nodup_dartSets (hr : IsRegions h R) (hv : Valid h) :
    (h.holes.map fun c => {d | d ∈ c}).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine hr.darts_disjoint.imp_of_mem fun {c q} hc _ hcq he => ?_
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (hv.nonempty c hc)
  exact List.disjoint_left.mp hcq hd (he ▸ hd : d ∈ {d | d ∈ q})

end PeelingD2
end PlanarMapsGrowthFragmentations
