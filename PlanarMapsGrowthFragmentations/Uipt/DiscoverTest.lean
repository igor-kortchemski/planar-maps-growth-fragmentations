/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.DiscoverDelete
public import PercolationLooptrees.Proofs.Shared.Peeling
import all PercolationLooptrees.Proofs.Shared.BallIso
import all PercolationLooptrees.Proofs.Shared.Peeling
import all PercolationLooptrees.Proofs.Shared.PeelingGeometry

/-!
# Detecting a discovery in a finite ball
-/

@[expose] public section

open Set Function Equiv
open scoped Classical

namespace PlanarMapsGrowthFragmentations.UIPT.DiscoverTest

open PercolationLooptrees PercolationLooptrees.Peeling
open PercolationLooptrees.Proofs.SubmapPlanar
open PlanarMapsGrowthFragmentations.UIPT.DiscoverDelete

private theorem external_iff {D : Type} [Finite D] (M : AMap D)
    {p : ℕ} (hp : M.perim = p) (d : D) :
    M.IsExt d ↔ ∃ k < p, (⇑M.face)^[k] (M.edge M.root) = d := by
  have he : minimalPeriod M.face (M.edge M.root) = p :=
    (card_cycle_eq_minimalPeriod M.face (M.edge M.root)).symm.trans hp
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hpos := minimalPeriod_pos_of_mem_periodicPts
      (M.face.injective.mem_periodicPts (M.edge M.root))
    refine ⟨k % p, Nat.mod_lt _ (he ▸ hpos), ?_⟩
    rw [← he, iterate_mod_minimalPeriod_eq, M.face.iterate_eq_pow, hk]
  · rintro ⟨k, -, hk⟩
    exact ⟨k, by simpa only [M.face.iterate_eq_pow, zpow_natCast] using hk⟩

private theorem iterate_face_reach {D : Type} (M : AMap D) {n : ℕ} {d : D}
    (hd : d ∈ M.toDartMap.reach n) (k : ℕ) :
    (⇑M.face)^[k] d ∈ M.toDartMap.reach (n + k) := by
  induction k with
  | zero => exact hd
  | succ k ih => simpa only [Nat.add_succ, iterate_succ_apply'] using face_reach M ih

/-- A ball containing the boundary walk and the root triangle decides whether the third vertex
of the root triangle is interior. -/
theorem discovery_iff {D E : Type} [Finite D] [Finite E]
    {M : AMap D} {N : AMap E} (hM : M.Valid) {p R : ℕ}
    (hpM : M.perim = p) (hpN : N.perim = p) (hR : p + 3 ≤ R)
    (h : (M.toDartMap.ball R).IsIsomorphic (N.toDartMap.ball R)) :
    (¬ M.IsExt M.root ∧ M.VInner) ↔ (¬ N.IsExt N.root ∧ N.VInner) := by
  obtain ⟨f, hf, hr, hc⟩ := h
  have hR₀ : R ≠ 0 := by omega
  have hr' : f M.root = N.root := by
    simpa only [DartMap.ball, DartMap.restrict, ite_eq_right hR₀, AMap.toDartMap,
      Option.map_some, Option.some.injEq] using hr
  have hclosed := closed_ball hM.1 R
  let PM := M.toDartMap.ballDarts R
  let PN := N.toDartMap.ballDarts R
  have hva {d e : D} (hd : d ∈ PM) (he : e ∈ PM) :
      M.vertex.SameCycle d e ↔ N.vertex.SameCycle (f d) (f e) := by
    rw [← perm_vertex_iff, ← perm_vertex_iff]
    change M.toDartMap.SameVertex d e ↔ N.toDartMap.SameVertex (f d) (f e)
    rw [← restrict_sameVertex M PM hd he, ← restrict_sameVertex N PN
      (hf.mapsTo hd) (hf.mapsTo he)]
    change (M.toDartMap.ball R).SameVertex d e ↔
      (N.toDartMap.ball R).SameVertex (f d) (f e)
    exact ⟨PercolationLooptrees.Proofs.BallIso.map_sameVertex hc hclosed hd,
      PercolationLooptrees.Proofs.BallIso.sameVertex_of_map hf hc hclosed hd he⟩
  have hrootM : M.root ∈ PM := reach_ball_mem M (by omega) (root_reach M)
  have he' : f (M.edge M.root) = N.edge N.root :=
    ((hc _ hrootM).1).trans (congrArg N.edge hr')
  have path {d : D} {e : E} (i k : ℕ) (hd : d ∈ M.toDartMap.reach i)
      (he : e ∈ N.toDartMap.reach i) (hde : f d = e) (hk : i + k < R) :
      f ((⇑M.face)^[k] d) = (⇑N.face)^[k] e := by
    induction k with
    | zero => exact hde
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      have hm := iterate_face_reach M hd k
      have hn := iterate_face_reach N he k
      have hk' : i + k < R := by omega
      refine (face_comm (fun d hd => ⟨(hc d hd).1, (hc d hd).2.1⟩)
        (reach_ball_mem M hk' hm) (edge_ball_mem hM.1 hk' hm)
        (reach_ball_mem M (by omega) (face_reach M hm)) ?_).trans
          (congrArg N.face (ih hk'))
      rw [ih hk']
      exact reach_ball_mem N (by omega) (face_reach N hn)
  have extReach {X : Type} (A : AMap X) :
      A.edge A.root ∈ A.toDartMap.reach 1 :=
    (mem_reach_succ _ _ _).mpr (Or.inr ⟨trivial, A.root, root_reach A, 0, rfl⟩)
  have extMap (k : ℕ) (hk : k < p) :
      f ((⇑M.face)^[k] (M.edge M.root)) = (⇑N.face)^[k] (N.edge N.root) :=
    path 1 k (extReach M) (extReach N) he' (by omega)
  have hdM (k : ℕ) (hk : k < p) : (⇑M.face)^[k] (M.edge M.root) ∈ PM :=
    reach_ball_mem M (by omega) (iterate_face_reach M (extReach M) k)
  have hnr : M.IsExt M.root ↔ N.IsExt N.root := by
    rw [external_iff M hpM, external_iff N hpN]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    rw [← extMap k hk, ← hr']
    exact ⟨congrArg f, hf.injOn (hdM k hk) hrootM⟩
  have hthird : f (M.face (M.face M.root)) = N.face (N.face N.root) :=
    path 0 2 (root_reach M) (root_reach N) hr' (by omega)
  have hthirdM : M.face (M.face M.root) ∈ PM :=
    reach_ball_mem M (by omega) (face_reach M (face_reach M (root_reach M)))
  have inner_iff {X : Type} [Finite X] (A : AMap X) (hp : A.perim = p) :
      A.VInner ↔ ∀ k < p,
        ¬ A.vertex.SameCycle (A.face (A.face A.root)) ((⇑A.face)^[k] (A.edge A.root)) := by
    constructor
    · intro h k hk
      exact h _ ((external_iff A hp _).mpr ⟨k, hk, rfl⟩)
    · intro h d hd
      obtain ⟨k, hk, rfl⟩ := (external_iff A hp d).mp hd
      exact h k hk
  refine and_congr hnr.not ?_
  rw [inner_iff M hpM, inner_iff N hpN]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  rw [← extMap k hk, ← hthird]
  exact (hva hthirdM (hdM k hk)).not

end PlanarMapsGrowthFragmentations.UIPT.DiscoverTest
