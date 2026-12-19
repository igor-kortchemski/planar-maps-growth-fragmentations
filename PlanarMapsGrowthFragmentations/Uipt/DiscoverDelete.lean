/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.PeelingGeometry
import all PercolationLooptrees.Proofs.Shared.PeelingGeometry
import all PercolationLooptrees.Proofs.Shared.PeelingCarrier

/-!
# Locality of root-edge deletion

The new root lies at the original root vertex. Deletion restricts both the paths and the
vertex orbits, so a ball of the remainder can be read inside a ball of the same radius.
-/

@[expose] public section

open Set Function Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.UIPT.DiscoverDelete

open PercolationLooptrees PercolationLooptrees.Peeling
open PercolationLooptrees.Proofs.SubmapPlanar

private theorem swap_mem {D : Type} [DecidableEq D] {S : Set D} {a b d : D}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) : Equiv.swap a b d ∈ S := by
  by_cases h : d = a
  · simpa [h] using hb
  by_cases h' : d = b
  · simpa [h'] using ha
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

private theorem firstReturn_swap {D : Type} [Finite D] [DecidableEq D] (v : Perm D)
    {S : Set D} {a b d : D} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    firstReturn (Equiv.swap a b * v : Perm D) S d =
      Equiv.swap a b (firstReturn v S d) := by
  obtain ⟨k, hk, hS, hmin, hret⟩ := firstReturn_spec (exists_iterate_succ_mem v hd)
  let w := Equiv.swap a b * v
  have he (j : ℕ) (hj : j < k) : (⇑w)^[j] d = (⇑v)^[j] d := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno := hmin (j + 1) (by omega) hj
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        exact hno (by rwa [iterate_succ_apply', h])
      · intro h
        exact hno (by rwa [iterate_succ_apply', h])
  have hek : (⇑w)^[k] d = Equiv.swap a b ((⇑v)^[k] d) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [iterate_succ_apply', iterate_succ_apply', he j (by omega)]
    rfl
  rw [hret, ← hek]
  apply firstReturn_eq_iterate hk
  · rw [hek]
    exact swap_mem ha hb hS
  · intro j hj hjk
    rw [he j hjk]
    exact hmin j hj hjk

theorem perm_vertex_iff {D : Type} [Finite D] (v : Perm D) {d e : D} :
    (∃ k : ℕ, (⇑v)^[k] d = e) ↔ v.SameCycle d e := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [Equiv.Perm.coe_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa [Equiv.Perm.coe_pow] using hk⟩

private def deletedOnAll {D : Type} [DecidableEq D] (M : AMap D) : AMap D :=
  ⟨M.edge, delV M, M.edge (M.face (M.face M.root))⟩

private theorem deleted_sameCycle {D : Type} [Finite D] [DecidableEq D] (M : AMap D)
    {a b : D} (h : (delV M).SameCycle a b) : M.vertex.SameCycle a b := by
  have step (d : D) : M.vertex.SameCycle d (delV M d) := by
    let v := Equiv.swap M.root (M.vertex M.root) * M.vertex
    have hv : M.vertex.SameCycle d (v d) :=
      SwapOrbit.sameCycle_step_swapMul_same (sameCycle_apply_right.mpr (.refl _ _)) d
    have he : M.vertex.SameCycle (M.edge M.root) (M.face M.root) :=
      sameCycle_apply_right.mpr (.refl _ _)
    change M.vertex.SameCycle d (Equiv.swap (M.edge M.root) (M.face M.root) (v d))
    by_cases h₁ : v d = M.edge M.root
    · rw [h₁, Equiv.swap_apply_left]
      exact (h₁ ▸ hv).trans he
    by_cases h₂ : v d = M.face M.root
    · rw [h₂, Equiv.swap_apply_right]
      exact (h₂ ▸ hv).trans he.symm
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact .refl _ _
  | succ k ih => simpa only [pow_succ', mul_apply] using ih.trans (step ((delV M ^ k) a))

private theorem deleted_reach {D : Type} [Finite D] [DecidableEq D] {M : AMap D}
    (h : DelHyp M) (n : ℕ) :
    (deletedOnAll M).toDartMap.reach n ⊆ M.toDartMap.reach n := by
  let Z := deletedOnAll M
  have hroot : M.vertex Z.root = M.root := h.face3
  have hv {x y : D} (hxy : Z.toDartMap.SameVertex x y) : M.toDartMap.SameVertex x y :=
    (perm_vertex_iff M.vertex).mpr
      (deleted_sameCycle M ((perm_vertex_iff (delV M)).mp hxy))
  induction n with
  | zero =>
    intro d hd
    obtain ⟨_, ρ, hρ, hdv⟩ := (mem_reach_zero _ _).mp hd
    have hr : Z.root = ρ := Option.some.inj hρ
    subst ρ
    have he : M.vertex.SameCycle M.root Z.root := by
      rw [← hroot]
      exact sameCycle_apply_left.mpr (.refl _ _)
    exact (mem_reach_zero _ _).mpr
      ⟨trivial, M.root, rfl,
        (perm_vertex_iff M.vertex).mpr (he.trans ((perm_vertex_iff M.vertex).mp (hv hdv)))⟩
  | succ n ih =>
    intro d hd
    apply (mem_reach_succ _ _ _).mpr
    rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨_, e, he, hdv⟩
    · exact Or.inl (ih hd)
    · exact Or.inr ⟨trivial, e, ih he, hv hdv⟩

private theorem deleted_keep {D : Type} [Finite D] [DecidableEq D] {M : AMap D}
    (h : DelHyp M) (n : ℕ) :
    (deletedOnAll M).toDartMap.reach n ⊆ {d | dP M d} := by
  let Z := deletedOnAll M
  have hv {x y : D} (hx : dP M x) (hxy : Z.toDartMap.SameVertex x y) : dP M y := by
    obtain ⟨k, hk⟩ := hxy
    subst y
    induction k with
    | zero => exact hx
    | succ k ih =>
      change dP M ((⇑(delV M))^[k + 1] x)
      rw [iterate_succ_apply']
      exact (dP_delV h _).2 ih
  induction n with
  | zero =>
    intro d hd
    obtain ⟨_, ρ, hρ, hdv⟩ := (mem_reach_zero _ _).mp hd
    have hr : Z.root = ρ := Option.some.inj hρ
    subst ρ
    exact hv (dP_root' h) hdv
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨_, e, he, hdv⟩
    · exact ih hd
    · exact hv ((dP_edge h _).2 (ih he)) hdv

theorem root_reach {D : Type} (M : AMap D) : M.root ∈ M.toDartMap.reach 0 :=
  ⟨trivial, M.root, rfl, 0, rfl⟩

private theorem vertex_reach_zero {D : Type} (M : AMap D) :
    M.vertex M.root ∈ M.toDartMap.reach 0 :=
  ⟨trivial, M.root, rfl, 1, rfl⟩

theorem face_reach {D : Type} (M : AMap D) {n : ℕ} {d : D}
    (hd : d ∈ M.toDartMap.reach n) : M.face d ∈ M.toDartMap.reach (n + 1) :=
  (mem_reach_succ _ _ _).mpr (Or.inr ⟨trivial, d, hd, 1, rfl⟩)

theorem reach_ball_mem {D : Type} (M : AMap D) {R n : ℕ} {d : D}
    (hn : n < R) (hd : d ∈ M.toDartMap.reach n) : d ∈ M.toDartMap.ballDarts R :=
  ⟨trivial, n, hn, Or.inl hd⟩

theorem edge_ball_mem {D : Type} {M : AMap D} (hi : ∀ d, M.edge (M.edge d) = d)
    {R n : ℕ} {d : D} (hn : n < R) (hd : d ∈ M.toDartMap.reach n) :
    M.edge d ∈ M.toDartMap.ballDarts R :=
  ⟨trivial, n, hn, Or.inr (by simpa only [AMap.toDartMap, hi] using hd)⟩

theorem closed_ball {D : Type} {M : AMap D} (hi : ∀ d, M.edge (M.edge d) = d)
    [Finite D] (R : ℕ) : (M.toDartMap.ball R).IsClosed :=
  (show M.toDartMap.IsClosed from ⟨fun _ _ => trivial, fun _ _ => trivial,
    fun d _ => hi d, fun _ _ => trivial⟩).ball R

private theorem deleted_view_ball {D : Type} [Finite D] [DecidableEq D] {M : AMap D}
    (h : DelHyp M) {r R : ℕ} (hr : r ≤ R) :
    (((deletedOnAll M).toDartMap.restrict (M.toDartMap.ballDarts R)
      (some (deletedOnAll M).root)).ball r).IsIsomorphic ((del h).toDartMap.ball r) := by
  let Z := deletedOnAll M
  let K : Set D := {d | dP M d}
  let _ : Nonempty D := ⟨M.root⟩
  let _ : Nonempty {d // dP M d} := ⟨(del h).root⟩
  have hk : (del h).toDartMap.IsIsomorphic (Z.toDartMap.restrict K (some Z.root)) := by
    refine ⟨Subtype.val, ⟨fun d _ => d.property, fun _ _ _ _ h => Subtype.ext h,
      fun d hd => ⟨⟨d, hd⟩, trivial, rfl⟩⟩, rfl, ?_⟩
    intro d _
    refine ⟨rfl, ?_, rfl⟩
    change delV M d.val = firstReturn (delV M) K d.val
    symm
    exact firstReturn_eq_iterate (k := 1) (by omega)
      (show dP M (delV M d.val) from (dP_delV h _).2 d.property) (by omega)
  have hc : (del h).toDartMap.IsClosed :=
    ⟨fun _ _ => trivial, fun _ _ => trivial,
      fun d _ => Subtype.ext (h.inv d.val), fun _ _ => trivial⟩
  have h₁ := restrict_ball Z (M.toDartMap.ballDarts R)
    (fun d hd => (closed_ball h.inv R).edge_mem d hd) h.inv
    (fun n hn d hd => reach_ball_mem M (lt_of_lt_of_le hn hr) (deleted_reach h n hd))
  have h₂ := restrict_ball Z K (fun d hd => (dP_edge h d).2 hd) h.inv (r := r)
    (fun n _ => deleted_keep h n)
  exact h₁.trans (((hk.ball hc r).trans h₂).symm (hc.ball r))

private theorem firstReturn_one {D : Type} {v : D → D} {S : Set D} {d : D} (h : v d ∈ S) :
    firstReturn v S d = v d := firstReturn_eq_iterate (k := 1) (by omega) h (by omega)

theorem face_comm {D E : Type} {M : AMap D} {N : AMap E} {R : ℕ}
    {f : D → E} (hc : ∀ d ∈ M.toDartMap.ballDarts R,
      f (M.edge d) = N.edge (f d) ∧
        f ((M.toDartMap.ball R).vertex d) = (N.toDartMap.ball R).vertex (f d))
    {d : D} (hd : d ∈ M.toDartMap.ballDarts R)
    (he : M.edge d ∈ M.toDartMap.ballDarts R)
    (hv : M.face d ∈ M.toDartMap.ballDarts R)
    (hv' : N.face (f d) ∈ N.toDartMap.ballDarts R) :
    f (M.face d) = N.face (f d) := by
  have hh := (hc (M.edge d) he).2
  change f (firstReturn M.vertex (M.toDartMap.ballDarts R) (M.edge d)) = _
    at hh
  rw [firstReturn_one (v := M.vertex) hv, hc d hd |>.1] at hh
  change f (M.face d) = firstReturn N.vertex (N.toDartMap.ballDarts R) (N.edge (f d)) at hh
  rwa [firstReturn_one (v := N.vertex) hv'] at hh

/-- Deleting the root edge in the discovery geometry preserves finite ball agreement. -/
theorem ball_iso_del {D E : Type} [Finite D] [Finite E] [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} (hM : DelHyp M) (hN : DelHyp N) {r R : ℕ}
    (hr : r ≤ R) (hR : 3 ≤ R)
    (h : (M.toDartMap.ball R).IsIsomorphic (N.toDartMap.ball R)) :
    ((del hM).toDartMap.ball r).IsIsomorphic ((del hN).toDartMap.ball r) := by
  let PM := M.toDartMap.ballDarts R
  let PN := N.toDartMap.ballDarts R
  let ZM := deletedOnAll M
  let ZN := deletedOnAll N
  let AM := ZM.toDartMap.restrict PM (some ZM.root)
  let AN := ZN.toDartMap.restrict PN (some ZN.root)
  let _ : Nonempty D := ⟨M.root⟩
  obtain ⟨f, hf, hroot, hcomm⟩ := h
  have h0 : R ≠ 0 := by omega
  have hρ : f M.root = N.root := by
    simpa only [DartMap.ball, DartMap.restrict, ite_eq_right h0, AMap.toDartMap,
      Option.map_some, Option.some.injEq] using hroot
  have hpatch {X : Type} {A : AMap X} (ha : ∀ d, A.edge (A.edge d) = d) :
      A.root ∈ A.toDartMap.ballDarts R ∧ A.edge A.root ∈ A.toDartMap.ballDarts R ∧
      A.vertex A.root ∈ A.toDartMap.ballDarts R ∧
      A.face A.root ∈ A.toDartMap.ballDarts R ∧
      A.edge (A.face A.root) ∈ A.toDartMap.ballDarts R ∧
      A.face (A.face A.root) ∈ A.toDartMap.ballDarts R :=
    ⟨reach_ball_mem A (by omega) (root_reach A),
      edge_ball_mem ha (by omega) (root_reach A),
      reach_ball_mem A (by omega) (vertex_reach_zero A),
      reach_ball_mem A (by omega) (face_reach A (root_reach A)),
      edge_ball_mem ha (by omega) (face_reach A (root_reach A)),
      reach_ball_mem A (by omega) (face_reach A (face_reach A (root_reach A)))⟩
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩ := hpatch hM.inv
  obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5⟩ := hpatch hN.inv
  have ha : f (M.edge M.root) = N.edge N.root := ((hcomm _ hm0).1).trans (congrArg N.edge hρ)
  have hv : f (M.vertex M.root) = N.vertex N.root := by
    have hh := (hcomm _ hm0).2.1
    change f (firstReturn M.vertex PM M.root) = firstReturn N.vertex PN (f M.root) at hh
    rwa [hρ, firstReturn_one hm2, firstReturn_one hn2] at hh
  have hc (d : D) (hd : d ∈ PM) :
      f (M.edge d) = N.edge (f d) ∧
        f ((M.toDartMap.ball R).vertex d) = (N.toDartMap.ball R).vertex (f d) :=
    ⟨(hcomm d hd).1, (hcomm d hd).2.1⟩
  have hφ : f (M.face M.root) = N.face N.root := by
    apply (face_comm hc hm0 hm1 hm3 ?_).trans (congrArg N.face hρ)
    rwa [hρ]
  have hφ₂ : f (M.face (M.face M.root)) = N.face (N.face N.root) := by
    apply (face_comm hc hm3 hm4 hm5 ?_).trans (congrArg N.face hφ)
    rwa [hφ]
  have hZ : f ZM.root = ZN.root := ((hcomm _ hm5).1).trans (congrArg N.edge hφ₂)
  have hin : ZM.root ∈ PM := edge_ball_mem hM.inv (by omega)
    (face_reach M (face_reach M (root_reach M)))
  have hclosed : AM.IsClosed := by
    refine ⟨?_, fun d hd => (closed_ball hM.inv R).edge_mem d hd,
      fun d _ => hM.inv d, fun d hd => ?_⟩
    · intro d hd
      exact (Option.some.inj hd) ▸ hin
    · exact firstReturn_mem (delV M) hd
  have hi : AM.IsIsomorphic AN := by
    refine ⟨f, hf, congrArg some hZ, ?_⟩
    intro d hd
    refine ⟨(hcomm d hd).1, ?_, rfl⟩
    change f (firstReturn (delV M) PM d) = firstReturn (delV N) PN (f d)
    rw [delV, firstReturn_swap _ hm1 hm3 hd, firstReturn_swap _ hm0 hm2 hd,
      delV, firstReturn_swap _ hn1 hn3 (hf.mapsTo hd),
      firstReturn_swap _ hn0 hn2 (hf.mapsTo hd)]
    have hmap {a b x : D} (h₁ : a ∈ PM) (h₂ : b ∈ PM) (hx : x ∈ PM) :
        f (Equiv.swap a b x) = Equiv.swap (f a) (f b) (f x) := by
      by_cases hxa : x = a
      · simp [hxa]
      by_cases hxb : x = b
      · simp [hxb]
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne
        (fun h => hxa (hf.injOn hx h₁ h)) (fun h => hxb (hf.injOn hx h₂ h))]
    have hfr : firstReturn M.vertex PM d ∈ PM := firstReturn_mem M.vertex hd
    rw [hmap hm1 hm3 (swap_mem hm0 hm2 hfr), hmap hm0 hm2 hfr, ha, hφ, hρ, hv]
    exact congrArg (fun x => Equiv.swap (N.edge N.root) (N.face N.root)
      (Equiv.swap N.root (N.vertex N.root) x)) (hcomm d hd).2.1
  exact ((deleted_view_ball hM hr).symm (hclosed.ball r)).trans
    ((hi.ball hclosed r).trans (deleted_view_ball hN hr))

end PlanarMapsGrowthFragmentations.UIPT.DiscoverDelete
