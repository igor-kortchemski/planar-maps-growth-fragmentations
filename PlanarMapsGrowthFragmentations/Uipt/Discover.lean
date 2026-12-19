/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.DiscoverTest
public import PercolationLooptrees.Proofs.Shared.CapBall
import all PercolationLooptrees.Proofs.Shared.Peeling
import all PercolationLooptrees.Proofs.Shared.PeelingGeometry

/-!
# Successive discoveries and the inverse insertions
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.UIPT.Discover

open BGW.RandomMaps PercolationLooptrees PercolationLooptrees.Peeling

/-- All finite triangulations of a fixed perimeter, indexed by interior vertex count. -/
abbrev Census (p : ℕ) := Σ n, SimpleBoundaryTriangulation n p

/-- The representative ball of a finite census element. -/
noncomputable def ball {p : ℕ} (T : Census p) (r : ℕ) : DartMap (Fin (2 * T.2.1.1.1)) Unit :=
  (rep T.2.1.1).toDartMap.ball r

/-- Insert the root edge whose removal discovers a vertex of the remainder's boundary. -/
noncomputable def insert {p : ℕ} (hp : 1 ≤ p) (T : Census (p + 1)) : Census p :=
  ⟨T.1 + 1, rootPeelEquiv hp (Sum.inl ⟨T.2, Nat.succ_ne_zero _⟩)⟩

/-- Read the discovery branch of the exact root peeling decomposition. -/
noncomputable def step {p : ℕ} (hp : 1 ≤ p) (T : Census p) : Option (Census (p + 1)) :=
  match (rootPeelEquiv hp).symm T.2 with
  | Sum.inl U => some ⟨T.1 - 1, U.1⟩
  | Sum.inr _ => none

/-- A successful discovery inverts insertion. -/
theorem step_eq_some {p : ℕ} (hp : 1 ≤ p) (T : Census p) (U : Census (p + 1)) :
    step hp T = some U ↔ T = insert hp U := by
  constructor
  · rcases T with ⟨n, T⟩
    unfold step
    split
    · next V he =>
      rintro huu
      obtain rfl := Option.some.inj huu
      obtain ⟨V, hV⟩ := V
      cases n with
      | zero => exact (hV rfl).elim
      | succ n =>
        have ht := congrArg (rootPeelEquiv hp) he
        rw [Equiv.apply_symm_apply] at ht
        exact congrArg (Sigma.mk (n + 1)) ht
    · simp
  · rintro rfl
    rcases U with ⟨n, U⟩
    unfold step insert
    rw [Equiv.symm_apply_apply]
    rfl

private theorem insert_geom {p : ℕ} (hp : 1 ≤ p) (U : Census (p + 1)) :
    let M := sRep (insert hp U).2
    ¬ M.IsExt M.root ∧ M.VInner := by
  let V := sRep U.2
  have h12 := V.t12_of_perim (by rw [sRep_perim]; omega)
  have he := rootPeelEquiv_inl_aiso (j := U.1 + 1) hp ⟨U.2, Nat.succ_ne_zero U.1⟩
  change AIso (sRep (insert hp U).2) (ins V) at he
  refine ⟨?_, he.vInner_iff.mpr ((ins_vInner_iff h12).mpr ?_)⟩
  · intro hx
    obtain ⟨f, ha, hv, hr⟩ := he
    have hh := (iso_isExt ha hv hr _).mpr hx
    rw [hr] at hh
    rcases (ins_isExt h12 _).mp hh with hh | ⟨x, hx, _⟩
    · cases hh
    · cases hx
  · intro x hx hne hcyc
    exact hne (((V.simple_iff).mp (sRep_simple U.2)) _ _ V.isExt_t2 hx hcyc).symm

private theorem geom_step {p : ℕ} (hp : 1 ≤ p) (T : Census p)
    (hr : ¬ (sRep T.2).IsExt (sRep T.2).root) (hv : (sRep T.2).VInner) :
    ∃ U, step hp T = some U := by
  obtain ⟨D, _, _, M, hm, hs, ht, hperim, hinner, hi⟩ :=
    decomp_A (sRep_valid T.2) (sRep_simple T.2) (sRep_tri T.2) hr hv
  rw [sRep_perim] at hperim
  rw [sRep_inner] at hinner
  have hn : T.1 ≠ 0 := by omega
  have hj : M.inner = T.1 - 1 := by omega
  let U := mkSBT M hm hs hperim ht hj
  let V : {_V : SimpleBoundaryTriangulation (T.1 - 1) (p + 1) // T.1 ≠ 0} := ⟨U, hn⟩
  have hU : AIso (sRep U) M := aiso_sRep_mkSBT hm hs hperim ht hj
  have he : rootPeelEquiv hp (Sum.inl V) = T.2 :=
    (sRep_aiso_iff _ _).mp ((rootPeelEquiv_inl_aiso hp V).trans ((ins_aiso hU).trans hi))
  refine ⟨⟨T.1 - 1, U⟩, ?_⟩
  unfold step
  rw [← he, Equiv.symm_apply_apply]

private theorem step_del {p : ℕ} (hp : 1 ≤ p) (T : Census p) (U : Census (p + 1))
    (h : step hp T = some U) :
    ∃ hT : DelHyp (sRep T.2), AIso (del hT) (sRep U.2) := by
  obtain rfl := (step_eq_some hp T U).mp h
  have hr := (insert_geom hp U).1
  let hT := DelHyp.of (sRep_valid (insert hp U).2) (sRep_tri (insert hp U).2) hr
  refine ⟨hT, ins_cancel (del_valid hT (sRep_valid _)).1 (sRep_inv U.2) (del_t12 hT) ?_ ?_⟩
  · exact (sRep U.2).t12_of_perim (by rw [sRep_perim]; omega)
  · exact (ins_del_aiso hT).trans
      (rootPeelEquiv_inl_aiso (j := U.1 + 1) hp ⟨U.2, Nat.succ_ne_zero U.1⟩)

/-- One discovery, including the decision whether it succeeds, is determined by the larger
input ball. -/
theorem step_local {p r R : ℕ} (hp : 1 ≤ p) (hr : r ≤ R) (hR : p + 3 ≤ R)
    (T U : Census p) (h : (ball T R).IsIsomorphic (ball U R)) :
    (step hp T = none ∧ step hp U = none) ∨
      ∃ V W, step hp T = some V ∧ step hp U = some W ∧
        (ball V r).IsIsomorphic (ball W r) := by
  have hgeom := DiscoverTest.discovery_iff (sRep_valid T.2)
    (sRep_perim T.2) (sRep_perim U.2) hR h
  by_cases ht : ¬ (sRep T.2).IsExt (sRep T.2).root ∧ (sRep T.2).VInner
  · obtain ⟨V, hV⟩ := geom_step hp T ht.1 ht.2
    obtain ⟨W, hW⟩ := geom_step hp U (hgeom.mp ht).1 (hgeom.mp ht).2
    obtain ⟨hT, heT⟩ := step_del hp T V hV
    obtain ⟨hU, heU⟩ := step_del hp U W hW
    let _ : Nonempty {d // dP (sRep T.2) d} := ⟨(del hT).root⟩
    have hV' := aiso_ball (del_valid hT (sRep_valid T.2)) heT r
    have hW' := aiso_ball (del_valid hU (sRep_valid U.2)) heU r
    exact Or.inr ⟨V, W, hV, hW,
      (hV'.symm (map_closed _ (del_valid hT (sRep_valid T.2)) |>.ball r)).trans
        ((DiscoverDelete.ball_iso_del hT hU hr (by omega) h).trans hW')⟩
  · have hn (X : Census p)
        (hn' : ¬ (¬ (sRep X.2).IsExt (sRep X.2).root ∧ (sRep X.2).VInner)) :
        step hp X = none := by
      cases hx : step hp X with
      | none => rfl
      | some Y =>
        obtain rfl := (step_eq_some hp X Y).mp hx
        exact (hn' (insert_geom hp Y)).elim
    exact Or.inl ⟨hn T ht, hn U (fun h => ht (hgeom.mpr h))⟩

/-- Perform `k` consecutive root discoveries. -/
noncomputable def iterate {p : ℕ} (hp : 1 ≤ p) :
    (k : ℕ) → Census p → Option (Census (p + k))
  | 0, T => some T
  | k + 1, T => (iterate hp k T).bind (step (by omega))

/-- Undo `k` consecutive successful discoveries. -/
noncomputable def insertIterate {p : ℕ} (hp : 1 ≤ p) : (k : ℕ) → Census (p + k) → Census p
  | 0, U => U
  | k + 1, U => insertIterate hp k (insert (by omega) U)

/-- Iterated insertion adds exactly one interior vertex per step. -/
theorem insertIterate_volume {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (U : Census (p + k)) :
    (insertIterate hp k U).1 = U.1 + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [insertIterate, ih]
    change U.1 + 1 + k = U.1 + (k + 1)
    omega

/-- Successful iterated discovery is inverse to iterated insertion. -/
theorem iterate_eq_some {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (T : Census p) (U : Census (p + k)) :
    iterate hp k T = some U ↔ T = insertIterate hp k U := by
  induction k with
  | zero => simp [iterate, insertIterate]
  | succ k ih =>
    rw [iterate, insertIterate, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨V, hV, hU⟩
      exact ((ih V).mp hV).trans (congrArg (insertIterate hp k) ((step_eq_some _ V U).mp hU))
    · intro h
      exact ⟨_, (ih _).mpr h, (step_eq_some _ _ U).mpr rfl⟩

/-- A uniform radius suffices to decide the entire sequence and to recover a ball of the
remainder upon success. -/
theorem iterate_local {p k R : ℕ} (hp : 1 ≤ p) (hR : p + k + 3 ≤ R)
    (T U : Census p) (h : (ball T R).IsIsomorphic (ball U R)) :
    (iterate hp k T = none ∧ iterate hp k U = none) ∨
      ∃ V W, iterate hp k T = some V ∧ iterate hp k U = some W ∧
        (ball V R).IsIsomorphic (ball W R) := by
  induction k with
  | zero => exact Or.inr ⟨T, U, rfl, rfl, h⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hT, hU⟩ | ⟨V, W, hV, hW, hvw⟩
    · exact Or.inl ⟨by simp [iterate, hT], by simp [iterate, hU]⟩
    · simp only [iterate, hV, hW, Option.bind_some]
      exact step_local (by omega) le_rfl (by omega) V W hvw

private theorem finite_index {p n : ℕ} (T : Census p) (h : T.1 = n) :
    ∃ U : SimpleBoundaryTriangulation n p, (⟨n, U⟩ : Census p) = T := by
  rcases T with ⟨j, T⟩
  change j = n at h
  subst j
  exact ⟨T, rfl⟩

/-- At fixed input volume, the observation fibres of the successful discovery branch
are in bijection with the corresponding fibres in the remainder census. -/
@[no_expose] noncomputable def observationEquiv {p : ℕ} (hp : 1 ≤ p) (n k : ℕ) {B : Type*}
    (obs : Census (p + k) → B) (b : B) :
    {T : SimpleBoundaryTriangulation (n + k) p //
      (iterate hp k ⟨n + k, T⟩).map obs = some b} ≃
      {U : SimpleBoundaryTriangulation n (p + k) // obs ⟨n, U⟩ = b} := by
  classical
  let source (U : SimpleBoundaryTriangulation n (p + k)) :=
    insertIterate hp k ⟨n, U⟩
  let X (U : SimpleBoundaryTriangulation n (p + k)) :=
    (finite_index (source U) (insertIterate_volume hp k ⟨n, U⟩)).choose
  have hx (U : SimpleBoundaryTriangulation n (p + k)) :
      iterate hp k ⟨n + k, X U⟩ = some ⟨n, U⟩ :=
    (iterate_eq_some hp k _ _).mpr
      (finite_index (source U) (insertIterate_volume hp k ⟨n, U⟩)).choose_spec
  apply Equiv.symm
  let F (U : {U : SimpleBoundaryTriangulation n (p + k) // obs ⟨n, U⟩ = b}) :
      {T : SimpleBoundaryTriangulation (n + k) p //
        (iterate hp k ⟨n + k, T⟩).map obs = some b} :=
    ⟨X U.val, by rw [hx]; exact congrArg some U.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro U V huv
    have he := congrArg (fun T => iterate hp k ⟨n + k, T.val⟩) huv
    change iterate hp k ⟨n + k, X U.val⟩ = iterate hp k ⟨n + k, X V.val⟩ at he
    rw [hx, hx] at he
    exact Subtype.ext (Sigma.mk.inj_iff.mp (Option.some.inj he)).2.eq
  · intro T
    have ht := T.property
    cases he : iterate hp k ⟨n + k, T.val⟩ with
    | none => rw [he] at ht; cases ht
    | some U =>
      have hi := (iterate_eq_some hp k _ _).mp he
      have hvol : U.1 = n := by
        have hn := congrArg Sigma.fst hi
        rw [insertIterate_volume] at hn
        exact (Nat.add_right_cancel hn).symm
      obtain ⟨V, rfl⟩ := finite_index U hvol
      rw [he] at ht
      refine ⟨⟨V, Option.some.inj ht⟩, Subtype.ext ?_⟩
      change X V = T.val
      have hi' := (iterate_eq_some hp k _ _).mp (hx V)
      exact (Sigma.mk.inj_iff.mp (hi'.trans hi.symm)).2.eq

private theorem wellFormed {p : ℕ} (T : Census p) : (rep T.2.1.1).toDartMap.IsWellFormed :=
  DartMap.ofRawMap_isWellFormed _ _

/-- An isomorphism of representative balls restricts to any smaller radius. -/
theorem ball_mono {p r R : ℕ} (hr : r ≤ R) {T U : Census p}
    (h : (ball T R).IsIsomorphic (ball U R)) : (ball T r).IsIsomorphic (ball U r) := by
  let _ : Nonempty (Fin (2 * T.2.1.1.1)) := ⟨(rep T.2.1.1).root⟩
  have hw := wellFormed T
  have hu := wellFormed U
  exact ((DartMap.ball_ball_isIsomorphic hw hr).symm (hw.isClosed.ball R |>.ball r)).trans
    ((h.ball (hw.isClosed.ball R) r).trans (DartMap.ball_ball_isIsomorphic hu hr))

end PlanarMapsGrowthFragmentations.UIPT.Discover
