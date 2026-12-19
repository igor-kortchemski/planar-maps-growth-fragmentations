/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo
public import Mathlib.Order.DirectedInverseSystem

/-!
# The direct limit of compatible balls
-/

@[expose] public section

open Set Function

namespace PlanarMapsGrowthFragmentations.UIPT

open RootedMap

namespace DartLimit

variable {T : ℕ → RootedMap} (f : ∀ i, BallIso (i + 1) (T i) (T (i + 1)))

private abbrev Stage (T : ℕ → RootedMap) (i : ℕ) := ↥(near (T i) i)

private def step {i : ℕ} (d : Stage T i) : Stage T (i + 1) :=
  ⟨(f i).darts d, (f i).bij.mapsTo (d.property.trans (Nat.le_succ i))⟩

private def transition (i j : ℕ) (h : i ≤ j) (d : Stage T i) : Stage T j :=
  Nat.leRecOn h (step f) d

private theorem transition_self (i : ℕ) (d : Stage T i) :
    transition f i i le_rfl d = d := Nat.leRecOn_self d

private theorem transition_succ {i j : ℕ} (h : i ≤ j) (d : Stage T i) :
    transition f i (j + 1) (h.trans (Nat.le_succ _)) d =
      step f (transition f i j h d) := Nat.leRecOn_succ h d

private theorem transition_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (d : Stage T i) :
    transition f j k hjk (transition f i j hij d) = transition f i k (hij.trans hjk) d :=
  (Nat.leRecOn_trans hij hjk d).symm

private theorem step_injective (i : ℕ) : Injective (step f (i := i)) := by
  intro a b h
  exact Subtype.ext ((f i).bij.injOn (a.property.trans (Nat.le_succ i))
    (b.property.trans (Nat.le_succ i)) (congrArg Subtype.val h))

private def transitionEmbedding (i j : ℕ) (h : i ≤ j) : Stage T i ↪ Stage T j :=
  ⟨transition f i j h,
    Nat.leRecOn_injective (C := Stage T) h (@step T f) (step_injective f)⟩

private instance directed : DirectedSystem (Stage T) (transitionEmbedding f · · ·) where
  map_self i x := transition_self f i x
  map_map _ _ _ hij hjk x := transition_trans f hij hjk x

private abbrev Darts := DirectLimit (Stage T) (transitionEmbedding f)

private def incl (i : ℕ) (d : Stage T i) : Darts f := ⟦⟨i, d⟩⟧

private theorem incl_injective (i : ℕ) : Injective (incl f i) :=
  DirectLimit.mk_injective (transitionEmbedding f) (fun i j h =>
    (transitionEmbedding f i j h).injective) i

private theorem incl_transition {i j : ℕ} (h : i ≤ j) (d : Stage T i) :
    incl f j (transition f i j h d) = incl f i d :=
  DirectLimit.mk_apply (f := transitionEmbedding f) i j d h

private theorem incl_step {i : ℕ} (d : Stage T i) : incl f (i + 1) (step f d) = incl f i d := by
  simpa only [transition_succ f le_rfl, transition_self] using incl_transition f (Nat.le_succ i) d

private def rootAt (i : ℕ) : Stage T i := ⟨(T i).root, root_near _ _⟩

private theorem step_root (i : ℕ) : step f (rootAt (T := T) i) = rootAt (i + 1) :=
  Subtype.ext (f i).root

private theorem incl_root (i : ℕ) : incl f i (rootAt i) = incl f 0 (rootAt 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← step_root f i, incl_step, ih]

private def vertAt {i : ℕ} (d : Stage T i) : Stage T i :=
  ⟨(T i).vertex d, vertex_near d.property⟩

private theorem step_vert {i : ℕ} (d : Stage T i) :
    step f (vertAt d) = vertAt (step f d) :=
  Subtype.ext ((f i).vertex d (d.property.trans (Nat.le_succ i)))

private theorem transition_vert {i j : ℕ} (h : i ≤ j) (d : Stage T i) :
    transition f i j h (vertAt d) = vertAt (transition f i j h d) := by
  induction h with
  | refl => simp only [transition_self]
  | step h ih => rw [transition_succ f h, ih, step_vert, transition_succ f h]

private def vert : Darts f → Darts f :=
  DirectLimit.lift (transitionEmbedding f) (fun i d => incl f i (vertAt d)) (by
    intro i j h d
    change incl f i (vertAt d) = incl f j (vertAt (transition f i j h d))
    rw [← transition_vert, incl_transition])

private theorem vert_incl {i : ℕ} (d : Stage T i) :
    vert f (incl f i d) = incl f i (vertAt d) := rfl

private theorem vert_bijective : Bijective (vert f) := by
  constructor
  · refine DirectLimit.induction₂ (transitionEmbedding f)
      (C := fun a b => vert f a = vert f b → a = b) ?_
    intro i a b h
    change incl f i (vertAt a) = incl f i (vertAt b) at h
    exact congrArg (incl f i) (Subtype.ext
      ((T i).vertex.injective (congrArg Subtype.val (incl_injective f i h))))
  · refine DirectLimit.induction (transitionEmbedding f)
      (C := fun a => ∃ b, vert f b = a) ?_
    intro i a
    have h : (T i).vertex.symm a ∈ near (T i) i := by
      change (T i).graph.dist (origin (T i).root) (origin ((T i).vertex.symm a)) ≤ i
      rw [origin_vertex_symm]
      exact a.property
    exact ⟨incl f i ⟨(T i).vertex.symm a, h⟩, congrArg (incl f i)
      (Subtype.ext ((T i).vertex.apply_symm_apply a))⟩

private def edgeAt {i : ℕ} (d : Stage T i) : Stage T (i + 1) :=
  let e := (T i).edge d
  ⟨(f i).darts e, (f i).bij.mapsTo (edge_near_succ d.property)⟩

private theorem step_edge {i : ℕ} (d : Stage T i) :
    step f (edgeAt f d) = edgeAt f (step f d) := by
  apply Subtype.ext
  change (f (i + 1)).darts ((f i).darts ((T i).edge d)) =
    (f (i + 1)).darts ((T (i + 1)).edge ((f i).darts d))
  rw [((f i).edge d (d.property.trans (Nat.le_succ i)) _ (edge_near_succ d.property) |>.mp rfl)]

private theorem transition_edge {i j : ℕ} (h : i ≤ j) (d : Stage T i) :
    transition f (i + 1) (j + 1) (Nat.succ_le_succ h) (edgeAt f d) =
      edgeAt f (transition f i j h d) := by
  induction h with
  | refl => simp only [transition_self]
  | step h ih =>
    rw [transition_succ f (Nat.succ_le_succ h), ih, step_edge, transition_succ f h]

private def edge : Darts f → Darts f :=
  DirectLimit.lift (transitionEmbedding f) (fun i d => incl f (i + 1) (edgeAt f d)) (by
    intro i j h d
    change incl f (i + 1) (edgeAt f d) = incl f (j + 1) (edgeAt f (transition f i j h d))
    rw [← transition_edge, incl_transition])

private theorem edge_incl {i : ℕ} (d : Stage T i) :
    edge f (incl f i d) = incl f (i + 1) (edgeAt f d) := rfl

private theorem edge_incl_of_mem {i : ℕ} (d : Stage T i) (hd : (T i).edge d ∈ near (T i) i) :
    edge f (incl f i d) = incl f i ⟨(T i).edge d, hd⟩ :=
  incl_step f (⟨(T i).edge d, hd⟩ : Stage T i)

private theorem edge_involution : Involutive (edge f) := by
  refine DirectLimit.induction (transitionEmbedding f)
    (C := fun d => edge f (edge f d) = d) ?_
  intro i d
  change edge f (edge f (incl f i d)) = incl f i d
  rw [edge_incl]
  have he : (T (i + 1)).edge (edgeAt f d) = step f d := by
    change (T (i + 1)).edge ((f i).darts ((T i).edge d)) = (f i).darts d
    exact ((f i).edge _ (edge_near_succ d.property) d (d.property.trans (Nat.le_succ i))).mp
      ((T i).edge_edge d)
  rw [edge_incl_of_mem _ _ (he.symm ▸ (step f d).property)]
  exact (congrArg (incl f (i + 1)) (Subtype.ext he)).trans (incl_step f d)

private theorem edge_ne (d : Darts f) : edge f d ≠ d := by
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih i d =>
    change edge f (incl f i d) ≠ incl f i d
    rw [edge_incl, ← incl_step f d]
    intro h
    have hh := congrArg Subtype.val (incl_injective f _ h)
    exact (T i).edge_ne d
      ((f i).bij.injOn (edge_near_succ d.property) (d.property.trans (Nat.le_succ i)) hh)


private noncomputable def vertPerm : Equiv.Perm (Darts f) :=
  Equiv.ofBijective (vert f) (vert_bijective f)

private def edgePerm : Equiv.Perm (Darts f) := (edge_involution f).toPerm _

private def vertStage (i : ℕ) : Equiv.Perm (Stage T i) :=
  (T i).vertex.subtypePerm (fun d => by
    have h : origin ((T i).vertex d) = origin d :=
      Quotient.sound ((Equiv.Perm.SameCycle.refl (T i).vertex d).apply_left)
    simp only [near, mem_ofPred_eq, h])

private theorem zpow_semiconj {A B : Type} {g : A → B} {a : Equiv.Perm A} {b : Equiv.Perm B}
    (h : Semiconj g a b) (n : ℤ) : Semiconj g (a ^ n : Equiv.Perm A) (b ^ n : Equiv.Perm B) := by
  cases n with
  | ofNat n =>
    change Semiconj g (a ^ (n : ℤ) : Equiv.Perm A) (b ^ (n : ℤ) : Equiv.Perm B)
    simpa only [zpow_natCast, Equiv.Perm.coe_pow] using h.iterate_right n
  | negSucc n =>
    have hi : Semiconj g a.symm b.symm := by
      intro d
      apply b.injective
      rw [Equiv.apply_symm_apply, ← h, Equiv.apply_symm_apply]
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    simpa only [Equiv.Perm.coe_pow, Equiv.Perm.inv_def] using hi.iterate_right (n + 1)

private theorem vert_zpow_incl (i : ℕ) (n : ℤ) (d : Stage T i) :
    (vertPerm f ^ n) (incl f i d) = incl f i ((vertStage i ^ n) d) :=
  (zpow_semiconj (fun d => (vert_incl f d).symm) n d).symm

private theorem coe_vertStage_zpow (i : ℕ) (n : ℤ) (d : Stage T i) :
    ((vertStage i ^ n) d : (T i).Dart) = ((T i).vertex ^ n) d := by
  simp only [vertStage, Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply]

private theorem sameCycle_incl (i : ℕ) (d e : Stage T i) :
    (vertPerm f).SameCycle (incl f i d) (incl f i e) ↔ (T i).vertex.SameCycle d e := by
  apply exists_congr
  intro n
  rw [vert_zpow_incl, (incl_injective f i).eq_iff, ← coe_vertStage_zpow i n d, Subtype.coe_inj]

private theorem locallyFinite (d : Darts f) : {e | (vertPerm f).SameCycle d e}.Finite := by
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih i d =>
    have hfin : {e : Stage T i | (T i).vertex.SameCycle d e}.Finite :=
      ((T i).locallyFinite d).preimage
        (f := (Subtype.val : Stage T i → (T i).Dart)) Subtype.val_injective.injOn
    apply (hfin.image (incl f i)).subset
    rintro e ⟨n, rfl⟩
    exact ⟨(vertStage i ^ n) d, ⟨n, (coe_vertStage_zpow i n d).symm⟩,
      (vert_zpow_incl f i n d).symm⟩

private theorem connected (d : Darts f) :
    ∃ g ∈ Subgroup.closure {edgePerm f, vertPerm f}, g (incl f 0 (rootAt 0)) = d := by
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih i d =>
    let G := Subgroup.closure {edgePerm f, vertPerm f}
    let P (a : (T i).Dart) := ∀ ha : a ∈ near (T i) i,
      ∃ g ∈ G, g (incl f 0 (rootAt 0)) = incl f i ⟨a, ha⟩
    have heG : edgePerm f ∈ G := Subgroup.subset_closure (by simp)
    have hvG : vertPerm f ∈ G := Subgroup.subset_closure (by simp)
    have hr : P (T i).root := fun _ => ⟨1, G.one_mem, (incl_root f i).symm⟩
    have hv {a b} (ha : a ∈ near (T i) i) (hab : (T i).vertex.SameCycle a b)
        (hp : P a) : P b := by
      intro hb
      obtain ⟨g, hg, hga⟩ := hp ha
      obtain ⟨n, hn⟩ := (sameCycle_incl f i ⟨a, ha⟩ ⟨b, hb⟩).mpr hab
      exact ⟨vertPerm f ^ n * g, G.mul_mem (G.zpow_mem hvG n) hg,
        by rw [Equiv.Perm.mul_apply, hga, hn]⟩
    have he {a} (ha : a ∈ near (T i) i) (_ : (T i).edge a ∈ near (T i) i)
        (hp : P a) : P ((T i).edge a) := by
      intro hb
      obtain ⟨g, hg, hga⟩ := hp ha
      refine ⟨edgePerm f * g, G.mul_mem heG hg, ?_⟩
      rw [Equiv.Perm.mul_apply, hga]
      exact edge_incl_of_mem f ⟨a, ha⟩ hb
    exact near_induction hr hv he d.property d.property

/-- The concrete locally finite rooted dart map obtained from compatible finite-radius data. -/
@[no_expose] noncomputable def rootedMap : RootedMap where
  Dart := Darts f
  edge := edgePerm f
  vertex := vertPerm f
  root := incl f 0 (rootAt 0)
  edge_edge := edge_involution f
  edge_ne := edge_ne f
  connected := connected f
  locallyFinite := locallyFinite f

private noncomputable def distAt {i : ℕ} (d : Stage T i) : ℕ :=
  (T i).graph.dist (origin (T i).root) (origin (d : (T i).Dart))

private theorem distAt_step {i : ℕ} (d : Stage T i) : distAt (step f d) = distAt d :=
  (f i).dist_eq (d.property.trans (Nat.le_succ i))

private theorem distAt_transition {i j : ℕ} (h : i ≤ j) (d : Stage T i) :
    distAt (transition f i j h d) = distAt d := by
  induction h with
  | refl => rw [transition_self]
  | step h ih => rw [transition_succ f h, distAt_step, ih]

private noncomputable def level : Darts f → ℕ :=
  DirectLimit.lift (transitionEmbedding f) (fun _ => distAt) (by
    intro i j h d
    exact (distAt_transition f h d).symm)

private theorem level_incl (i : ℕ) (d : Stage T i) : level f (incl f i d) = distAt d := rfl

private theorem level_origin {d e : Darts f}
    (h : (rootedMap f).origin d = (rootedMap f).origin e) : level f d = level f e := by
  obtain ⟨i, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (transitionEmbedding f) d e
  have hc : (T i).vertex.SameCycle a b :=
    (sameCycle_incl f i a b).mp (Quotient.exact h)
  have he : origin (a : (T i).Dart) = origin (b : (T i).Dart) := Quotient.sound hc
  change distAt a = distAt b
  simp only [distAt, he]

private noncomputable def vertexLevel : (rootedMap f).Vertex → ℕ :=
  Quotient.lift (level f) (fun _ _ h => level_origin f (Quotient.sound h))

private theorem vertexLevel_origin (d : Darts f) :
    vertexLevel f ((rootedMap f).origin d) = level f d := rfl

private theorem level_edge (d : Darts f) : level f (edge f d) ≤ level f d + 1 := by
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih i d =>
    change level f (edge f (incl f i d)) ≤ level f (incl f i d) + 1
    rw [edge_incl, level_incl, level_incl]
    have h := (f i).dist_eq (edge_near_succ d.property)
    change distAt (edgeAt f d) =
      (T i).graph.dist (origin (T i).root) (origin ((T i).edge d)) at h
    rw [h]
    exact ((reachable_origin (T i) d).dist_triangle_left _).trans
      (Nat.add_le_add_left (graph_dist_edge (T i) d) _)

private theorem level_le_dist (d : Darts f) :
    level f d ≤ (rootedMap f).graph.dist (origin (rootedMap f).root) (origin d) := by
  let R := rootedMap f
  have aux {x y : R.Vertex} (w : R.graph.Walk x y) :
      vertexLevel f y ≤ vertexLevel f x + w.length := by
    induction w with
    | nil => simp
    | @cons u v z h w ih =>
      obtain ⟨a, ha, hb⟩ := BallIso.adj_darts h
      rw [← congrArg (vertexLevel f) hb] at ih
      change vertexLevel f z ≤ level f (edge f a) + w.length at ih
      rw [← congrArg (vertexLevel f) ha, SimpleGraph.Walk.length_cons]
      change vertexLevel f z ≤ level f a + (w.length + 1)
      have hh := level_edge f a
      omega
  obtain ⟨w, hw⟩ := (reachable_origin R d).exists_walk_length_eq_dist
  have h := aux w
  have hr : vertexLevel f (origin R.root) = 0 := SimpleGraph.dist_self
  rw [hr, zero_add, hw, vertexLevel_origin] at h
  exact h

private theorem origin_incl {i : ℕ} (a b : Stage T i)
    (h : origin (a : (T i).Dart) = origin (b : (T i).Dart)) :
    (rootedMap f).origin (incl f i a) = (rootedMap f).origin (incl f i b) :=
  Quotient.sound ((sameCycle_incl f i a b).mpr (Quotient.exact h))

private theorem dist_incl_le (i : ℕ) (d : Stage T i) :
    (rootedMap f).graph.dist (origin (rootedMap f).root) (origin (incl f i d)) ≤ distAt d := by
  let R := rootedMap f
  have aux {x y : (T i).Vertex} (w : (T i).graph.Walk x y)
      (hx : x = origin (T i).root) (hw : w.length ≤ i)
      (a : Stage T i) (ha : origin (a : (T i).Dart) = y) :
      R.graph.dist (origin R.root) (origin (incl f i a)) ≤ w.length := by
    induction w using SimpleGraph.Walk.concatRec generalizing a with
    | Hnil =>
      have h := origin_incl f a (rootAt i) (ha.trans hx)
      have hr : incl f i (rootAt i) = R.root := incl_root f i
      rw [h, hr, SimpleGraph.dist_self]
      exact Nat.zero_le _
    | Hconcat w h ih =>
      rw [SimpleGraph.Walk.length_concat] at hw ⊢
      obtain ⟨b, hb, hb'⟩ := BallIso.adj_darts h
      have hnear : b ∈ near (T i) i := by
        rw [mem_ofPred_eq, hb, ← hx]
        exact (SimpleGraph.dist_le w).trans (by omega)
      have hnear' : (T i).edge b ∈ near (T i) i := by
        rw [mem_ofPred_eq, hb', ← hx]
        exact (SimpleGraph.dist_le (w.concat h)).trans
          (by rwa [SimpleGraph.Walk.length_concat])
      let c : Stage T i := ⟨b, hnear⟩
      let e : Stage T i := ⟨(T i).edge b, hnear'⟩
      have he : R.edge (incl f i c) = incl f i e := edge_incl_of_mem f c hnear'
      have hprev := ih hx (by omega) c hb
      have ho := origin_incl f a e (ha.trans hb'.symm)
      rw [ho, ← he]
      have hstep := graph_dist_edge R (incl f i c)
      have ht := (reachable_origin R (incl f i c)).dist_triangle_left
        (origin (R.edge (incl f i c)))
      omega
  obtain ⟨w, hw⟩ := (reachable_origin (T i) d).exists_walk_length_eq_dist
  exact (aux w rfl (hw.trans_le d.property) d rfl).trans hw.le

private theorem level_eq_dist (d : Darts f) :
    level f d = (rootedMap f).graph.dist (origin (rootedMap f).root) (origin d) := by
  apply le_antisymm (level_le_dist f d)
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih i d => exact dist_incl_le f i d

private theorem step_preimage {i : ℕ} (a : Stage T (i + 1)) (h : distAt a ≤ i) :
    ∃ b : Stage T i, step f b = a := by
  have hb : (f i).symm.darts a ∈ near (T i) i := (f i).symm.mapsTo_near (Nat.le_succ i) h
  exact ⟨⟨(f i).symm.darts a, hb⟩, Subtype.ext ((f i).darts_symm_apply a.property)⟩

private theorem incl_of_distAt_le {i j : ℕ} (h : i ≤ j) (a : Stage T j) (ha : distAt a ≤ i) :
    ∃ b : Stage T i, incl f i b = incl f j a := by
  induction h with
  | refl => exact ⟨a, rfl⟩
  | step h ih =>
    obtain ⟨b, rfl⟩ := step_preimage f a (ha.trans h)
    rw [incl_step]
    apply ih
    simpa only [distAt_step] using ha

private theorem incl_of_level_le (i : ℕ) (d : Darts f) (h : level f d ≤ i) :
    ∃ a : Stage T i, incl f i a = d := by
  induction d using DirectLimit.induction (transitionEmbedding f) with
  | ih j a =>
    rcases le_total i j with hij | hji
    · exact incl_of_distAt_le f hij a h
    · exact ⟨transition f j i hji a, incl_transition f hji a⟩

/-- Each stage and the concrete direct limit have the same rooted ball at that stage's radius. -/
theorem agree (i : ℕ) : (T i).AgreeUpTo i (rootedMap f) := by
  classical
  let g (d : (T i).Dart) : Darts f :=
    if h : d ∈ near (T i) i then incl f i ⟨d, h⟩ else (rootedMap f).root
  have hg {d : (T i).Dart} (h : d ∈ near (T i) i) : g d = incl f i ⟨d, h⟩ := dite_eq_left h
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    change (rootedMap f).graph.dist (origin (rootedMap f).root) (origin (g d)) ≤ i
    rw [hg hd, ← level_eq_dist f (incl f i ⟨d, hd⟩)]
    exact hd
  · intro a ha b hb h
    rw [hg ha, hg hb] at h
    exact congrArg Subtype.val (incl_injective f i h)
  · intro d hd
    have hh : level f d ≤ i := (level_eq_dist f d).trans_le hd
    obtain ⟨a, ha⟩ := incl_of_level_le f i d hh
    exact ⟨a, a.property, (hg a.property).trans ha⟩
  · exact (hg (root_near (T i) i)).trans (incl_root f i)
  · intro d hd
    rw [hg (vertex_near hd), hg hd]
    rfl
  · intro d hd e he
    rw [hg hd, hg he]
    constructor
    · intro h
      have he' : (T i).edge d ∈ near (T i) i := h.symm ▸ he
      exact (edge_incl_of_mem f ⟨d, hd⟩ he').trans
        (congrArg (incl f i) (Subtype.ext h))
    · intro h
      change edge f (incl f i ⟨d, hd⟩) = incl f i ⟨e, he⟩ at h
      rw [edge_incl, ← incl_step f (⟨e, he⟩ : Stage T i)] at h
      exact (f i).bij.injOn (edge_near_succ hd) (he.trans (Nat.le_succ i))
        (congrArg Subtype.val (incl_injective f _ h))

end DartLimit
end PlanarMapsGrowthFragmentations.UIPT
