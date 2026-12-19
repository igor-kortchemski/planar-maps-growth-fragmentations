/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import PlanarMapsGrowthFragmentations.Peeling.PotentialFinite

/-!
# Potentials on infinite planar maps

Finite-support duality and agreement with finite planar maps extend the finite face-potential
theorem without requiring a global finite map.
-/

@[expose] public section

open Set
open scoped Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2
namespace K5Potential

variable {T : RootedMap}

/-- The flow of a list of darts is alternating. -/
theorem chainFlow_alternating (c : List T.Dart) (d : T.Dart) :
    chainFlow c (T.edge d) = -chainFlow c d := by
  by_cases hd : d ∈ c <;> by_cases he : T.edge d ∈ c <;>
    simp [chainFlow, T.edge_edge, hd, he]

theorem walk_origin_head {x y : T.Vertex} {d : T.Dart} {l : List T.Dart}
    (h : PeelingD2.Walk x (d :: l) y) : x = T.origin d := by
  cases h
  rfl

theorem walk_tail {x y : T.Vertex} {d : T.Dart} {l : List T.Dart}
    (h : PeelingD2.Walk x (d :: l) y) : PeelingD2.Walk (T.target d) l y := by
  cases h with
  | cons _ h => exact h

theorem walk_nil {x y : T.Vertex} (h : PeelingD2.Walk x [] y) : x = y := by
  cases h
  rfl

theorem walk_targets {x y : T.Vertex} {c : List T.Dart} (h : PeelingD2.Walk x c y)
    (hc : c ≠ []) : c.map T.target = (c.map T.origin).drop 1 ++ [y] := by
  induction c generalizing x with
  | nil => exact (hc rfl).elim
  | cons d l ih =>
    have ht := walk_tail h
    cases l with
    | nil => have hy := walk_nil ht; simp [hy]
    | cons e l =>
      have hd : T.target d = T.origin e := walk_origin_head ht
      simp [ih ht, hd]

theorem walk_targets_perm {x : T.Vertex} {c : List T.Dart} (h : PeelingD2.Walk x c x)
    (hc : c ≠ []) : (c.map T.target).Perm (c.map T.origin) := by
  obtain ⟨d, l, rfl⟩ := List.exists_cons_of_ne_nil hc
  have hd : x = T.origin d := walk_origin_head h
  have heq : (d :: l).map T.target = ((d :: l).map T.origin).rotate 1 := by
    rw [walk_targets h (by simp), hd]
    simp
  rw [heq]
  exact List.rotate_perm _ 1

theorem sum_vertexOrbit_mem (c : List T.Dart) (hc : c.Nodup) (d : T.Dart) :
    (∑ e ∈ vertexOrbit d, if e ∈ c then (1 : ℚ) else 0) =
      (c.map fun e => if T.origin e = T.origin d then (1 : ℚ) else 0).sum := by
  rw [← List.sum_toFinset (fun e => if T.origin e = T.origin d then (1 : ℚ) else 0) hc]
  simp only [← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => e)
  · intro e he
    simp only [Finset.mem_filter, mem_vertexOrbit, List.mem_toFinset] at he ⊢
    exact ⟨he.2, Quotient.sound he.1.symm⟩
  · intro e₁ he₁ e₂ he₂ h
    exact h
  · intro e he
    simp only [Finset.mem_filter, mem_vertexOrbit, List.mem_toFinset] at he ⊢
    exact ⟨e, ⟨(Quotient.exact he.2).symm, he.1⟩, rfl⟩
  · intro e he
    simp

theorem sum_vertexOrbit_edge_mem (c : List T.Dart) (hc : c.Nodup) (d : T.Dart) :
    (∑ e ∈ vertexOrbit d, if T.edge e ∈ c then (1 : ℚ) else 0) =
      (c.map fun e => if T.target e = T.origin d then (1 : ℚ) else 0).sum := by
  rw [← List.sum_toFinset (fun e => if T.target e = T.origin d then (1 : ℚ) else 0) hc]
  simp only [← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => T.edge e)
  · intro e he
    simp only [Finset.mem_filter, mem_vertexOrbit, List.mem_toFinset] at he ⊢
    refine ⟨by simpa using he.2, ?_⟩
    change T.origin (T.edge (T.edge e)) = T.origin d
    rw [T.edge_edge]
    exact Quotient.sound he.1.symm
  · intro e₁ he₁ e₂ he₂ h
    exact T.edge.injective h
  · intro e he
    simp only [Finset.mem_filter, mem_vertexOrbit]
    simp only [Finset.mem_filter, List.mem_toFinset] at he
    refine ⟨T.edge e, ?_, T.edge_edge e⟩
    refine ⟨?_, by simpa only [T.edge_edge] using he.1⟩
    exact (Quotient.exact he.2).symm
  · intro e he
    simp

/-- The flow of a simple cycle has zero divergence. -/
theorem divergence_chainFlow {c : List T.Dart} (hc : SimpleCycle c) :
    divergenceLinear T ⟨chainFlow c, chainFlow_alternating c⟩ = 0 := by
  funext v
  obtain ⟨d⟩ := v
  change divergence (chainFlow c) (T.origin d) = 0
  rw [divergence_origin]
  change (∑ e ∈ vertexOrbit d, ((if e ∈ c then (1 : ℚ) else 0) -
    if T.edge e ∈ c then (1 : ℚ) else 0)) = 0
  rw [Finset.sum_sub_distrib, sum_vertexOrbit_mem c hc.nodup d,
    sum_vertexOrbit_edge_mem c hc.nodup d]
  obtain ⟨x, hx⟩ := hc.closed
  have hp := (walk_targets_perm hx hc.nonempty).map
    (fun e => if e = T.origin d then (1 : ℚ) else 0)
  have hsum := hp.sum_eq
  have hsum' : (c.map fun e => if T.target e = T.origin d then (1 : ℚ) else 0).sum =
      (c.map fun e => if T.origin e = T.origin d then (1 : ℚ) else 0).sum := by
    simpa only [List.map_map, Function.comp_def] using hsum
  rw [← hsum', sub_self]


variable {U : RootedMap} {r : ℕ}

/-- The darts used by an `r`-local agreement. -/
def near (T : RootedMap) (r : ℕ) : Set T.Dart :=
  {d | T.graph.dist (T.origin T.root) (T.origin d) ≤ r}

theorem near_of_vertex_sameCycle {d e : T.Dart} (hd : d ∈ near T r)
    (h : T.vertex.SameCycle d e) : e ∈ near T r := by
  have ho : T.origin e = T.origin d := Quotient.sound h.symm
  change T.graph.dist (T.origin T.root) (T.origin e) ≤ r
  rw [ho]
  exact hd

theorem map_vertex_pow (f : T.Dart → U.Dart)
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d)) (n : ℕ)
    (d : T.Dart) (hd : d ∈ near T r) :
    f ((T.vertex ^ n) d) = (U.vertex ^ n) (f d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' T.vertex n, pow_succ' U.vertex n,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    calc
      f (T.vertex ((T.vertex ^ n) d)) = U.vertex (f ((T.vertex ^ n) d)) :=
        hv _ (near_of_vertex_sameCycle hd ⟨n, by simp [zpow_natCast]⟩)
      _ = U.vertex ((U.vertex ^ n) (f d)) := congrArg U.vertex (ih d hd)

theorem map_vertex_zpow (f : T.Dart → U.Dart)
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d)) (i : ℤ)
    (d : T.Dart) (hd : d ∈ near T r) :
    f ((T.vertex ^ i) d) = (U.vertex ^ i) (f d) := by
  cases i with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using map_vertex_pow f hv n d hd
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
    have hd' : (T.vertex ^ (n + 1)).symm d ∈ near T r := by
      apply near_of_vertex_sameCycle hd
      refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      rfl
    apply (U.vertex ^ (n + 1)).injective
    rw [Equiv.apply_symm_apply, ← map_vertex_pow f hv (n + 1) _ hd']
    congr 1
    simp

theorem map_vertex_sameCycle (f : T.Dart → U.Dart) (hf : BijOn f (near T r) (near U r))
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d))
    {d e : T.Dart} (hd : d ∈ near T r) (he : e ∈ near T r) :
    T.vertex.SameCycle d e ↔ U.vertex.SameCycle (f d) (f e) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (map_vertex_zpow f hv i d hd).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, hf.injOn (near_of_vertex_sameCycle hd ⟨i, rfl⟩) he ?_⟩
    rw [map_vertex_zpow f hv i d hd]
    exact hi

theorem map_origin (f : T.Dart → U.Dart) (hf : BijOn f (near T r) (near U r))
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d))
    {d e : T.Dart} (hd : d ∈ near T r) (he : e ∈ near T r) :
    U.origin (f d) = U.origin (f e) ↔ T.origin d = T.origin e := by
  constructor
  · intro h
    exact Quotient.sound ((map_vertex_sameCycle f hf hv hd he).mpr (Quotient.exact h))
  · intro h
    exact Quotient.sound ((map_vertex_sameCycle f hf hv hd he).mp (Quotient.exact h))

/-- An arbitrary extension of the local dart map to vertices. -/
noncomputable def vertexMap (f : T.Dart → U.Dart) (v : T.Vertex) : U.Vertex :=
  if h : ∃ d ∈ near T r, T.origin d = v then U.origin (f h.choose) else U.origin U.root

@[simp]
theorem vertexMap_origin (f : T.Dart → U.Dart) (hf : BijOn f (near T r) (near U r))
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d))
    (d : T.Dart) (hd : d ∈ near T r) :
    vertexMap (U := U) (r := r) f (T.origin d) = U.origin (f d) := by
  have h : ∃ e ∈ near T r, T.origin e = T.origin d := ⟨d, hd, rfl⟩
  rw [vertexMap, dite_eq_left h]
  have hc := h.choose_spec
  exact (map_origin f hf hv hc.1 hd).mpr hc.2

theorem vertexMap_target (f : T.Dart → U.Dart) (hf : BijOn f (near T r) (near U r))
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d))
    (he : ∀ d ∈ near T r, ∀ e ∈ near T r, T.edge d = e ↔ U.edge (f d) = f e)
    (d : T.Dart) (hd : d ∈ near T r) (hed : T.edge d ∈ near T r) :
    vertexMap (U := U) (r := r) f (T.target d) = U.target (f d) := by
  change vertexMap (U := U) (r := r) f (T.origin (T.edge d)) = U.origin (U.edge (f d))
  rw [vertexMap_origin f hf hv _ hed, ((he d hd (T.edge d) hed).mp rfl)]

theorem map_walk (f : T.Dart → U.Dart) (hf : BijOn f (near T r) (near U r))
    (hv : ∀ d ∈ near T r, f (T.vertex d) = U.vertex (f d))
    (he : ∀ d ∈ near T r, ∀ e ∈ near T r, T.edge d = e ↔ U.edge (f d) = f e)
    {x y : T.Vertex} {c : List T.Dart}
    (hc : ∀ d ∈ c, d ∈ near T r ∧ T.edge d ∈ near T r)
    (h : Walk x c y) :
    Walk (vertexMap (U := U) (r := r) f x) (c.map f) (vertexMap (U := U) (r := r) f y) := by
  induction h with
  | nil x => exact .nil _
  | @cons d l y h ih =>
    have hd := hc d (List.mem_cons_self ..)
    have hcn : ∀ e ∈ l, e ∈ near T r ∧ T.edge e ∈ near T r := by
      intro e he
      exact hc e (List.mem_cons_of_mem d he)
    have hi := ih hcn
    have ht := vertexMap_target f hf hv he d hd.1 hd.2
    rw [ht] at hi
    rw [vertexMap_origin f hf hv d hd.1]
    exact .cons (f d) hi

/-- The two face incidence vectors of a dart. -/
noncomputable def faceDifference (d : T.Dart) : T.Face →₀ ℚ :=
  Finsupp.single (T.leftFace d) 1 - Finsupp.single (T.leftFace (T.edge d)) 1

/-- The finitely supported face coboundary. -/
noncomputable def faceCoboundaryFinsupp (T : RootedMap) :
    (T.Dart →₀ ℚ) →ₗ[ℚ] (T.Face →₀ ℚ) :=
  Finsupp.linearCombination ℚ faceDifference

/-- Evaluate the finite-support pairing with an ordinary dart function. -/
noncomputable def dartEval (ω : T.Dart → ℚ) : (T.Dart →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ ω

theorem dartEval_faceCoboundary (ψ : T.Face → ℚ) :
    dartEval (fun d => ψ (T.leftFace d) - ψ (T.leftFace (T.edge d))) =
      (Finsupp.linearCombination ℚ ψ).comp (faceCoboundaryFinsupp T) := by
  apply Finsupp.lhom_ext
  intro d a
  simp [dartEval, faceCoboundaryFinsupp, faceDifference]

/-- A zero-divergence dual condition implies the potential-statement duality condition. -/
theorem exists_facePotential_of_ker_le (ω : T.Dart → ℚ)
    (h : LinearMap.ker (faceCoboundaryFinsupp T) ≤ LinearMap.ker (dartEval ω)) :
    ∃ φ : T.Face → ℚ, ∀ d, ω d = φ (T.leftFace d) - φ (T.leftFace (T.edge d)) := by
  let D := faceCoboundaryFinsupp T
  let L : (T.Dart →₀ ℚ) →ₗ[ℚ] ℚ := dartEval ω
  let q : ((T.Dart →₀ ℚ) ⧸ LinearMap.ker D) →ₗ[ℚ] ℚ :=
    (LinearMap.ker D).liftQ L h
  let onRange : LinearMap.range D →ₗ[ℚ] ℚ := q.comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := LinearMap.exists_extend onRange
  let φ : T.Face → ℚ := fun F => G (Finsupp.single F 1)
  refine ⟨φ, fun d => ?_⟩
  have hmem : D (Finsupp.single d 1) ∈ LinearMap.range D := ⟨_, rfl⟩
  have heq := LinearMap.congr_fun hG ⟨D (Finsupp.single d 1), hmem⟩
  change G (D (Finsupp.single d 1)) = onRange ⟨D (Finsupp.single d 1), hmem⟩ at heq
  have hval : onRange ⟨D (Finsupp.single d 1), hmem⟩ = L (Finsupp.single d 1) := by
    change q (D.quotKerEquivRange.symm ⟨D (Finsupp.single d 1), hmem⟩) = L (Finsupp.single d 1)
    rw [D.quotKerEquivRange_symm_apply_image]
    exact (LinearMap.ker D).liftQ_apply L (Finsupp.single d 1)
  have hs : D (Finsupp.single d 1) = faceDifference d := by
    simp [D, faceCoboundaryFinsupp]
  calc
    ω d = L (Finsupp.single d 1) := by simp [L, dartEval]
    _ = onRange ⟨D (Finsupp.single d 1), hmem⟩ := hval.symm
    _ = G (D (Finsupp.single d 1)) := heq.symm
    _ = G (faceDifference d) := congrArg G hs
    _ = φ (T.leftFace d) - φ (T.leftFace (T.edge d)) := by simp [φ, faceDifference]

/-- The signed flow of nodup darts along any nonempty closed walk has zero divergence. -/
theorem divergence_chainFlow_of_closed_walk {c : List T.Dart} (hc : c.Nodup)
    (hn : c ≠ []) (hw : ∃ x, Walk x c x) :
    divergenceLinear T ⟨chainFlow c, chainFlow_alternating c⟩ = 0 := by
  funext v
  obtain ⟨d⟩ := v
  change divergence (chainFlow c) (T.origin d) = 0
  rw [divergence_origin]
  change (∑ e ∈ vertexOrbit d, ((if e ∈ c then (1 : ℚ) else 0) -
    if T.edge e ∈ c then (1 : ℚ) else 0)) = 0
  rw [Finset.sum_sub_distrib, sum_vertexOrbit_mem c hc d,
    sum_vertexOrbit_edge_mem c hc d]
  obtain ⟨x, hx⟩ := hw
  have hp := (walk_targets_perm hx hn).map
    (fun e => if e = T.origin d then (1 : ℚ) else 0)
  have hsum := hp.sum_eq
  have hsum' : (c.map fun e => if T.target e = T.origin d then (1 : ℚ) else 0).sum =
      (c.map fun e => if T.origin e = T.origin d then (1 : ℚ) else 0).sum := by
    simpa only [List.map_map, Function.comp_def] using hsum
  rw [← hsum', sub_self]

/-- Darts on the faces needed for a cycle and a finite-support linear form. -/
noncomputable def localBase (c : List T.Dart) (x : T.Dart →₀ ℚ) : Finset T.Dart :=
  c.toFinset ∪ x.support ∪ x.support.image T.edge

/-- All darts on the faces based at a finite set of darts. -/
noncomputable def allFaceDarts (hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite)
    (s : Finset T.Dart) : Finset T.Dart :=
  s.biUnion fun d => (hF d).toFinset

/-- The face darts and their opposites. -/
noncomputable def localDarts (hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite)
    (s : Finset T.Dart) : Finset T.Dart :=
  allFaceDarts hF s ∪ (allFaceDarts hF s).image T.edge

theorem mem_allFaceDarts_self {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d : T.Dart} (hd : d ∈ s) : d ∈ allFaceDarts hF s := by
  apply Finset.mem_biUnion.mpr
  exact ⟨d, hd, (hF d).mem_toFinset.mpr (Equiv.Perm.SameCycle.refl _ _)⟩

theorem mem_allFaceDarts_of_sameCycle
    {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d e : T.Dart} (hd : d ∈ allFaceDarts hF s)
    (he : T.face.SameCycle d e) : e ∈ allFaceDarts hF s := by
  obtain ⟨b, hb, hd⟩ := Finset.mem_biUnion.mp hd
  apply Finset.mem_biUnion.mpr
  refine ⟨b, hb, (hF b).mem_toFinset.mpr ?_⟩
  exact ((hF b).mem_toFinset.mp hd).trans he

theorem mem_localDarts_of_base {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d : T.Dart} (hd : d ∈ s) : d ∈ localDarts hF s :=
  Finset.mem_union_left _ (mem_allFaceDarts_self hd)

theorem mem_localDarts_of_sameCycle
    {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d e : T.Dart} (hd : d ∈ s) (he : T.face.SameCycle d e) :
    e ∈ localDarts hF s :=
  Finset.mem_union_left _ (mem_allFaceDarts_of_sameCycle (mem_allFaceDarts_self hd) he)

theorem edge_mem_localDarts {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d : T.Dart} (hd : d ∈ localDarts hF s) :
    T.edge d ∈ localDarts hF s := by
  simp only [localDarts, Finset.mem_union, Finset.mem_image] at hd ⊢
  rcases hd with hd | ⟨e, he, rfl⟩
  · exact Or.inr ⟨d, hd, rfl⟩
  · exact Or.inl (by simpa only [T.edge_edge] using he)

theorem mem_near_of_mem_localDarts {hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite}
    {s : Finset T.Dart} {d : T.Dart} (hd : d ∈ localDarts hF s) :
    d ∈ near T ((localDarts hF s).sup fun d => T.graph.dist (T.origin T.root) (T.origin d)) := by
  exact Finset.le_sup (f := fun d => T.graph.dist (T.origin T.root) (T.origin d)) hd

/-- The face permutation agrees locally with a closed finite face set. -/
theorem map_face_zpow (f : T.Dart → U.Dart) {s : Finset T.Dart}
    (hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite)
    (hv : ∀ d ∈ near T ((localDarts hF s).sup
      fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      f (T.vertex d) = U.vertex (f d))
    (he : ∀ d ∈ near T ((localDarts hF s).sup
      fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      ∀ e ∈ near T ((localDarts hF s).sup
        fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      T.edge d = e ↔ U.edge (f d) = f e)
    (i : ℤ) {d : T.Dart} (hd : d ∈ allFaceDarts hF s) :
    f ((T.face ^ i) d) = (U.face ^ i) (f d) := by
  have hone {a : T.Dart} (ha : a ∈ localDarts hF s) : f (T.face a) = U.face (f a) := by
    change f (T.vertex (T.edge a)) = U.vertex (U.edge (f a))
    rw [hv, (he a (mem_near_of_mem_localDarts ha) (T.edge a)
      (mem_near_of_mem_localDarts (edge_mem_localDarts ha))).mp rfl]
    exact mem_near_of_mem_localDarts (edge_mem_localDarts ha)
  have hnat (n : ℕ) (a : T.Dart) (ha : a ∈ allFaceDarts hF s) :
      f ((T.face ^ n) a) = (U.face ^ n) (f a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' T.face n, pow_succ' U.face n, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      calc
        f (T.face ((T.face ^ n) a)) = U.face (f ((T.face ^ n) a)) := by
          apply hone
          apply Finset.mem_union_left
          exact mem_allFaceDarts_of_sameCycle ha ⟨n, by simp [zpow_natCast]⟩
        _ = U.face ((U.face ^ n) (f a)) := congrArg U.face (ih a ha)
  cases i with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n d hd
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
    have hd' : (T.face ^ (n + 1)).symm d ∈ allFaceDarts hF s := by
      apply mem_allFaceDarts_of_sameCycle hd
      refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      rfl
    apply (U.face ^ (n + 1)).injective
    rw [Equiv.apply_symm_apply]
    simpa only [Equiv.apply_symm_apply] using (hnat (n + 1) _ hd').symm

/-- An arbitrary extension of the locally transported faces. -/
noncomputable def faceMapOn (f : T.Dart → U.Dart) (s : Finset T.Dart) (F : T.Face) : U.Face :=
  if h : ∃ d ∈ s, T.leftFace d = F then U.leftFace (f h.choose) else U.leftFace U.root

theorem faceMapOn_leftFace (f : T.Dart → U.Dart) {s : Finset T.Dart}
    (hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite)
    (hv : ∀ d ∈ near T ((localDarts hF s).sup
      fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      f (T.vertex d) = U.vertex (f d))
    (he : ∀ d ∈ near T ((localDarts hF s).sup
      fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      ∀ e ∈ near T ((localDarts hF s).sup
        fun d => T.graph.dist (T.origin T.root) (T.origin d)),
      T.edge d = e ↔ U.edge (f d) = f e)
    (d : T.Dart) (hd : d ∈ s) :
    faceMapOn (U := U) f s (T.leftFace d) = U.leftFace (f d) := by
  have h : ∃ e ∈ s, T.leftFace e = T.leftFace d := ⟨d, hd, rfl⟩
  rw [faceMapOn, dite_eq_left h]
  have hc := h.choose_spec
  apply Quotient.sound
  obtain ⟨i, hi⟩ := Quotient.exact hc.2
  refine ⟨i, ?_⟩
  exact (map_face_zpow f hF hv he i (mem_allFaceDarts_self hc.1)).symm.trans
    (congrArg f hi)

/-- On a planar map with finite faces, every simple cycle has a face potential. -/
theorem existsPotential_of_isPlanar (T : RootedMap) (hplanar : T.IsPlanar)
    (hF : ∀ d : T.Dart, {e | T.face.SameCycle d e}.Finite) : ExistsPotential T := by
  intro c hc
  apply exists_facePotential_of_ker_le
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  let base := localBase c x
  let r := (localDarts hF base).sup fun d => T.graph.dist (T.origin T.root) (T.origin d)
  have hcb {d : T.Dart} (hd : d ∈ c) : d ∈ base := by
    simp [base, localBase, List.mem_toFinset, hd]
  have hsb {d : T.Dart} (hd : d ∈ x.support) : d ∈ base := by
    simp [base, localBase, hd]
  have hse {d : T.Dart} (hd : d ∈ x.support) : T.edge d ∈ base := by
    change T.edge d ∈ localBase c x
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  have hn {d : T.Dart} (hd : d ∈ localDarts hF base) : d ∈ near T r := by
    exact mem_near_of_mem_localDarts hd
  obtain ⟨U, hU, f, hf, hroot, hv, he⟩ := hplanar r
  have hnc : (c.map f).Nodup := by
    apply hc.nodup.map_on
    intro a ha b hb hab
    exact hf.injOn (hn (mem_localDarts_of_base (hcb ha)))
      (hn (mem_localDarts_of_base (hcb hb))) hab
  have hcn : c.map f ≠ [] := by simpa using hc.nonempty
  have hnear (d : T.Dart) (hd : d ∈ c) : d ∈ near T r ∧ T.edge d ∈ near T r := by
    have hd' : d ∈ localDarts hF base := mem_localDarts_of_base (hcb hd)
    exact ⟨hn hd', hn (edge_mem_localDarts hd')⟩
  have hcw : ∃ v, Walk v (c.map f) v := by
    obtain ⟨v, hw⟩ := hc.closed
    exact ⟨vertexMap (U := U) (r := r) f v, map_walk f hf hv he hnear hw⟩
  have hdiv := divergence_chainFlow_of_closed_walk (T := U) hnc hcn hcw
  obtain ⟨φ, hφ⟩ := exists_facePotential_of_isFinitePlanar U hU (chainFlow (c.map f))
    (chainFlow_alternating (c.map f)) hdiv
  let ψ : T.Face → ℚ := fun F => φ (faceMapOn (U := U) f base F)
  have hm (a : T.Dart) (ha : a ∈ localDarts hF base) : f a ∈ c.map f ↔ a ∈ c := by
    constructor
    · intro ha'
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha'
      have hba' : b = a := hf.injOn (hn (mem_localDarts_of_base (hcb hb))) (hn ha) hba
      simpa only [hba'] using hb
    · intro ha'
      exact List.mem_map.mpr ⟨a, ha', rfl⟩
  have hp (d : T.Dart) (hd : d ∈ x.support) :
      chainFlow c d = ψ (T.leftFace d) - ψ (T.leftFace (T.edge d)) := by
    have hdL : d ∈ localDarts hF base := mem_localDarts_of_base (hsb hd)
    have heL : T.edge d ∈ localDarts hF base := mem_localDarts_of_base (hse hd)
    have hedge : U.edge (f d) = f (T.edge d) := (he d (hn hdL) (T.edge d) (hn heL)).mp rfl
    have hflow : chainFlow c d = chainFlow (c.map f) (f d) := by
      simp only [chainFlow, hm d hdL, hedge, hm (T.edge d) heL]
    rw [hflow, hφ]
    exact congrArg₂ (· - ·) (congrArg φ (faceMapOn_leftFace f hF hv he d (hsb hd)).symm)
      ((congrArg (fun a => φ (U.leftFace a)) hedge).trans
        (congrArg φ (faceMapOn_leftFace f hF hv he (T.edge d) (hse hd)).symm))
  calc
    (dartEval (chainFlow c)) x =
        (dartEval (fun d => ψ (T.leftFace d) - ψ (T.leftFace (T.edge d)))) x := by
      apply Finsupp.sum_congr
      intro d hd
      change x d • chainFlow c d = x d • (ψ (T.leftFace d) - ψ (T.leftFace (T.edge d)))
      rw [hp d hd]
    _ = ((Finsupp.linearCombination ℚ ψ).comp (faceCoboundaryFinsupp T)) x :=
      LinearMap.congr_fun (dartEval_faceCoboundary ψ) x
    _ = 0 := by
      change (Finsupp.linearCombination ℚ ψ) ((faceCoboundaryFinsupp T) x) = 0
      rw [hx]
      simp

end K5Potential
end PeelingD2
end PlanarMapsGrowthFragmentations
