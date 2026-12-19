/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PlanarMapsGrowthFragmentations.Peeling.Regions

/-!
# Face potentials on planar maps

An alternating dart function with zero divergence is a sum over faces in every finite planar map.
Local agreement with finite planar maps extends this fact to planar maps with finite faces, and in
particular to triangulations.
-/

@[expose] public section

open Set
open scoped Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2
namespace K5Potential

variable {T : RootedMap}

/-- Alternating functions on the darts of a map. -/
def alternating (T : RootedMap) : Submodule ℚ (T.Dart → ℚ) where
  carrier := {ω | ∀ d, ω (T.edge d) = -ω d}
  zero_mem' := by simp
  add_mem' := by
    intro ω ω' hω hω' d
    change ∀ d, ω (T.edge d) = -ω d at hω
    change ∀ d, ω' (T.edge d) = -ω' d at hω'
    simp only [Pi.add_apply, hω, hω']
    ring
  smul_mem' := by
    intro a ω hω d
    change ∀ d, ω (T.edge d) = -ω d at hω
    simp only [Pi.smul_apply, hω, smul_neg]

/-- The next dart around a vertex has the same origin. -/
theorem origin_vertex (d : T.Dart) : T.origin (T.vertex d) = T.origin d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- Moving along a face preserves the face on the left. -/
theorem leftFace_face (d : T.Dart) : T.leftFace (T.face d) = T.leftFace d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- Rotation around a vertex exchanges the two sides of a dart. -/
theorem leftFace_vertex (d : T.Dart) : T.leftFace (T.vertex d) = T.leftFace (T.edge d) := by
  simpa only [RootedMap.face, Equiv.coe_trans, Function.comp_apply, T.edge_edge] using
    leftFace_face (T.edge d)

/-- The finite orbit of a dart under rotation around its origin. -/
noncomputable def vertexOrbit (d : T.Dart) : Finset T.Dart := (T.locallyFinite d).toFinset

@[simp]
theorem mem_vertexOrbit {d e : T.Dart} : e ∈ vertexOrbit d ↔ T.vertex.SameCycle d e := by
  simp [vertexOrbit]

/-- The sum of a dart function around the origin of `d`. -/
noncomputable def vertexSum (ω : T.Dart → ℚ) (d : T.Dart) : ℚ :=
  ∑ e ∈ vertexOrbit d, ω e

/-- Divergence, viewed as a function on vertices. -/
noncomputable def divergence (ω : T.Dart → ℚ) (v : T.Vertex) : ℚ :=
  vertexSum ω (Quotient.out v)

/-- Coboundary of a function on vertices, as an alternating dart function. -/
noncomputable def vertexCoboundary (T : RootedMap) :
    (T.Vertex → ℚ) →ₗ[ℚ] alternating T where
  toFun x := ⟨fun d => x (T.target d) - x (T.origin d), by
    intro d
    simp only [RootedMap.target, T.edge_edge]
    ring⟩
  map_add' x y := by
    ext d
    simp
    ring
  map_smul' a x := by
    ext d
    simp
    ring

/-- Coboundary of a function on faces, as an alternating dart function. -/
noncomputable def faceCoboundary (T : RootedMap) :
    (T.Face → ℚ) →ₗ[ℚ] alternating T where
  toFun φ := ⟨fun d => φ (T.leftFace d) - φ (T.leftFace (T.edge d)), by
    intro d
    simp only [T.edge_edge]
    ring⟩
  map_add' φ ψ := by
    ext d
    simp
    ring
  map_smul' a φ := by
    ext d
    simp
    ring

/-- The divergence of an alternating function, as a linear map. -/
noncomputable def divergenceLinear (T : RootedMap) :
    alternating T →ₗ[ℚ] (T.Vertex → ℚ) where
  toFun ω := divergence ω
  map_add' ω ω' := by
    funext v
    simp [divergence, vertexSum, Finset.sum_add_distrib]
  map_smul' a ω := by
    funext v
    simp [divergence, vertexSum, Finset.mul_sum]


/-- A dart function invariant under both permutations is determined by its root value. -/
theorem eq_root_of_invariants {α : Type*} (f : T.Dart → α)
    (he : ∀ d, f (T.edge d) = f d) (hv : ∀ d, f (T.vertex d) = f d) (d : T.Dart) :
    f d = f T.root := by
  have hperm (g : Equiv.Perm T.Dart) (hg : g ∈ Subgroup.closure {T.edge, T.vertex}) :
      ∀ e, f (g e) = f e := by
    induction hg using Subgroup.closure_induction with
    | mem g hm =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact he
      · exact hv
    | one => exact fun _ => rfl
    | mul g h _ _ hg hh => exact fun e => (hg (h e)).trans (hh e)
    | inv g _ hg =>
      intro e
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hg (g.symm e)).symm
  obtain ⟨g, hg, rfl⟩ := T.connected d
  exact hperm g hg T.root

/-- The vertex coboundary vanishes exactly on constant functions. -/
theorem vertexCoboundary_eq_zero_iff (x : T.Vertex → ℚ) :
    vertexCoboundary T x = 0 ↔ ∀ d, x (T.origin d) = x (T.origin T.root) := by
  constructor
  · intro hx d
    apply eq_root_of_invariants (fun e => x (T.origin e))
    · intro e
      have h := congrArg (fun ω : alternating T => ω.1 e) hx
      change x (T.target e) - x (T.origin e) = 0 at h
      exact sub_eq_zero.mp h
    · intro e
      rw [origin_vertex]
  · intro hx
    ext d
    change x (T.origin (T.edge d)) - x (T.origin d) = 0
    rw [hx (T.edge d), hx d, sub_self]

/-- The face coboundary vanishes exactly on constant functions. -/
theorem faceCoboundary_eq_zero_iff (φ : T.Face → ℚ) :
    faceCoboundary T φ = 0 ↔ ∀ d, φ (T.leftFace d) = φ (T.leftFace T.root) := by
  constructor
  · intro hφ d
    apply eq_root_of_invariants (fun e => φ (T.leftFace e))
    · intro e
      have h := congrArg (fun ω : alternating T => ω.1 e) hφ
      change φ (T.leftFace e) - φ (T.leftFace (T.edge e)) = 0 at h
      exact (sub_eq_zero.mp h).symm
    · intro e
      rw [leftFace_vertex]
      have h := congrArg (fun ω : alternating T => ω.1 e) hφ
      change φ (T.leftFace e) - φ (T.leftFace (T.edge e)) = 0 at h
      exact (sub_eq_zero.mp h).symm
  · intro hφ
    ext d
    change φ (T.leftFace d) - φ (T.leftFace (T.edge d)) = 0
    rw [hφ d, hφ (T.edge d), sub_self]

/-- The kernel of the vertex coboundary is the line of constants. -/
theorem ker_vertexCoboundary (T : RootedMap) :
    LinearMap.ker (vertexCoboundary T) = ℚ ∙ (1 : T.Vertex → ℚ) := by
  ext x
  rw [LinearMap.mem_ker, vertexCoboundary_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x (T.origin T.root), ?_⟩
    funext v
    obtain ⟨d⟩ := v
    change x (T.origin T.root) • (1 : ℚ) = x (T.origin d)
    simpa using (hx d).symm
  · rintro ⟨a, rfl⟩ d
    simp

/-- The kernel of the face coboundary is the line of constants. -/
theorem ker_faceCoboundary (T : RootedMap) :
    LinearMap.ker (faceCoboundary T) = ℚ ∙ (1 : T.Face → ℚ) := by
  ext φ
  rw [LinearMap.mem_ker, faceCoboundary_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · intro hφ
    refine ⟨φ (T.leftFace T.root), ?_⟩
    funext F
    obtain ⟨d⟩ := F
    change φ (T.leftFace T.root) • (1 : ℚ) = φ (T.leftFace d)
    simpa using (hφ d).symm
  · rintro ⟨a, rfl⟩ d
    simp

/-- The constant vertex functions form a one-dimensional space. -/
theorem finrank_ker_vertexCoboundary (T : RootedMap) :
    Module.finrank ℚ (LinearMap.ker (vertexCoboundary T)) = 1 := by
  rw [ker_vertexCoboundary]
  apply finrank_span_singleton
  intro h
  have h' := congrFun h (T.origin T.root)
  norm_num at h'

/-- The constant face functions form a one-dimensional space. -/
theorem finrank_ker_faceCoboundary (T : RootedMap) :
    Module.finrank ℚ (LinearMap.ker (faceCoboundary T)) = 1 := by
  rw [ker_faceCoboundary]
  apply finrank_span_singleton
  intro h
  have h' := congrFun h (T.leftFace T.root)
  norm_num at h'


/-- A chosen dart representing each edge. -/
noncomputable def edgeRep (e : T.Edge) : T.Dart := Quotient.out e

/-- The chosen edge representative really represents its edge. -/
theorem edgeRep_spec (e : T.Edge) : Quotient.mk _ (edgeRep e) = e := Quotient.out_eq e

/-- An edge orbit has exactly the two orientations of one edge. -/
theorem edge_sameCycle_iff (d e : T.Dart) :
    T.edge.SameCycle d e ↔ e = d ∨ e = T.edge d := by
  constructor
  · rintro ⟨i, hi⟩
    have h₂ : T.edge ^ (2 : ℤ) = 1 := by
      ext x
      simp [pow_two, T.edge_edge]
    rw [zpow_eq_zpow_emod i h₂] at hi
    have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h with h | h <;> simp_all
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

/-- The quotient edge of a dart and of its opposite coincide. -/
theorem edge_quotient_opposite (d : T.Dart) :
    (Quotient.mk _ (T.edge d) : T.Edge) = Quotient.mk _ d :=
  Quotient.sound ((edge_sameCycle_iff d (T.edge d)).mpr (Or.inr rfl)).symm

/-- Evaluation of alternating functions at chosen edge representatives. -/
noncomputable def alternatingEval (T : RootedMap) :
    alternating T →ₗ[ℚ] (T.Edge → ℚ) where
  toFun ω e := ω.1 (edgeRep e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A chosen representative is one of the two orientations of its edge. -/
theorem edgeRep_eq_or (d : T.Dart) :
    edgeRep (Quotient.mk _ d) = d ∨ edgeRep (Quotient.mk _ d) = T.edge d := by
  have hc := (Quotient.exact (edgeRep_spec (Quotient.mk _ d))).symm
  exact (edge_sameCycle_iff d _).mp hc

/-- Extend a function on edges to an alternating function on darts. -/
noncomputable def edgeExtend (T : RootedMap) (x : T.Edge → ℚ) : alternating T :=
  ⟨fun d => if edgeRep (Quotient.mk _ d) = d then x (Quotient.mk _ d) else -x (Quotient.mk _ d), by
    intro d
    change (if edgeRep (Quotient.mk _ (T.edge d)) = T.edge d then x (Quotient.mk _ (T.edge d))
      else -x (Quotient.mk _ (T.edge d))) =
      -(if edgeRep (Quotient.mk _ d) = d then x (Quotient.mk _ d) else -x (Quotient.mk _ d))
    rw [edge_quotient_opposite]
    by_cases h : edgeRep (Quotient.mk _ d) = d
    · have hn : edgeRep (Quotient.mk _ d) ≠ T.edge d := by
        intro he
        exact T.edge_ne d (h.symm.trans he).symm
      rw [ite_eq_right hn, ite_eq_left h]
    · have hr : edgeRep (Quotient.mk _ d) = T.edge d := (edgeRep_eq_or d).resolve_left h
      rw [ite_eq_left hr, ite_eq_right h]
      simp⟩

@[simp]
theorem coe_edgeExtend (x : T.Edge → ℚ) (d : T.Dart) :
    (edgeExtend T x).1 d =
      if edgeRep (Quotient.mk _ d) = d then x (Quotient.mk _ d) else -x (Quotient.mk _ d) := rfl

/-- Edge extension is linear. -/
noncomputable def edgeExtendLinear (T : RootedMap) : (T.Edge → ℚ) →ₗ[ℚ] alternating T where
  toFun := edgeExtend T
  map_add' x y := by
    ext d
    change (if edgeRep (Quotient.mk _ d) = d then (x + y) (Quotient.mk _ d)
      else -(x + y) (Quotient.mk _ d)) =
      (if edgeRep (Quotient.mk _ d) = d then x (Quotient.mk _ d) else -x (Quotient.mk _ d)) +
      if edgeRep (Quotient.mk _ d) = d then y (Quotient.mk _ d) else -y (Quotient.mk _ d)
    by_cases h : edgeRep (Quotient.mk _ d) = d
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      change x (Quotient.mk _ d) + y (Quotient.mk _ d) = _
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      change -(x (Quotient.mk _ d) + y (Quotient.mk _ d)) = _
      ring
  map_smul' a x := by
    ext d
    change (if edgeRep (Quotient.mk _ d) = d then (a • x) (Quotient.mk _ d)
      else -(a • x) (Quotient.mk _ d)) =
      a • (if edgeRep (Quotient.mk _ d) = d then x (Quotient.mk _ d) else -x (Quotient.mk _ d))
    by_cases h : edgeRep (Quotient.mk _ d) = d
    · rw [ite_eq_left h, ite_eq_left h]
      change a * x (Quotient.mk _ d) = a * x (Quotient.mk _ d)
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      change -(a * x (Quotient.mk _ d)) = a * -x (Quotient.mk _ d)
      ring

/-- Evaluation and extension are inverse on alternating functions. -/
theorem alternatingEval_edgeExtend (x : T.Edge → ℚ) :
    alternatingEval T (edgeExtendLinear T x) = x := by
  funext e
  obtain ⟨d⟩ := e
  let e : T.Edge := Quotient.mk _ d
  change (edgeExtend T x).1 (edgeRep e) = x e
  rw [coe_edgeExtend]
  have he : edgeRep (Quotient.mk _ (edgeRep e)) = edgeRep e := by rw [edgeRep_spec]
  rw [ite_eq_left he, edgeRep_spec]

/-- Extension and evaluation are inverse on functions on edges. -/
theorem edgeExtend_alternatingEval (ω : alternating T) :
    edgeExtendLinear T (alternatingEval T ω) = ω := by
  ext d
  change (if edgeRep (Quotient.mk _ d) = d then ω.1 (edgeRep (Quotient.mk _ d))
    else -ω.1 (edgeRep (Quotient.mk _ d))) = ω.1 d
  by_cases h : edgeRep (Quotient.mk _ d) = d
  · rw [ite_eq_left h, h]
  · have hr : edgeRep (Quotient.mk _ d) = T.edge d := (edgeRep_eq_or d).resolve_left h
    rw [ite_eq_right h, hr, ω.2 d, neg_neg]

/-- Alternating dart functions are equivalent to functions on edges. -/
noncomputable def alternatingEquiv (T : RootedMap) : alternating T ≃ₗ[ℚ] (T.Edge → ℚ) :=
  LinearEquiv.ofBijective (alternatingEval T) ⟨
    fun ω ω' h => by
      calc
        ω = edgeExtendLinear T (alternatingEval T ω) := (edgeExtend_alternatingEval ω).symm
        _ = edgeExtendLinear T (alternatingEval T ω') := congrArg _ h
        _ = ω' := edgeExtend_alternatingEval ω',
    fun x => ⟨edgeExtendLinear T x, alternatingEval_edgeExtend x⟩⟩

/-- The dimension of alternating dart functions is the number of edges. -/
theorem finrank_alternating (T : RootedMap) [Finite T.Dart] :
    Module.finrank ℚ (alternating T) = Nat.card T.Edge := by
  let : Finite T.Edge := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Edge
  rw [alternatingEquiv T |>.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

theorem vertexSum_eq_of_sameCycle (ω : T.Dart → ℚ) {a b : T.Dart}
    (h : T.vertex.SameCycle a b) : vertexSum ω a = vertexSum ω b := by
  unfold vertexSum
  congr 1
  ext e
  simp only [mem_vertexOrbit]
  exact ⟨fun hae => h.symm.trans hae, fun hbe => h.trans hbe⟩

@[simp]
theorem divergence_origin (ω : T.Dart → ℚ) (d : T.Dart) :
    divergence ω (T.origin d) = vertexSum ω d := by
  apply vertexSum_eq_of_sameCycle
  exact Quotient.exact (Quotient.out_eq (T.origin d))

set_option maxHeartbeats 400000 in
theorem sum_origin_mul_divergence [Fintype T.Dart] [Fintype T.Vertex]
    (ω : T.Dart → ℚ) (x : T.Vertex → ℚ) :
    ∑ v, x v * divergence ω v = ∑ d, x (T.origin d) * ω d := by
  calc
    ∑ v, x v * divergence ω v =
        ∑ v, ∑ d : {d // T.origin d = v}, x v * ω d := by
      apply Finset.sum_congr rfl
      intro v _
      obtain ⟨d⟩ := v
      change x (T.origin d) * divergence ω (T.origin d) =
        ∑ e : {e // T.origin e = T.origin d}, x (T.origin d) * ω e
      rw [divergence_origin, vertexSum, Finset.mul_sum]
      apply Finset.sum_subtype
      intro e
      rw [mem_vertexOrbit]
      exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩
    _ = ∑ v, ∑ d : {d // T.origin d = v}, x (T.origin d) * ω d := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro d _
      rw [d.2]
    _ = ∑ d, x (T.origin d) * ω d :=
      Fintype.sum_fiberwise (M := ℚ) (κ := T.Vertex) T.origin
        (fun d => x (T.origin d) * ω d)

theorem sum_target_mul [Fintype T.Dart] (ω : alternating T) (x : T.Vertex → ℚ) :
    ∑ d, x (T.target d) * ω.1 d = -∑ d, x (T.origin d) * ω.1 d := by
  calc
    ∑ d, x (T.target d) * ω.1 d = ∑ d, x (T.target (T.edge d)) * ω.1 (T.edge d) := by
      symm
      exact Equiv.sum_comp T.edge (fun d => x (T.target d) * ω.1 d)
    _ = ∑ d, x (T.origin d) * -ω.1 d := by
      apply Finset.sum_congr rfl
      intro d _
      change x (T.origin (T.edge (T.edge d))) * ω.1 (T.edge d) = _
      rw [T.edge_edge, ω.2]
    _ = -∑ d, x (T.origin d) * ω.1 d := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem vertexCoboundary_pairing [Fintype T.Dart] [Fintype T.Vertex]
    (ω : alternating T) (x : T.Vertex → ℚ) :
    ∑ d, (vertexCoboundary T x).1 d * ω.1 d =
      (-2 : ℚ) * ∑ v, x v * divergence ω.1 v := by
  rw [sum_origin_mul_divergence]
  change ∑ d, (x (T.target d) - x (T.origin d)) * ω.1 d = _
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sum_target_mul]
  ring

theorem vertexCoboundary_pairing_eq_zero [Fintype T.Dart] [Fintype T.Vertex]
    (ω : alternating T)
    (h : ∀ x : T.Vertex → ℚ, ∑ d, (vertexCoboundary T x).1 d * ω.1 d = 0) :
    divergenceLinear T ω = 0 := by
  funext v
  have hv := vertexCoboundary_pairing ω (fun w => if w = v then 1 else 0)
  rw [h] at hv
  have hs : ∑ w, (if w = v then (1 : ℚ) else 0) * divergence ω.1 w = divergence ω.1 v := by
    classical
    simp
  rw [hs] at hv
  change divergence ω.1 v = 0
  linear_combination (1 / 2 : ℚ) * hv

theorem sum_vertexOrbit_comp (f : T.Dart → ℚ) (d : T.Dart) :
    ∑ e ∈ vertexOrbit d, f (T.vertex e) = ∑ e ∈ vertexOrbit d, f e := by
  apply Finset.sum_equiv T.vertex
  · intro e
    simp only [mem_vertexOrbit, Equiv.Perm.sameCycle_apply_right]
  · intro e _
    rfl

theorem vertexSum_faceCoboundary (φ : T.Face → ℚ) (d : T.Dart) :
    vertexSum (faceCoboundary T φ).1 d = 0 := by
  change (∑ e ∈ vertexOrbit d,
    (φ (T.leftFace e) - φ (T.leftFace (T.edge e)))) = 0
  simp_rw [← leftFace_vertex]
  rw [Finset.sum_sub_distrib, sum_vertexOrbit_comp (fun e => φ (T.leftFace e)) d]
  simp

@[simp]
theorem divergence_faceCoboundary (φ : T.Face → ℚ) :
    divergenceLinear T (faceCoboundary T φ) = 0 := by
  funext v
  obtain ⟨d⟩ := v
  change divergence (faceCoboundary T φ).1 (T.origin d) = 0
  rw [divergence_origin]
  exact vertexSum_faceCoboundary φ d

/-- The dot product on alternating dart functions. -/
noncomputable def alternatingPairing (T : RootedMap) [Fintype T.Dart] :
    LinearMap.BilinForm ℚ (alternating T) where
  toFun ω :=
    { toFun := fun ω' => ∑ d, ω.1 d * ω'.1 d
      map_add' := by
        intro a b
        simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
        change ∑ d, ω.1 d * (a * b.1 d) = a * ∑ d, ω.1 d * b.1 d
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring }
  map_add' a b := by
    ext c
    simp only [Pi.add_apply, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [add_mul]
    exact Finset.sum_add_distrib
  map_smul' a b := by
    ext c
    simp only [Pi.smul_apply, Submodule.coe_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    change (∑ d, (a * b.1 d) * c.1 d) = a * ∑ d, b.1 d * c.1 d
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring

theorem alternatingPairing_nondegenerate (T : RootedMap) [Fintype T.Dart] :
    (alternatingPairing T).Nondegenerate := by
  constructor <;> intro ω hω
  · have hs : ∑ d, ω.1 d * ω.1 d = 0 := hω ω
    ext d
    have hd : ω.1 d * ω.1 d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg (ω.1 e))).mp hs d
        (Finset.mem_univ d)
    exact mul_self_eq_zero.mp hd
  · have hs : ∑ d, ω.1 d * ω.1 d = 0 := hω ω
    ext d
    have hd : ω.1 d * ω.1 d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg (ω.1 e))).mp hs d
        (Finset.mem_univ d)
    exact mul_self_eq_zero.mp hd

/-- Zero divergence is orthogonal to all vertex coboundaries. -/
theorem ker_divergenceLinear (T : RootedMap) [Fintype T.Dart] [Fintype T.Vertex] :
    LinearMap.ker (divergenceLinear T) =
      (alternatingPairing T).orthogonal (LinearMap.range (vertexCoboundary T)) := by
  ext ω
  rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h n hn
    change divergence ω.1 = 0 at h
    obtain ⟨x, rfl⟩ := hn
    change ∑ d, (vertexCoboundary T x).1 d * ω.1 d = 0
    rw [vertexCoboundary_pairing, h]
    simp
  · intro h
    apply vertexCoboundary_pairing_eq_zero
    intro x
    exact h (vertexCoboundary T x) ⟨x, rfl⟩

/-- Face coboundaries have zero divergence. -/
theorem range_faceCoboundary_le_ker_divergenceLinear (T : RootedMap) :
    LinearMap.range (faceCoboundary T) ≤ LinearMap.ker (divergenceLinear T) := by
  rintro ω ⟨φ, rfl⟩
  rw [LinearMap.mem_ker]
  exact divergence_faceCoboundary φ

/-- The vertex coboundary has rank one less than the number of vertices. -/
theorem finrank_range_vertexCoboundary (T : RootedMap) [Finite T.Dart] :
    Module.finrank ℚ (LinearMap.range (vertexCoboundary T)) = Nat.card T.Vertex - 1 := by
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Vertex
  have h := (vertexCoboundary T).finrank_range_add_finrank_ker
  rw [finrank_ker_vertexCoboundary, Module.finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- The face coboundary has rank one less than the number of faces. -/
theorem finrank_range_faceCoboundary (T : RootedMap) [Finite T.Dart] :
    Module.finrank ℚ (LinearMap.range (faceCoboundary T)) = Nat.card T.Face - 1 := by
  let : Finite T.Face := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Face
  have h := (faceCoboundary T).finrank_range_add_finrank_ker
  rw [finrank_ker_faceCoboundary, Module.finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- Zero-divergence alternating functions have dimension `E - V + 1`. -/
theorem finrank_ker_divergenceLinear (T : RootedMap) [Finite T.Dart] :
    Module.finrank ℚ (LinearMap.ker (divergenceLinear T)) =
      Nat.card T.Edge - (Nat.card T.Vertex - 1) := by
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Vertex
  let := Fintype.ofFinite T.Dart
  rw [ker_divergenceLinear,
    LinearMap.BilinForm.finrank_orthogonal (alternatingPairing_nondegenerate T),
    finrank_range_vertexCoboundary, finrank_alternating]

/-- On a finite planar map, zero-divergence alternating functions are face coboundaries. -/
theorem range_faceCoboundary_eq_ker_divergenceLinear (T : RootedMap)
    (hT : T.IsFinitePlanar) :
    LinearMap.range (faceCoboundary T) = LinearMap.ker (divergenceLinear T) := by
  let := hT.1
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  apply Submodule.eq_of_le_of_finrank_eq (range_faceCoboundary_le_ker_divergenceLinear T)
  rw [finrank_range_faceCoboundary, finrank_ker_divergenceLinear]
  let : Nonempty T.Vertex := ⟨T.origin T.root⟩
  have hv : 0 < Nat.card T.Vertex := Nat.card_pos
  have hE := hT.2
  omega

/-- Every alternating zero-divergence function on a finite planar map has a face potential. -/
theorem exists_facePotential_of_isFinitePlanar (T : RootedMap) (hT : T.IsFinitePlanar)
    (ω : T.Dart → ℚ) (hω : ∀ d, ω (T.edge d) = -ω d)
    (hdiv : divergenceLinear T ⟨ω, hω⟩ = 0) :
    ∃ φ : T.Face → ℚ, ∀ d, ω d = φ (T.leftFace d) - φ (T.leftFace (T.edge d)) := by
  have hmem : (⟨ω, hω⟩ : alternating T) ∈ LinearMap.ker (divergenceLinear T) := hdiv
  rw [← range_faceCoboundary_eq_ker_divergenceLinear T hT] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨φ, fun d => ?_⟩
  have hd := congrArg (fun z : alternating T => z.1 d) hφ
  exact hd.symm

end K5Potential
end PeelingD2
end PlanarMapsGrowthFragmentations
