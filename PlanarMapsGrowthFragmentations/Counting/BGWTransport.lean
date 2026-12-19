/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
public import PlanarMapsGrowthFragmentations.Counting.MapIso

/-!
# Transport of finite triangulations to BGW's rotation systems
-/

@[expose] public section

open Set BGW.RandomMaps

namespace PlanarMapsGrowthFragmentations
namespace Enumeration
open Counting Triangulation

theorem rotationConnected_iff {D : Type} (a v : Equiv.Perm D) (r : D) :
    RotationConnected a v ↔ ∀ d, ∃ g ∈ Subgroup.closure {a, v}, g r = d := by
  let G := Subgroup.closure ({a, v} : Set (Equiv.Perm D))
  have ha : a ∈ G := Subgroup.subset_closure (by simp)
  have hv : v ∈ G := Subgroup.subset_closure (by simp)
  have hmem {g : Equiv.Perm D}
      (h : g = a ∨ g = a.symm ∨ g = v ∨ g = v.symm) : g ∈ G := by
    rcases h with rfl | rfl | rfl | rfl
    · exact ha
    · exact G.inv_mem ha
    · exact hv
    · exact G.inv_mem hv
  constructor
  · intro h d
    obtain ⟨gs, hgs, hg⟩ := h r d
    rw [← hg]
    clear hg h d
    suffices ∀ (x : D) (l : List (Equiv.Perm D)), (∀ g ∈ l, g ∈ G) →
        ∃ g ∈ G, g x = l.foldl (fun x g => g x) x by
      exact this r gs fun g hg => hmem (hgs g hg)
    intro x l
    induction l generalizing x with
    | nil => exact fun _ => ⟨1, G.one_mem, rfl⟩
    | cons g l ih =>
      intro hl
      obtain ⟨k, hk, he⟩ := ih (g x) fun q hq => hl q (List.mem_cons_of_mem _ hq)
      exact ⟨k * g, G.mul_mem hk (hl g (by simp)), he⟩
  · intro h x y
    obtain ⟨g, hg, hx⟩ := h x
    obtain ⟨k, hk, hy⟩ := h y
    have reach (q : Equiv.Perm D) (hq : q ∈ G) (d : D) :
        ∃ gs : List (Equiv.Perm D),
          (∀ b ∈ gs, b = a ∨ b = a.symm ∨ b = v ∨ b = v.symm) ∧
            gs.foldl (fun x g => g x) d = q d := by
      induction hq using Subgroup.closure_induction generalizing d with
      | mem q hq =>
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        exact ⟨[q], by simpa using hq.imp id (fun h => Or.inr (Or.inl h)), rfl⟩
      | one => exact ⟨[], by simp, rfl⟩
      | mul q s _ _ iq is =>
        obtain ⟨l, hl, h₁⟩ := is d
        obtain ⟨m, hm, h₂⟩ := iq (s d)
        exact ⟨l ++ m, fun b hb => (List.mem_append.mp hb).elim (hl b) (hm b),
          by rw [List.foldl_append, h₁, h₂]; rfl⟩
      | inv q _ ih =>
        obtain ⟨l, hl, he⟩ := ih (q.symm d)
        have rev (l : List (Equiv.Perm D)) (z : D) :
            (l.reverse.map Equiv.symm).foldl (fun x g => g x)
              (l.foldl (fun x g => g x) z) = z := by
          induction l generalizing z with
          | nil => rfl
          | cons b l ih =>
            rw [List.reverse_cons, List.map_append, List.foldl_cons, List.foldl_append, ih]
            exact b.symm_apply_apply z
        refine ⟨l.reverse.map Equiv.symm, ?_, ?_⟩
        · intro b hb
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
          rcases hl c (List.mem_reverse.mp hc) with rfl | rfl | rfl | rfl <;> simp
        · simpa [he] using rev l (q.symm d)
    obtain ⟨l, hl, he⟩ := reach (k * g⁻¹) (G.mul_mem hk (G.inv_mem hg)) x
    exact ⟨l, hl, by rw [he, ← hx]; simp [hy]⟩

private theorem edge_card (T : RootedMap) [Finite T.Dart] :
    Nat.card T.Dart = 2 * Nat.card T.Edge := by
  classical
  let := Fintype.ofFinite T.Dart
  let : Finite T.Edge := inferInstanceAs (Finite (Quotient _))
  let := Fintype.ofFinite T.Edge
  let π : T.Dart → T.Edge := Quotient.mk _
  have hs (d e : T.Dart) : T.edge.SameCycle d e ↔ e = d ∨ e = T.edge d := by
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
  have hc (x : T.Edge) : Nat.card {d // π d = x} = 2 := by
    refine Quotient.inductionOn x fun d => ?_
    let f : Bool → {e // π e = Quotient.mk _ d} :=
      fun b => if b then ⟨T.edge d, Quotient.sound ((hs _ _).2 (Or.inr rfl)).symm⟩ else ⟨d, rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        cases a <;> cases b <;> try rfl
        · exact (T.edge_ne d (congrArg Subtype.val h).symm).elim
        · exact (T.edge_ne d (congrArg Subtype.val h)).elim
      · rintro ⟨e, he⟩
        rcases (hs d e).mp (Quotient.exact he.symm) with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    simp
  -- Sum the two darts in each edge orbit.
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← @Fintype.card_congr _ _ (Sigma.instFintype) _ (Equiv.sigmaFiberEquiv π),
    Fintype.card_sigma]
  simp [← Nat.card_eq_fintype_card, hc, Nat.mul_comm]

def rawMap {m : ℕ} (R : RawBoundaryMap m) : RootedMap where
  Dart := Fin (2 * m)
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  root := R.rootDart
  edge_edge := R.rotation.edge_involutive
  edge_ne := R.rotation.edge_fixedPointFree
  connected := (rotationConnected_iff _ _ _).mp R.rotation.connected
  locallyFinite := fun _ => Set.toFinite _

theorem rawMap_planar {m : ℕ} (R : RawBoundaryMap m) : (rawMap R).IsFinitePlanar := by
  have : Finite (rawMap R).Dart := inferInstanceAs (Finite (Fin (2 * m)))
  have h := edge_card (rawMap R)
  have hd : Nat.card (rawMap R).Dart = 2 * m := by simp [rawMap]
  have he : Nat.card (rawMap R).Edge = m := by omega
  refine ⟨‹Finite (rawMap R).Dart›, ?_⟩
  rw [he]
  exact R.rotation.genus_zero

private theorem raw_external {m : ℕ} (R : RawBoundaryMap m) (d : Fin (2 * m)) :
    (rawMap R).leftFace d = (rawMap R).externalFace ↔ R.IsExternal d :=
  R.orbit_eq_externalFace_iff d

private theorem raw_perimeter {m : ℕ} (R : RawBoundaryMap m) :
    (rawMap R).perimeter = R.perimeter :=
  Nat.card_congr (Equiv.subtypeEquivRight (raw_external R))

private theorem raw_inner {m : ℕ} (R : RawBoundaryMap m) :
    (rawMap R).innerVertices = R.innerVertexCount := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro x
  change (¬ ∃ d : Fin (2 * m), orbit R.rotation.vertex d = x ∧
    (rawMap R).leftFace d = (rawMap R).externalFace) ↔ _
  simp only [raw_external, not_exists, not_and]

theorem raw_simple {m : ℕ} (R : RawBoundaryMap m) :
    InjOn (RootedMap.origin (T := rawMap R))
      {d | (rawMap R).leftFace d = (rawMap R).externalFace} ↔ R.IsSimpleBoundary := by
  classical
  let f : R.ExternalDart → R.ExteriorVertex := fun d =>
    ⟨orbit R.rotation.vertex d.val, d.val, d.property, rfl⟩
  have hs : Function.Surjective f := by
    rintro ⟨x, d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩
  have hi : Function.Injective f ↔
      InjOn (RootedMap.origin (T := rawMap R))
        {d | (rawMap R).leftFace d = (rawMap R).externalFace} := by
    constructor
    · intro h a ha b hb hab
      exact congrArg Subtype.val
        (h (a₁ := ⟨a, (raw_external R a).mp ha⟩) (a₂ := ⟨b, (raw_external R b).mp hb⟩)
          (Subtype.ext hab))
    · intro h a b hab
      exact Subtype.ext (h ((raw_external R _).mpr a.property)
        ((raw_external R _).mpr b.property) (congrArg Subtype.val hab))
  rw [← hi]
  constructor
  · intro h
    exact (Nat.card_congr (Equiv.ofBijective f ⟨h, hs⟩)).symm
  · intro h
    have hc : Fintype.card R.ExternalDart = Fintype.card R.ExteriorVertex := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact h.symm
    exact hs.injective_of_finite (Fintype.equivOfCardEq hc)

theorem raw_triangle {m : ℕ} (R : RawBoundaryMap m) :
    (∀ d, (rawMap R).leftFace d ≠ (rawMap R).externalFace →
      {e | (rawMap R).leftFace e = (rawMap R).leftFace d}.ncard = 3) ↔
      R.IsTriangulation := by
  constructor
  · intro h f
    refine Quotient.inductionOn f fun d hd => ?_
    exact h d hd
  · exact fun h d hd => h (orbit _ d) hd

def ofRaw {m : ℕ} (R : RawBoundaryMap m) (hs : R.IsSimpleBoundary)
    (ht : R.IsTriangulation) : Triangulation where
  toRootedMap := rawMap R
  perimeter_pos := by rw [raw_perimeter]; exact R.perimeter_pos
  simple := (raw_simple R).mpr hs
  triangle := (raw_triangle R).mpr ht
  planar := fun r => ⟨rawMap R, rawMap_planar R, agreeUpTo_self _ r⟩


private theorem rotationConnected_congr {D E : Type} (f : D ≃ E) (a v : Equiv.Perm D)
    (h : RotationConnected a v) : RotationConnected (f.permCongr a) (f.permCongr v) := by
  let F := f.permCongrHom
  intro x y
  obtain ⟨gs, hs, he⟩ := h (f.symm x) (f.symm y)
  refine ⟨gs.map F, ?_, ?_⟩
  · intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    change F b = F a ∨ F b = (F a).symm ∨ F b = F v ∨ F b = (F v).symm
    rcases hs b hb with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (map_inv F a))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (map_inv F v)))
  · have hfold (l : List (Equiv.Perm D)) (d : D) :
          (l.map F).foldl (fun x g => g x) (f d) = f (l.foldl (fun x g => g x) d) := by
        induction l generalizing d with
        | nil => rfl
        | cons g l ih =>
          simpa only [List.map_cons, List.foldl_cons, show F g (f d) = f (g d) by
            change f (g (f.symm (f d))) = _
            rw [Equiv.symm_apply_apply]] using ih (g d)
    simpa [he] using hfold gs (f.symm x)

private noncomputable def numberDarts (T : RootedMap) [Finite T.Dart] :
    T.Dart ≃ Fin (2 * Nat.card T.Edge) :=
  (Finite.equivFin _).trans (finCongr (edge_card T))

private noncomputable def toRaw (T : RootedMap) (h : T.IsFinitePlanar) :
    RawBoundaryMap (Nat.card T.Edge) := by
  let := h.1
  let f := numberDarts T
  have ha (d : T.Dart) : f (T.edge d) = f.permCongr T.edge (f d) := by simp
  have hv (d : T.Dart) : f (T.vertex d) = f.permCongr T.vertex (f d) := by simp
  refine ⟨⟨f.permCongr T.edge, f.permCongr T.vertex, ?_, ?_, ?_, ?_⟩, f T.root⟩
  · intro d
    simp [Equiv.permCongr_apply, T.edge_edge]
  · intro d hd
    exact T.edge_ne (f.symm d) (f.injective (by simpa [Equiv.permCongr_apply] using hd))
  · exact rotationConnected_congr f _ _ ((rotationConnected_iff _ _ _).mpr T.connected)
  · have hface (d : T.Dart) :
        f (T.face d) = ((f.permCongr T.edge).trans (f.permCongr T.vertex)) (f d) := by
      change f (T.vertex (T.edge d)) = _
      rw [hv, ha]
      rfl
    rw [← Nat.card_congr (MapIso.cycles f hv), ← Nat.card_congr (MapIso.cycles f hface)]
    exact h.2

private noncomputable def numberIso (T : RootedMap) (h : T.IsFinitePlanar) :
    MapIso T (rawMap (toRaw T h)) := by
  let := h.1
  refine ⟨numberDarts T, rfl, ?_, ?_⟩
  · intro d
    change _ = (numberDarts T).permCongr T.edge ((numberDarts T) d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  · intro d
    change _ = (numberDarts T).permCongr T.vertex ((numberDarts T) d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl

private theorem toRaw_simple (T : Triangulation) (h : T.toRootedMap.IsFinitePlanar) :
    (toRaw T.toRootedMap h).IsSimpleBoundary := by
  apply (raw_simple _).mp
  let e := numberIso T.toRootedMap h
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := e.darts.surjective x
  obtain ⟨b, rfl⟩ := e.darts.surjective y
  apply congrArg e.darts
  apply T.simple ((e.external_iff a).mpr hx) ((e.external_iff b).mpr hy)
  exact e.vertices.injective (by simpa only [e.vertices_origin] using hxy)

private theorem toRaw_triangle (T : Triangulation) (h : T.toRootedMap.IsFinitePlanar) :
    (toRaw T.toRootedMap h).IsTriangulation := by
  apply (raw_triangle _).mp
  let e := numberIso T.toRootedMap h
  intro d hd
  obtain ⟨a, rfl⟩ := e.darts.surjective d
  have hcard : {b | T.toRootedMap.leftFace b = T.toRootedMap.leftFace a}.ncard =
      {b | (rawMap (toRaw T.toRootedMap h)).leftFace b =
        (rawMap (toRaw T.toRootedMap h)).leftFace (e.darts a)}.ncard :=
    Nat.card_congr (e.darts.subtypeEquiv (fun b =>
      e.faces.apply_eq_iff_eq.symm.trans (by rw [e.faces_leftFace, e.faces_leftFace]; rfl)))
  exact hcard.symm.trans (T.triangle a ((e.external_iff a).not.mpr hd))

private theorem raw_iso {m : ℕ} {R S : RawBoundaryMap m}
    {hr : R.IsSimpleBoundary} {ht : R.IsTriangulation}
    {hs : S.IsSimpleBoundary} {hu : S.IsTriangulation} :
    (ofRaw R hr ht).Iso (ofRaw S hs hu) ↔ RawBoundaryMapIso R S := by
  constructor
  · rintro ⟨f, hroot, hf⟩
    exact ⟨f, fun d => (hf d).1, fun d => (hf d).2, hroot⟩
  · rintro ⟨f, he, hv, hroot⟩
    exact ⟨f, hroot, fun d => ⟨he d, hv d⟩⟩

noncomputable def representative {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    RawBoundaryMap T.val.val.1 :=
  Classical.choose (BoundaryMap.ofRaw_surjective T.val.val.2)

theorem representative_eq {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    BoundaryMap.ofRaw (representative T) = T.val.val.2 :=
  Classical.choose_spec (BoundaryMap.ofRaw_surjective T.val.val.2)

theorem representative_simple {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    (representative T).IsSimpleBoundary := by
  rw [← BoundaryMap.isSimpleBoundary_ofRaw, representative_eq]
  exact T.val.property.1

theorem representative_triangle {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    (representative T).IsTriangulation := by
  rw [← BoundaryMap.isTriangulation_ofRaw, representative_eq]
  exact T.property.1

private noncomputable def fromBGW {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    triangulations n p := by
  let R := representative T
  let U := ofRaw R (representative_simple T) (representative_triangle T)
  refine ⟨Quotient.mk _ U, (mk_mem_triangulations_iff U n p).mpr
    ⟨inferInstanceAs (Finite (Fin (2 * T.val.val.1))), ?_, ?_⟩⟩
  · change (rawMap R).perimeter = p
    rw [raw_perimeter, ← BoundaryMap.perimeter_ofRaw, representative_eq]
    exact T.val.property.2
  · change (rawMap R).innerVertices = n
    rw [raw_inner, ← BoundaryMap.innerVertexCount_ofRaw, representative_eq]
    exact T.property.2

/-- The bijection with BGW preserves the root, perimeter and number of inner vertices. -/
@[no_expose] noncomputable def equivBGW (n p : ℕ) :
    SimpleBoundaryTriangulation n p ≃ triangulations n p := by
  apply Equiv.ofBijective fromBGW
  constructor
  · intro T U h
    have hc := Quotient.exact (congrArg Subtype.val h)
    obtain ⟨f, _, _⟩ := hc
    have he := Nat.card_congr f
    change Nat.card (Fin (2 * T.val.val.1)) = Nat.card (Fin (2 * U.val.val.1)) at he
    simp only [Nat.card_fin] at he
    have hm : T.val.val.1 = U.val.val.1 := by omega
    rcases T with ⟨⟨⟨m, t⟩, ht⟩, Ht⟩
    rcases U with ⟨⟨⟨k, u⟩, hu⟩, Hu⟩
    change m = k at hm
    subst k
    have hi := raw_iso.mp (Quotient.exact (congrArg Subtype.val h))
    have hg := BoundaryMap.ofRaw_eq_iff.mpr hi
    rw [representative_eq, representative_eq] at hg
    exact Subtype.ext (Subtype.ext (Sigma.ext rfl (heq_of_eq hg)))
  · intro q
    let T := Quotient.out q.val
    obtain ⟨hfin, hp, hn⟩ := out_spec q
    have h := finitePlanar_of_isPlanar T.planar
    let R := toRaw T.toRootedMap h
    let e := numberIso T.toRootedMap h
    have hs := toRaw_simple T h
    have ht := toRaw_triangle T h
    let U : SimpleBoundaryTriangulation n p :=
      ⟨⟨⟨Nat.card T.toRootedMap.Edge, BoundaryMap.ofRaw R⟩,
        (BoundaryMap.isSimpleBoundary_ofRaw _).mpr hs,
        (BoundaryMap.perimeter_ofRaw _).trans ((raw_perimeter _).symm.trans
          (e.perimeter.symm.trans hp))⟩,
        (BoundaryMap.isTriangulation_ofRaw _).mpr ht,
        (BoundaryMap.innerVertexCount_ofRaw _).trans ((raw_inner _).symm.trans
          (e.innerVertices.symm.trans hn))⟩
    have hrep : RawBoundaryMapIso (representative U) R :=
      BoundaryMap.ofRaw_eq_iff.mp (representative_eq U)
    refine ⟨U, Subtype.ext ?_⟩
    calc
      (fromBGW U).val = Quotient.mk _ (ofRaw R hs ht) :=
        Quotient.sound (raw_iso.mpr hrep)
      _ = Quotient.mk _ T := (Quotient.sound
        (show T.Iso (ofRaw R hs ht) from ⟨e.darts, e.root, fun d => ⟨e.edge d, e.vertex d⟩⟩)).symm
      _ = q.val := Quotient.out_eq _

/-- The class associated with a BGW triangulation is that of the map built from its
representative. -/
theorem equivBGW_val {n p : ℕ} (T : SimpleBoundaryTriangulation n p) :
    (equivBGW n p T).val = Quotient.mk _ (ofRaw (representative T) (representative_simple T)
      (representative_triangle T)) := by exact rfl

/-- There are finitely many rooted isomorphism classes at each fixed volume and perimeter. -/
theorem finite_triangulations (n p : ℕ) : (triangulations n p).Finite := by
  have := finite_simpleBoundaryTriangulation n p
  have := Finite.of_equiv _ (equivBGW n p)
  exact Set.toFinite _

/-- The frozen census has the same cardinality as BGW's finite rotation-system census. -/
theorem ncard_triangulations (n p : ℕ) :
    (triangulations n p).ncard = simpleBoundaryTriangulationCount n p := by
  rw [simpleBoundaryTriangulationCount_def]
  exact (Nat.card_congr (equivBGW n p)).symm

end Enumeration
end PlanarMapsGrowthFragmentations
