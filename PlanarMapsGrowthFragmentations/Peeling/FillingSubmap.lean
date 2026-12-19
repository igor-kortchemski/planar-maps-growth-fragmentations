/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.SubmapPlanar
public import PlanarMapsGrowthFragmentations.Peeling.FillingRegion

/-!
# Submaps of a finite planar map

A connected submap of a finite planar map, with the rotations given by the first returns, is planar.
-/

@[expose] public section

open Set BGW.RandomMaps PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

/-- `i` identifies `U` with a submap of `T`: the next dart of `U` around a vertex is the first one
which is met in `T`. -/
structure IsSubmap (U T : RootedMap) (i : U.Dart → T.Dart) : Prop where
  injective : Function.Injective i
  edge : ∀ d, i (U.edge d) = T.edge (i d)
  vertex : ∀ d, ∃ k, 0 < k ∧ T.vertex^[k] (i d) = i (U.vertex d) ∧
    ∀ j, 0 < j → j < k → T.vertex^[j] (i d) ∉ range i

/-- Two darts of a submap have the same origin in the submap if and only if they have the same
origin in the whole map. -/
theorem IsSubmap.origin_eq_iff {U T : RootedMap} {i : U.Dart → T.Dart} (hi : IsSubmap U T i)
    {x y : U.Dart} : U.origin x = U.origin y ↔ T.origin (i x) = T.origin (i y) := by
  have hv (z : U.Dart) : T.origin (i (U.vertex z)) = T.origin (i z) := by
    obtain ⟨k, -, hk, -⟩ := hi.vertex z
    rw [← hk]
    refine Quotient.sound (Equiv.Perm.SameCycle.symm ⟨k, ?_⟩)
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  constructor
  · intro h
    refine sameCycle_induction (f := U.vertex) (P := fun z => T.origin (i x) = T.origin (i z))
      (fun z hz => hz.trans (hv z).symm) (fun z hz => ?_) (Quotient.exact h) rfl
    have hh := hv (U.vertex.symm z)
    rw [Equiv.apply_symm_apply] at hh
    exact hz.trans hh
  · intro h
    have hs : T.vertex.IsCycleOn {z | T.vertex.SameCycle (i x) z} :=
      ⟨T.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
        fun a ha b hb => ha.symm.trans hb⟩
    obtain ⟨n, hn⟩ := hs.exists_pow_eq' (T.locallyFinite _) (Equiv.Perm.SameCycle.refl _ _)
      (Quotient.exact h)
    rw [Equiv.Perm.coe_pow] at hn
    clear h hs
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact congrArg U.origin (hi.injective hn)
      · obtain ⟨k, hk, hkx, hmin⟩ := hi.vertex x
        by_cases hkn : k ≤ n
        · have h := ih (n - k) (by omega) (x := U.vertex x) (by
            rw [← hkx, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hn])
          rw [← h]
          exact (origin_vertex_step x).symm
        · exact (hmin n hpos (by omega) (hn ▸ mem_range_self y)).elim

private theorem sameCycle_edge {T : RootedMap} {d e : T.Dart} (h : T.edge.SameCycle d e) :
    e = d ∨ e = T.edge d := by
  have key (x : T.Dart) (hx : x = d ∨ x = T.edge d) : T.edge x = d ∨ T.edge x = T.edge d := by
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (T.edge_edge _)
  refine sameCycle_induction (P := fun x => x = d ∨ x = T.edge d) key (fun x hx => ?_) h
    (Or.inl rfl)
  have hs : T.edge.symm x = T.edge x := (Equiv.symm_apply_eq _).mpr (T.edge_edge x).symm
  rw [hs]
  exact key x hx

/-- A finite map has two darts for each edge. -/
theorem card_dart (T : RootedMap) [Finite T.Dart] : Nat.card T.Dart = 2 * Nat.card T.Edge := by
  let f : T.Edge × Bool → T.Dart := fun x => if x.2 then T.edge (Quotient.out x.1)
    else Quotient.out x.1
  have hmk (x : T.Edge × Bool) : (Quotient.mk _ (f x) : T.Edge) = x.1 := by
    rcases x with ⟨q, b⟩
    cases b
    · exact Quotient.out_eq q
    · refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq q)
      exact (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨q, b⟩ ⟨q', b'⟩ he
      obtain rfl : q = q' :=
        (hmk (q, b)).symm.trans ((congrArg (Quotient.mk _) he).trans (hmk (q', b')))
      have hne := T.edge_ne (Quotient.out q)
      cases b <;> cases b'
      · rfl
      · exact (hne he.symm).elim
      · exact (hne he).elim
      · rfl
    · intro d
      have hd : T.edge.SameCycle (Quotient.out (Quotient.mk _ d : T.Edge)) d :=
        Quotient.exact (Quotient.out_eq (Quotient.mk _ d : T.Edge))
      rcases sameCycle_edge hd with he | he
      · exact ⟨(Quotient.mk _ d, false), he.symm⟩
      · exact ⟨(Quotient.mk _ d, true), he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]

private theorem rotationConnected (T : RootedMap) : RotationConnected T.edge T.vertex := by
  apply rotationConnected_of_reflTransGen
  intro x y
  refine dart_induction (P := fun y => Relation.ReflTransGen (PermAdj T.edge T.vertex) x y)
    .refl ?_ ?_ y
  · exact fun d h => h.tail (Or.inl rfl)
  · exact fun d h => (h.tail (Or.inl rfl)).tail (Or.inr (Or.inr (Or.inl rfl)))

/-- **A submap of a finite planar map is planar.** -/
theorem IsSubmap.isFinitePlanar {U T : RootedMap} {i : U.Dart → T.Dart} (hi : IsSubmap U T i)
    (hT : T.IsFinitePlanar) : U.IsFinitePlanar := by
  have := hT.1
  let _ := Fintype.ofFinite T.Dart
  have hU : Finite U.Dart := Finite.of_injective i hi.injective
  let S := range i
  let e : U.Dart ≃ S := Equiv.ofInjective i hi.injective
  have hS : ∀ x ∈ S, T.edge x ∈ S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨U.edge x, hi.edge x⟩
  let α := restrictPerm T.edge S T.edge_edge hS
  let σ := frPerm T.vertex S
  have heα (x : U.Dart) : e (U.edge x) = α (e x) := Subtype.ext (hi.edge x)
  have heσ (x : U.Dart) : e (U.vertex x) = σ (e x) := by
    apply Subtype.ext
    obtain ⟨k, hk, hkx, hmin⟩ := hi.vertex x
    change i (U.vertex x) = PercolationLooptrees.firstReturn T.vertex S (i x)
    rw [firstReturn_eq_iterate hk (hkx ▸ mem_range_self _) hmin, hkx]
  have hef (x : U.Dart) : e (U.face x) = (α.trans σ) (e x) := by
    change e (U.vertex (U.edge x)) = σ (α (e x))
    rw [heσ, heα]
  have hconn : RotationConnected α σ := by
    apply rotationConnected_of_reflTransGen
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    refine dart_induction (P := fun y => Relation.ReflTransGen (PermAdj α σ) (e x) (e y))
      .refl ?_ ?_ y
    · exact fun d h => h.tail (Or.inl (heα d))
    · intro d h
      rw [hef]
      exact (h.tail (Or.inl rfl)).tail (Or.inr (Or.inr (Or.inl rfl)))
  have hg : 2 * (Nat.card (OrbitClass T.vertex) + Nat.card (OrbitClass (T.edge.trans T.vertex))) =
      Nat.card T.Dart + 4 := by
    have h₁ : Nat.card (OrbitClass T.vertex) + Nat.card (OrbitClass (T.edge.trans T.vertex)) =
      Nat.card T.Edge + 2 := hT.2
    have h₂ := card_dart T
    omega
  have h := two_mul_card_add_card_restrict T.vertex T.edge T.edge_edge T.edge_ne
    (rotationConnected T) hg hS (ρ := i U.root) ⟨_, rfl⟩ hconn
  have hV : Nat.card U.Vertex = Nat.card (OrbitClass σ) := card_orbitClass_congr e heσ
  have hF : Nat.card U.Face = Nat.card (OrbitClass (α.trans σ)) := card_orbitClass_congr e hef
  have hD : Nat.card U.Dart = Nat.card S := Nat.card_congr e
  have hE := card_dart U
  change 2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) = Nat.card S + 4 at h
  exact ⟨hU, by omega⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
