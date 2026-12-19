/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.RerootingCap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Re-rooting the uniform monogon law by exchanging two ordered sphere darts
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.Rerooting

open Counting

/-- In a sphere triangulation each face counts three darts, even if a vertex is repeated. -/
theorem Sphere.card_dart (S : Sphere) : Nat.card S.map.Dart + 12 = 6 * Nat.card S.map.Vertex := by
  let T := S.map
  let : Finite T.Face := Quotient.finite _
  let fibers : (Σ f : T.Face, {d : T.Dart // T.leftFace d = f}) ≃ T.Dart :=
    Equiv.sigmaFiberEquiv T.leftFace
  have hf (f : T.Face) : Nat.card {d : T.Dart // T.leftFace d = f} = 3 := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    have h := (PercolationLooptrees.Proofs.Cap.card_sameCycle_eq_three_iff T.face d).mpr
      (S.triangles d)
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)) h
    exact ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
  have hD : Nat.card T.Dart = Nat.card T.Face * 3 := by
    let := Fintype.ofFinite T.Face
    rw [← Nat.card_congr fibers, Nat.card_sigma, Nat.card_eq_fintype_card (α := T.Face)]
    simp [hf]
  have he := PeelingD2.card_dart T
  have hp := S.planar.2
  change Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2 at hp
  change Nat.card T.Dart + 12 = 6 * Nat.card T.Vertex
  omega

/-- The monogon encoding has four more darts than the ordinary sphere count. This formula
also gives four darts for the monogon with one inner vertex. -/
theorem monogon_card_darts (T : Triangulation) [Finite T.Dart] (hp : T.perimeter = 1) :
    Nat.card T.Dart + 8 = 6 * (T.innerVertices + 1) := by
  let : Finite T.Face := Quotient.finite _
  let := Fintype.ofFinite T.Face
  let f (x : T.Face) := Nat.card {d : T.Dart // T.leftFace d = x}
  have hf (x : T.Face) : f x + (if x = T.externalFace then 2 else 0) = 3 := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep x
    change f (T.leftFace d) + (if T.leftFace d = T.externalFace then 2 else 0) = 3
    by_cases h : T.leftFace d = T.externalFace
    · rw [h, ite_eq_left rfl]
      change T.perimeter + 2 = 3
      omega
    · rw [ite_eq_right h, add_zero]
      exact T.triangle d h
  have hD : Nat.card T.Dart = ∑ x : T.Face, f x := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv T.leftFace), Nat.card_sigma]
  have hbalance : Nat.card T.Dart + 2 = 3 * Nat.card T.Face := by
    have htwo : (∑ x : T.Face, if x = T.externalFace then (2 : ℕ) else 0) = 2 := by simp
    rw [hD, ← htwo, ← Finset.sum_add_distrib]
    simp [hf, Nat.card_eq_fintype_card, mul_comm]
  have he := PeelingD2.card_dart T.toRootedMap
  have hEuler := (finitePlanar_of_isPlanar T.planar).2
  rw [card_vertices T, hp] at hEuler
  omega

private noncomputable def mkCensus (n : ℕ) (S : Sphere) (hV : Nat.card S.map.Vertex = n + 1) :
    triangulations n 1 :=
  ⟨Quotient.mk _ S.monogon, (mk_mem_triangulations_iff _ _ _).mpr
    ⟨(inferInstance : Finite (S.map.Dart ⊕ Fin 4)), S.monogon_size.1,
      Nat.add_right_cancel (S.monogon_size.2.trans hV)⟩⟩

private theorem exists_census_rep {n : ℕ} (hn : 2 ≤ n) (q : triangulations n 1) :
    ∃ (S : Sphere) (hV : Nat.card S.map.Vertex = n + 1), mkCensus n S hV = q := by
  let T := Quotient.out q.val
  obtain ⟨hfin, hp, hN⟩ := out_spec q
  let : Finite T.Dart := hfin
  obtain ⟨S, hS⟩ := exists_monogon_iso T hp (hN ▸ hn)
  obtain ⟨e⟩ := iso_mapIso hS
  have hV : Nat.card S.map.Vertex = n + 1 :=
    S.monogon_size.2.symm.trans (congrArg (· + 1) (e.innerVertices.trans hN))
  refine ⟨S, hV, Subtype.ext ?_⟩
  exact (Quotient.sound hS).trans (Quotient.out_eq q.val)

private theorem mapIso_unique {T U : RootedMap} (e f : MapIso T U) (d : T.Dart) :
    e.darts d = f.darts d := by
  refine PeelingD2.dart_induction (P := fun x => e.darts x = f.darts x)
    (a := T.root) ?_ ?_ ?_ d
  · exact e.root.trans f.root.symm
  · intro x hx
    rw [e.edge, f.edge, hx]
  · intro x hx
    rw [e.face, f.face, hx]

/-- A fixed-size sphere with a second marked dart in addition to the root. -/
private structure Marked (n : ℕ) where
  sphere : Sphere
  size : Nat.card sphere.map.Vertex = n + 1
  mark : sphere.map.Dart

private def Marked.rel {n : ℕ} (S U : Marked n) : Prop :=
  ∃ e : MapIso S.sphere.map U.sphere.map, e.darts S.mark = U.mark

private instance markedSetoid (n : ℕ) : Setoid (Marked n) where
  r := Marked.rel
  iseqv := by
    refine ⟨fun S => ⟨⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro S U ⟨e, h⟩
      exact ⟨⟨e.darts.symm, by simp [← e.root], fun d => e.darts.injective (by simp [e.edge]),
        fun d => e.darts.injective (by simp [e.vertex])⟩, by simp [← h]⟩
    · rintro S U V ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨⟨e.darts.trans f.darts, by simp [e.root, f.root], fun d => by simp [e.edge, f.edge],
        fun d => by simp [e.vertex, f.vertex]⟩, by simp [he, hf]⟩

private def Marked.exchange {n : ℕ} (S : Marked n) : Marked n :=
  ⟨S.sphere.reroot S.mark, S.size, S.sphere.map.root⟩

private theorem Marked.exchange_rel {n : ℕ} {S U : Marked n} (h : S.rel U) :
    S.exchange.rel U.exchange := by
  obtain ⟨e, he⟩ := h
  exact ⟨⟨e.darts, he, e.edge, e.vertex⟩, e.root⟩

private def exchange (n : ℕ) : Quotient (markedSetoid n) ≃ Quotient (markedSetoid n) :=
  Function.Involutive.toPerm (Quotient.map Marked.exchange (fun _ _ => Marked.exchange_rel)) (by
    intro x
    refine Quotient.inductionOn x fun S => Quotient.sound ?_
    exact ⟨⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩)

private noncomputable def rep {n : ℕ} (hn : 2 ≤ n) (q : triangulations n 1) : Sphere :=
  (exists_census_rep hn q).choose

private theorem rep_size {n : ℕ} (hn : 2 ≤ n) (q : triangulations n 1) :
    Nat.card (rep hn q).map.Vertex = n + 1 := (exists_census_rep hn q).choose_spec.choose

private theorem rep_census {n : ℕ} (hn : 2 ≤ n) (q : triangulations n 1) :
    mkCensus n (rep hn q) (rep_size hn q) = q := (exists_census_rep hn q).choose_spec.choose_spec

private theorem rep_iso {n : ℕ} (hn : 2 ≤ n) (q : triangulations n 1) :
    (rep hn q).monogon.Iso (Quotient.out q.val) :=
  Quotient.exact ((congrArg Subtype.val (rep_census hn q)).trans (Quotient.out_eq q.val).symm)

private noncomputable def attach {n : ℕ} (hn : 2 ≤ n)
    (x : Σ q : triangulations n 1, (rep hn q).map.Dart) : Quotient (markedSetoid n) :=
  Quotient.mk _ ⟨rep hn x.1, rep_size hn x.1, x.2⟩

private theorem attach_bijective {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (attach hn) := by
  constructor
  · rintro ⟨q, d⟩ ⟨q', d'⟩ h
    obtain ⟨e, he⟩ : (⟨rep hn q, rep_size hn q, d⟩ : Marked n).rel
        ⟨rep hn q', rep_size hn q', d'⟩ := Quotient.exact h
    obtain ⟨f, _⟩ := Sphere.monogon_iso e
    have hi : (rep hn q).monogon.Iso (rep hn q').monogon :=
      ⟨f.darts, f.root, fun d => ⟨f.edge d, f.vertex d⟩⟩
    have hqc : mkCensus n (rep hn q) (rep_size hn q) = mkCensus n (rep hn q') (rep_size hn q') :=
      Subtype.ext (Quotient.sound hi)
    have hq : q = q' := (rep_census hn q).symm.trans (hqc.trans (rep_census hn q'))
    subst q'
    have he' : e.darts d = d' := he
    have he'' := mapIso_unique e ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩ d
    exact congrArg (Sigma.mk q) (he''.symm.trans he')
  · intro x
    refine Quotient.inductionOn x fun S => ?_
    let q := mkCensus n S.sphere S.size
    have h : (rep hn q).monogon.Iso S.sphere.monogon :=
      Quotient.exact (congrArg Subtype.val (rep_census hn q))
    obtain ⟨e⟩ := Sphere.iso_of_monogon_iso h
    exact ⟨⟨q, e.darts.symm S.mark⟩, Quotient.sound ⟨e, e.darts.apply_symm_apply _⟩⟩

/-- A property on capped triangulations is root-independent if it respects rooted isomorphisms
and its pullback to sphere vertices is invariant under choosing the sphere dart to cap. -/
structure RootIndependent (P : (T : Triangulation) → T.Vertex → Prop) : Prop where
  iso : ∀ {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap) (x : T.Vertex),
    P T x ↔ P U (e.vertices x)
  reroot : ∀ (S : Sphere) (d : S.map.Dart) (x : S.map.Vertex),
    P S.monogon (S.capVertices x) ↔ P (S.reroot d).monogon ((S.reroot d).capVertices x)

private def good {n : ℕ} {P : (T : Triangulation) → T.Vertex → Prop} (hP : RootIndependent P) :
    Quotient (markedSetoid n) → Prop :=
  Quotient.lift (fun S : Marked n => P S.sphere.monogon (S.sphere.capVertices
    (S.sphere.map.origin S.mark))) (by
    intro S U h
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := Sphere.monogon_iso e
    apply propext
    rw [S.sphere.capVertices_origin, U.sphere.capVertices_origin]
    have hv : f.vertices (S.sphere.monogon.origin (Sum.inl S.mark)) =
        U.sphere.monogon.origin (Sum.inl U.mark) :=
      (f.vertices_origin _).trans (congrArg U.sphere.monogon.origin ((hf S.mark).trans
        (congrArg Sum.inl he)))
    exact (hP.iso f _).trans (hv ▸ Iff.rfl))

private theorem good_exchange {n : ℕ} {P : (T : Triangulation) → T.Vertex → Prop}
    (hP : RootIndependent P) (hn : 2 ≤ n)
    (q : triangulations n 1) (d : (rep hn q).map.Dart) :
    good hP (exchange n (attach hn ⟨q, d⟩)) ↔
      P (rep hn q).monogon ((rep hn q).monogon.origin (rep hn q).monogon.root) := by
  let S := rep hn q
  change P (S.reroot d).monogon ((S.reroot d).capVertices (S.map.origin S.map.root)) ↔ _
  rw [← hP.reroot S d, S.capVertices_root]

private def sigmaFilter {ι : Type*} {D : ι → Type*} (p : (i : ι) → D i → Prop) :
    {x : Sigma D // p x.1 x.2} ≃ Σ i, {d : D i // p i d} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem card_count {n : ℕ} (hn : 2 ≤ n)
    {P : (T : Triangulation) → T.Vertex → Prop} (hP : RootIndependent P)
    [Fintype (triangulations n 1)] :
    ∑ q : triangulations n 1, {x : (rep hn q).monogon.Vertex | P (rep hn q).monogon x}.ncard ≤
      (6 * (n + 1) - 12) * ∑ q : triangulations n 1,
        if P (rep hn q).monogon ((rep hn q).monogon.origin (rep hn q).monogon.root)
          then 1 else 0 := by
  let D (q : triangulations n 1) := (rep hn q).map.Dart
  let p (q : triangulations n 1) (d : D q) :=
    P (rep hn q).monogon ((rep hn q).capVertices ((rep hn q).map.origin d))
  let b (q : triangulations n 1) :=
    P (rep hn q).monogon ((rep hn q).monogon.origin (rep hn q).monogon.root)
  let e := Equiv.ofBijective (attach hn) (attach_bijective hn)
  have he : Nat.card (Σ q, {d : D q // p q d}) = Nat.card (Σ q, {d : D q // b q}) := by
    let E₁ : {x : Sigma D // p x.1 x.2} ≃ {x : Quotient (markedSetoid n) // good hP x} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    let E₂ : {x : Quotient (markedSetoid n) // good hP x} ≃
        {x : Quotient (markedSetoid n) // good hP (exchange n x)} :=
      (exchange n).symm.subtypeEquiv (by intro x; rw [(exchange n).apply_symm_apply])
    let E₃ : {x : Sigma D // b x.1} ≃
        {x : Quotient (markedSetoid n) // good hP (exchange n x)} :=
      e.subtypeEquiv (fun x => (good_exchange hP hn x.1 x.2).symm)
    exact Nat.card_congr ((sigmaFilter p).symm.trans
      (E₁.trans (E₂.trans (E₃.symm.trans (sigmaFilter (fun q (_ : D q) => b q))))))
  have hD (q : triangulations n 1) : Nat.card (D q) = 6 * (n + 1) - 12 := by
    have h := (rep hn q).card_dart
    rw [rep_size hn q] at h
    change Nat.card (D q) + 12 = 6 * (n + 1) at h
    omega
  have hf (q : triangulations n 1) :
      Nat.card {d : D q // b q} = if b q then 6 * (n + 1) - 12 else 0 := by
    split_ifs with h
    · rw [← hD q]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)
    · let : IsEmpty {d : D q // b q} := ⟨fun x => h x.property⟩
      exact Nat.card_of_isEmpty
  have hv (q : triangulations n 1) :
      {x : (rep hn q).monogon.Vertex | P (rep hn q).monogon x}.ncard ≤
        Nat.card {d : D q // p q d} := by
    let f : {d : D q // p q d} → {x : (rep hn q).monogon.Vertex // P (rep hn q).monogon x} :=
      fun d => ⟨(rep hn q).capVertices ((rep hn q).map.origin d.val), d.property⟩
    apply Nat.card_le_card_of_surjective f
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := (rep hn q).capVertices.surjective x
    obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    exact ⟨⟨d, hx⟩, rfl⟩
  rw [Nat.card_sigma, Nat.card_sigma] at he
  refine (Finset.sum_le_sum (fun q _ => hv q)).trans_eq (he.trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change Nat.card {d : D q // b q} = _ * (if b q then 1 else 0)
  rw [hf]
  split_ifs <;> simp

private theorem count_iso {P : (T : Triangulation) → T.Vertex → Prop} (hP : RootIndependent P)
    {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap) :
    {x : T.Vertex | P T x}.ncard = {x : U.Vertex | P U x}.ncard :=
  Nat.card_congr (e.vertices.subtypeEquiv (hP.iso e))

private theorem root_iso {P : (T : Triangulation) → T.Vertex → Prop} (hP : RootIndependent P)
    {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap) :
    P T (T.origin T.root) ↔ P U (U.origin U.root) := by
  simpa only [e.vertices_origin, e.root] using hP.iso e (T.origin T.root)

private theorem uniform_lintegral {n : ℕ} [Fintype (triangulations n 1)]
    {f : Triangulation → ℝ≥0∞} (hf : ∀ T U, T.Iso U → f T = f U) :
    ∫⁻ T, f T ∂uniformLaw n 1 = ((triangulations n 1).ncard : ℝ≥0∞)⁻¹ *
      ∑ q : triangulations n 1, f (Quotient.out q.val) := by
  rw [uniformLaw, lintegral_smul_measure, countingLaw, lintegral_sum_measure, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  let T := Quotient.out q.val
  have h : f =ᵐ[Measure.dirac T] fun _ => f T :=
    ((ae_dirac_iff (BoltzmannProbability.measurableSet_isoClass T (out_spec q).1)).2
      (Triangulation.isoSetoid.iseqv.refl T)).mono (fun U h => (hf T U h).symm)
  rw [lintegral_congr_ae h]
  simp [T]

/-- The expected number of qualifying vertices is bounded by the sphere dart count times the
probability that the root qualifies. The expectation and probability use the uniform monogon law. -/
theorem reroot_bound (n : ℕ) (hn : 3 ≤ n)
    (P : (T : Triangulation) → T.Vertex → Prop) (hP : RootIndependent P) :
    (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw (n - 1) 1) ≤
      ((6 * n - 12 : ℕ) : ℝ≥0∞) * uniformLaw (n - 1) 1 {T | P T (T.origin T.root)} := by
  let k := n - 1
  have hk : 2 ≤ k := by omega
  have hkn : k + 1 = n := by omega
  let := (Enumeration.finite_triangulations k 1).fintype
  let A : Set Triangulation := {T | P T (T.origin T.root)}
  let c : ℝ≥0∞ := ((triangulations k 1).ncard : ℝ≥0∞)⁻¹
  have hcount (q : triangulations k 1) :
      {x : (rep hk q).monogon.Vertex | P (rep hk q).monogon x}.ncard =
        {x : (Quotient.out q.val).Vertex | P (Quotient.out q.val) x}.ncard :=
    count_iso hP (iso_mapIso (rep_iso hk q)).some
  have hroot (q : triangulations k 1) :
      P (rep hk q).monogon ((rep hk q).monogon.origin (rep hk q).monogon.root) ↔
        Quotient.out q.val ∈ A := root_iso hP (iso_mapIso (rep_iso hk q)).some
  have hcard := card_count hk hP
  simp only [hcount, hroot, hkn] at hcard
  have hcast := (Nat.cast_le (α := ℝ≥0∞)).mpr hcard
  push_cast at hcast
  have hL : (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw k 1) =
      c * ∑ q : triangulations k 1, ({x | P (Quotient.out q.val) x}.ncard : ℝ≥0∞) := by
    apply uniform_lintegral
    intro T U hi
    exact congrArg (fun x : ℕ => (x : ℝ≥0∞)) (count_iso hP (iso_mapIso hi).some)
  have hR : (∫⁻ T, A.indicator 1 T ∂uniformLaw k 1) =
      c * ∑ q : triangulations k 1, if Quotient.out q.val ∈ A then 1 else 0 := by
    rw [uniform_lintegral (f := A.indicator 1)]
    · simp [c, Set.indicator_apply]
    · intro T U hi
      have h := root_iso hP (iso_mapIso hi).some
      change T ∈ A ↔ U ∈ A at h
      simp [Set.indicator_apply, h]
  change (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw k 1) ≤
    ((6 * n - 12 : ℕ) : ℝ≥0∞) * uniformLaw k 1 A
  have hprob := lintegral_indicator_one_le (μ := uniformLaw k 1) A
  rw [hR] at hprob
  rw [hL]
  calc
    _ ≤ c * (((6 * n - 12 : ℕ) : ℝ≥0∞) *
        ∑ q : triangulations k 1, if Quotient.out q.val ∈ A then 1 else 0) := by
      gcongr
      push_cast
      exact hcast
    _ = _ * (c * ∑ q : triangulations k 1, if Quotient.out q.val ∈ A then 1 else 0) :=
      mul_left_comm ..
    _ ≤ _ := by gcongr

/-- A linear bound on the dart factor, convenient for applying the first-moment estimate. -/
theorem reroot_bound_linear (n : ℕ) (hn : 3 ≤ n)
    (P : (T : Triangulation) → T.Vertex → Prop) (hP : RootIndependent P) :
    (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw (n - 1) 1) ≤
      (6 * (n : ℝ≥0∞)) * uniformLaw (n - 1) 1 {T | P T (T.origin T.root)} := by
  refine (reroot_bound n hn P hP).trans ?_
  rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 6), ← Nat.cast_mul]
  gcongr
  exact Nat.sub_le ..

/-- The degenerate sphere has a single edge. A vertex property invariant under exchanging its
endpoints obeys the re-rooting bound with factor two. -/
theorem reroot_bound_two (P : (T : Triangulation) → T.Vertex → Prop) (hP : RootIndependent P)
    (hend : ∀ (T : Triangulation), Finite T.Dart → T.perimeter = 1 → T.innerVertices = 1 →
      ∀ x : T.Vertex, P T x ↔ P T (T.origin T.root)) :
    (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw 1 1) ≤
      2 * uniformLaw 1 1 {T | P T (T.origin T.root)} := by
  let := (Enumeration.finite_triangulations 1 1).fintype
  let A : Set Triangulation := {T | P T (T.origin T.root)}
  let c : ℝ≥0∞ := ((triangulations 1 1).ncard : ℝ≥0∞)⁻¹
  have hL : (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw 1 1) =
      c * ∑ q : triangulations 1 1, ({x | P (Quotient.out q.val) x}.ncard : ℝ≥0∞) := by
    apply uniform_lintegral
    intro T U hi
    exact congrArg (fun x : ℕ => (x : ℝ≥0∞)) (count_iso hP (iso_mapIso hi).some)
  have hR : (∫⁻ T, A.indicator 1 T ∂uniformLaw 1 1) =
      c * ∑ q : triangulations 1 1, if Quotient.out q.val ∈ A then 1 else 0 := by
    rw [uniform_lintegral (f := A.indicator 1)]
    · simp [c, Set.indicator_apply]
    · intro T U hi
      have h := root_iso hP (iso_mapIso hi).some
      change T ∈ A ↔ U ∈ A at h
      simp [Set.indicator_apply, h]
  have hterms (q : triangulations 1 1) :
      ({x | P (Quotient.out q.val) x}.ncard : ℝ≥0∞) ≤
        2 * (if Quotient.out q.val ∈ A then 1 else 0) := by
    let T := Quotient.out q.val
    obtain ⟨hfin, hp, hn⟩ := out_spec q
    let : Finite T.Dart := hfin
    have hcard : Nat.card T.Vertex = 2 := (card_vertices T).trans (by rw [hp, hn])
    have he (x : T.Vertex) := hend T hfin hp hn x
    change ({x | P T x}.ncard : ℝ≥0∞) ≤ 2 * (if T ∈ A then 1 else 0)
    by_cases h : T ∈ A
    · have hset : {x : T.Vertex | P T x} = univ := eq_univ_of_forall (fun x => (he x).mpr h)
      simp [h, hset, hcard]
    · have hset : {x : T.Vertex | P T x} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => h ((he x).mp hx))
      simp [hset]
  have hprob := lintegral_indicator_one_le (μ := uniformLaw 1 1) A
  rw [hR] at hprob
  change (∫⁻ T, ({x : T.Vertex | P T x}.ncard : ℝ≥0∞) ∂uniformLaw 1 1) ≤ 2 * uniformLaw 1 1 A
  rw [hL]
  calc
    _ ≤ c * ∑ q : triangulations 1 1, 2 * (if Quotient.out q.val ∈ A then 1 else 0) := by
      gcongr with q
      exact hterms q
    _ = 2 * (c * ∑ q : triangulations 1 1, if Quotient.out q.val ∈ A then 1 else 0) := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := by gcongr

/-- The monogon census with zero inner vertices is empty, so its uniform measure vanishes. -/
theorem uniformLaw_zero_monogon : uniformLaw 0 1 = 0 := by
  have hzero : (triangulations 0 1).ncard = 0 := by
    rw [Enumeration.ncard_triangulations, BGW.RandomMaps.simpleBoundaryTriangulationCount_def,
      BGW.RandomMaps.simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient,
      BGW.RandomMaps.krikunSimpleBoundaryCoefficient_def]
    norm_num
  let : Finite (triangulations 0 1) := (Enumeration.finite_triangulations 0 1).to_subtype
  let : IsEmpty (triangulations 0 1) := (Nat.card_eq_zero.mp hzero).resolve_right
    (fun h => h.false)
  simp [uniformLaw, countingLaw]

end StageB.Rerooting
end PlanarMapsGrowthFragmentations
