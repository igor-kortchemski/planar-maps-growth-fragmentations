/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3AnnularFilling
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3CompletionCount
public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeIso
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ConeFillings

/-!
# Census records for the no-contact fillings

Every stopped no-contact history admits a record of census classes for all
of its holes. The annular filling retains the image of the apex mark.
-/

@[expose] public section

open Set
open scoped ENNReal Classical BigOperators

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles Counting

noncomputable section

/-- The selected representative for the annular component of a record. -/
def recordAnnulus {m p : ℕ} {ℓ : Fin m → ℕ} (a : CompletionRecord p ℓ) : Annulus :=
  Quotient.out a.2.1.2.val

/-- The selected disk representative at an unmarked position. -/
def recordDisk {m p : ℕ} {ℓ : Fin m → ℕ} (a : CompletionRecord p ℓ)
    (i : {i // i ≠ a.1}) : Triangulation := Quotient.out (a.2.2 i).2.val

/-- A position in the ordered hole list. -/
def slot {T : RootedMap} (H : WithHoles T) {m : ℕ} (hn : H.holes.length = m)
    (i : Fin m) : List T.Dart :=
  H.holes[i.val]'(by rw [hn]; exact i.isLt)

theorem slot_mem {T : RootedMap} (H : WithHoles T) {m : ℕ} (hn : H.holes.length = m)
    (i : Fin m) : slot H hn i ∈ H.holes := List.getElem_mem _

/-- A record fits an explored state if its census representatives embed
as the fillings and the coned component carries the apex mark. -/
structure FitsRecord (A : Annulus) (H : WithHoles A.coneDisk.toRootedMap)
    {m p : ℕ} {ℓ : Fin m → ℕ} (a : CompletionRecord p ℓ) : Prop where
  length_eq : H.holes.length = m
  marked : ∃ G : (recordAnnulus a).coneDisk.Dart → A.coneDisk.Dart,
    FillingMap (slot H length_eq a.1) (recordAnnulus a).coneDisk G ∧
      G (recordAnnulus a).coneMark = A.coneMark
  regular : ∀ i : {i // i ≠ a.1}, ∃ G : (recordDisk a i).Dart → A.coneDisk.Dart,
    FillingMap (slot H length_eq i.val) (recordDisk a i) G

/-- A no-contact history admits a filling record at the perimeters of its
ordered holes. -/
theorem coneHistory_has_record (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) z) :
    let H := B.exploreAt A.coneDisk (B.theta r A.coneDisk)
    ∃ a : CompletionRecord A.perimeter (fun i : Fin H.holes.length => (slot H rfl i).length),
      FitsRecord A H a := by
  dsimp only
  let T := A.coneDisk
  let H := B.exploreAt T (B.theta r T)
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB T r
  have hh : H.Reachable := by
    change (B.exploreAt T (B.theta r T)).Reachable
    rw [hk]
    exact explore_reachable B T k
  obtain ⟨c, hc, D, hp, hd, G, hG, hm⟩ := A.coneHistory_annular_filling B hB h₁ h
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hc
  let i : Fin H.holes.length := ⟨n, hn⟩
  let ℓ := fun j : Fin H.holes.length => (slot H rfl j).length
  let a : AnnularClasses (ℓ i) A.perimeter :=
    ⟨D.volume, ⟨Quotient.mk _ D, ⟨D, ⟨rfl, hd, hp⟩, rfl⟩⟩⟩
  have hx (j : {j // j ≠ i}) : ∃ q : DiskClasses (ℓ j),
      ∃ g : (Quotient.out q.2.val).Dart → T.Dart,
        FillingMap (slot H rfl j.val) (Quotient.out q.2.val) g := by
    obtain ⟨t, ht, hper, _, hf, _⟩ := exists_filling_unique reachableRegions hh (slot_mem H rfl j)
    have hfin : Finite t.Dart := hf (inferInstanceAs (Finite A.ConeDart))
    let q : DiskClasses (ℓ j) :=
      ⟨t.innerVertices, ⟨Quotient.mk _ t, ⟨t, ⟨hfin, hper, rfl⟩, rfl⟩⟩⟩
    have e : t.Iso (Quotient.out q.2.val) := Quotient.exact (Quotient.out_eq q.2.val).symm
    obtain ⟨g, hg⟩ := isFilling_iff.mp (isFilling_of_iso ht e)
    exact ⟨q, g, hg⟩
  choose q g hg using hx
  let F : CompletionRecord A.perimeter ℓ := ⟨i, a, q⟩
  refine ⟨F, ⟨rfl, ?_, fun j => ⟨g j, hg j⟩⟩⟩
  have he : (recordAnnulus F).Iso D := Quotient.exact (Quotient.out_eq a.2.val)
  obtain ⟨e, he⟩ := exists_coneIso_of_iso he
  refine ⟨G ∘ e.darts, ?_, ?_⟩
  · let es : MapIso D.coneDisk.toRootedMap (recordAnnulus F).coneDisk.toRootedMap :=
      ⟨e.darts.symm, by rw [← e.root, Equiv.symm_apply_apply],
        fun d => e.darts.injective (by simp [e.edge]),
        fun d => e.darts.injective (by simp [e.vertex])⟩
    change FillingMap (slot H rfl i) (recordAnnulus F).coneDisk (G ∘ e.darts)
    have hhG : FillingMap (slot H rfl i) D.coneDisk G := hG
    exact hhG.of_iso es
  · exact (congrArg G he).trans hm

theorem slot_map {T U : RootedMap} {H : WithHoles T} {J : WithHoles U}
    {f : T.Dart → U.Dart} (hf : IsIso f H J) {m : ℕ}
    (hn : H.holes.length = m) (hm : J.holes.length = m) (i : Fin m) :
    slot J hm i = (slot H hn i).map (across f) := by
  have hk : J.holes[i.val]? = some (slot J hm i) :=
    List.getElem?_eq_getElem (by omega)
  have he : H.holes[i.val]? = some (slot H hn i) :=
    List.getElem?_eq_getElem (by omega)
  rw [hf.holes, List.getElem?_map, he, Option.map_some] at hk
  exact (Option.some.inj hk).symm

theorem slot_injective {T : RootedMap} {H : WithHoles T} {R} (hR : IsRegions H R)
    (hv : Valid H) {m : ℕ} (hn : H.holes.length = m) :
    Function.Injective (slot H hn) := by
  have hnodup : H.holes.Nodup := by
    refine hR.darts_disjoint.imp_of_mem ?_
    intro c d hc _ hd he
    subst d
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hv.nonempty c hc)
    exact hd hx hx
  intro i j he
  exact Fin.ext (hnodup.getElem_inj_iff.mp he)

/-- Within one history, the filling record determines the whole annulus. -/
theorem iso_of_same_record {A D : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    {J : WithHoles D.coneDisk.toRootedMap} {R S}
    (hH : Valid H) (hJ : Valid J) (hR : IsRegions H R) (hS : IsRegions J S) (he : H.Same J)
    {m p : ℕ} {ℓ : Fin m → ℕ} {a : CompletionRecord p ℓ}
    (hA : FitsRecord A H a) (hD : FitsRecord D J a) : A.Iso D := by
  obtain ⟨f, hf⟩ := he
  let c₀ := slot H hA.length_eq a.1
  let c₁ := slot J hD.length_eq a.1
  have hm := slot_map hf hA.length_eq hD.length_eq
  obtain ⟨g, hg, hgmark⟩ := hA.marked
  obtain ⟨g', hg', hg'mark⟩ := hD.marked
  have hex (c : List A.coneDisk.Dart) (hc : c ∈ H.holes) :
      ∃ (t : Triangulation) (G : t.Dart → A.coneDisk.Dart) (G' : t.Dart → D.coneDisk.Dart),
        FillingMap c t G ∧ FillingMap (c.map (across f)) t G' ∧
        (c = c₀ → ∃ x, t.leftFace x ≠ t.externalFace ∧ G x = A.coneMark ∧ G' x = D.coneMark) := by
    by_cases hc₀ : c = c₀
    · subst c
      refine ⟨(recordAnnulus a).coneDisk, g, g', hg, hm a.1 ▸ hg', fun _ => ?_⟩
      let t := (recordAnnulus a)
      have hh : t.coneDisk.leftFace t.coneMark ≠ t.coneDisk.externalFace := by
        intro he
        have hExt := (t.coneDisk_external t.coneMark).mp
          (show t.coneDiskCarrier.IsExt t.coneMark from (Quotient.exact he).symm)
        obtain ⟨d, hd, _⟩ := hExt
        exact Sum.inr_ne_inl hd
      exact ⟨t.coneMark, hh, hgmark, hg'mark⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      let j : Fin m := ⟨i, hA.length_eq ▸ hi⟩
      have hj : j ≠ a.1 := fun he => hc₀ (congrArg (slot H hA.length_eq) he)
      obtain ⟨G, hG⟩ := hA.regular ⟨j, hj⟩
      obtain ⟨G', hG'⟩ := hD.regular ⟨j, hj⟩
      exact ⟨recordDisk a ⟨j, hj⟩, G, G', hG, hm j ▸ hG', fun h => (hc₀ h).elim⟩
  choose t G G' hG hG' hmark using hex
  have hc := slot_mem H hA.length_eq a.1
  obtain ⟨x, hx, ha, hd⟩ := hmark c₀ hc rfl
  exact iso_of_marked_coneFillings hf hH hJ hR hS t G G' hG hG' hc x hx ha hd


/-- Record volume is the revealed inner volume plus the annular and
ordinary filling volumes. -/
theorem volume_eq_of_record {A : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    {R} (hR : IsRegions H R) (hv : Valid H) {m p : ℕ} {ℓ : Fin m → ℕ}
    {a : CompletionRecord p ℓ} (ha : FitsRecord A H a) (hp : A.perimeter = p) :
    A.volume = H.innerVertices + a.2.1.1 + ∑ j : {i // i ≠ a.1}, (a.2.2 j).1 := by
  let T := A.coneDisk
  have : Finite T.Dart := inferInstanceAs (Finite A.ConeDart)
  have hs := innerVertices_eq_add_sum (T := T) hR hv
  have hsum (K : List (List T.Dart)) (hn : K.length = m) :
      (K.map fun c => T.volumeInside c).sum =
        ∑ i : Fin m, T.volumeInside (K[i.val]'(by omega)) := by
    subst m
    exact (Fin.sum_univ_fun_getElem K (fun c => T.volumeInside c)).symm
  have hs' : T.innerVertices = H.innerVertices +
      ∑ i : Fin m, T.volumeInside (slot H ha.length_eq i) :=
    hs.trans (congrArg (H.innerVertices + ·) (hsum H.holes ha.length_eq))
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a.1] at hs'
  obtain ⟨g, hg, _⟩ := ha.marked
  have hm := hg.volumeInside_eq (hR.encloses hv.external (slot_mem H ha.length_eq a.1))
  have hd (j : {i // i ≠ a.1}) :
      T.volumeInside (slot H ha.length_eq j.val) = (a.2.2 j).1 := by
    obtain ⟨G, hG⟩ := ha.regular j
    exact (hG.volumeInside_eq (hR.encloses hv.external (slot_mem H ha.length_eq j.val))).trans
      (Counting.out_spec (a.2.2 j).2).2.2
  simp_rw [hd] at hs'
  have hva : (recordAnnulus a).volume = a.2.1.1 := (census_out a.2.1.2).1
  have hpa : (recordAnnulus a).perimeter = p := (census_out a.2.1.2).2.2
  rw [hm, (recordAnnulus a).coneDisk_innerVertices, hva, hpa] at hs'
  change A.coneDisk.innerVertices = _ at hs'
  rw [A.coneDisk_innerVertices, hp] at hs'
  omega

/-- The factorization of vertex weights at a stopped history. -/
theorem weight_eq_of_record {A : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    {R} (hR : IsRegions H R) (hv : Valid H) {m p : ℕ} {ℓ : Fin m → ℕ}
    {a : CompletionRecord p ℓ} (ha : FitsRecord A H a) (hp : A.perimeter = p) :
    vertexWeight A.volume = vertexWeight H.innerVertices * completionRecordWeight p ℓ a := by
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  rw [volume_eq_of_record hR hv ha hp]
  simp only [vertexWeight, completionRecordWeight, ENNReal.ofReal_pow hw,
    Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]
  rw [ENNReal.ofReal_mul (pow_nonneg hw _), ENNReal.ofReal_mul (pow_nonneg hw _),
    ENNReal.ofReal_pow hw, ENNReal.ofReal_pow hw, ENNReal.ofReal_pow hw]
  congr!


end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
