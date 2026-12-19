/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteSaturation

/-!
# Saturation and the filling law in Proposition 3
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation BoltzmannProbability RootStep PeelingD2

variable (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ)

local notation "H" => A.explore T₀ n
local notation "I" => Fin (List.length (WithHoles.holes (A.explore T₀ n)))

/-- The event of matching the prescribed exploration state at step `n`. -/
def historyEvent : Set Triangulation := {T | (H).Same (A.explore T n)}

private theorem hole_pos (i : I) : 0 < (H).holes[i].length :=
  List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T₀ n)).nonempty
    _ (List.getElem_mem i.isLt))

private theorem C_pos_of_pos {p : ℕ} (hp : 0 < p) : 0 < C p := by
  unfold C
  have : 0 < (p : ℝ) := by exact_mod_cast hp
  positivity

theorem measurableSet_markedUnion (hlocal : MixedLocality)
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (markedUnion A T₀ n B) := by
  apply MeasurableSet.iUnion
  intro a
  exact (hlocal A T₀ n a.1 _ (sideRepresentatives_finite A T₀ n a.1 a.2.val)
    (sideRepresentatives_perimeter A T₀ n a.1 a.2.val)).1 _
      ((hB a.1).inter measurableSet_infiniteDarts)

theorem markedUnion_mono {B D : ℕ → Set Triangulation} (h : ∀ i, B i ⊆ D i) :
    markedUnion A T₀ n B ⊆ markedUnion A T₀ n D := by
  intro T hT
  obtain ⟨⟨j, x⟩, hx⟩ := mem_iUnion.mp hT
  let y : AcceptedSideClasses A T₀ n j D := ⟨x.val, fun i => h i.val (x.property i)⟩
  apply mem_iUnion.mpr
  refine ⟨⟨j, y⟩, hx.1, ?_⟩
  intro i c hc
  obtain ⟨t, ht, ht'⟩ := hx.2 i c hc
  refine ⟨t, ?_, ht'⟩
  by_cases hi : i = j.val
  · have hb : t ∈ B j ∩ {T | ¬ Finite T.Dart} := by simpa [hi] using ht
    simpa [hi] using (show t ∈ D j ∩ {T | ¬ Finite T.Dart} from ⟨h j hb.1, hb.2⟩)
  · simpa [hi, y] using ht

/-- The mass of the covered histories has the product expression of Proposition 3. -/
theorem uipt_markedUnion_formula (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    let ℓ : I → ℕ := fun i => (H).holes[i].length
    let w : I → ℝ := fun i => C (ℓ i) / Z (ℓ i)
    U T₀.perimeter (markedUnion A T₀ n B) =
      ENNReal.ofReal (uiptWeight T₀.perimeter H) *
        ∑ j : I, ENNReal.ofReal (w j / ∑ i, w i) *
          ∏ i : I, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i) := by
  let p := T₀.perimeter
  let ℓ : I → ℕ := fun i => (H).holes[i].length
  let w : I → ℝ := fun i => cycleWeight (ℓ i)
  let a := criticalWeight ^ (H).innerVertices / C p * ((H).holes.map fun c => Z c.length).prod
  have hz (i : I) : 0 < Z (ℓ i) := Z_pos partitionFunction (hole_pos A T₀ n i)
  have hzp : 0 < Z p := Z_pos partitionFunction T₀.perimeter_pos
  have hCp : 0 < C p := C_pos_of_pos T₀.perimeter_pos
  have hw (i : I) : 0 < w i := div_pos (C_pos_of_pos (hole_pos A T₀ n i)) (hz i)
  have hP : ((H).holes.map fun c => Z c.length).prod = ∏ i, Z (ℓ i) := by
    simp only [← List.ofFn_getElem_eq_map, List.prod_ofFn, ℓ, Fin.getElem_fin]
  have hS : ((H).holes.map fun c => C c.length / Z c.length).sum = ∑ i, w i := by
    simp only [← List.ofFn_getElem_eq_map, List.sum_ofFn, w, cycleWeight, ℓ, Fin.getElem_fin]
  have hW : uiptWeight p H = a * ∑ i, w i := by rw [uiptWeight, hS]
  have hcrit : 0 < criticalWeight := by unfold criticalWeight; positivity
  have ha : 0 ≤ a := by
    change 0 ≤ criticalWeight ^ (H).innerVertices / C p * _
    rw [hP]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (hz i).le)
  have hc (j : I) : markFactor A T₀ n j * ENNReal.ofReal (boltzmannWeight p H) =
      ENNReal.ofReal (a * w j) := by
    have hc' : 0 ≤ w j / (C p / Z p) := div_nonneg (hw j).le (div_pos hCp hzp).le
    change ENNReal.ofReal (w j / (C p / Z p)) * ENNReal.ofReal (boltzmannWeight p H) = _
    rw [← ENNReal.ofReal_mul hc']
    unfold boltzmannWeight a
    congr 1
    field_simp
  have hside (j : I) : boltzmann p (sideEvent A T₀ n j B) =
      ENNReal.ofReal (boltzmannWeight p H) *
        ∏ i ∈ (Finset.univ : Finset I).erase j, boltzmann (ℓ i) (B i) := by
    have hf := (hfin A T₀ n).2 (fun i => if i = j.val then univ else B i) (by
      intro i
      by_cases hi : i = j.val <;> simp [hi, hB])
    change boltzmann p (sideEvent A T₀ n j B) =
      ENNReal.ofReal (boltzmannWeight p H) *
        ∏ i : I, boltzmann (ℓ i) (if i.val = j.val then univ else B i) at hf
    rw [hf, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hprod :
        (∏ i ∈ (Finset.univ : Finset I).erase j,
          boltzmann (ℓ i) (if i.val = j.val then univ else B i)) =
        ∏ i ∈ (Finset.univ : Finset I).erase j, boltzmann (ℓ i) (B i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (fun he => (Finset.ne_of_mem_erase hi) (Fin.ext he))]
    have : IsProbabilityMeasure (boltzmann (ℓ j)) :=
      boltzmannProbability _ (hole_pos A T₀ n j)
    simp only [hprod, ite_true, measure_univ, mul_one]
  change U p (markedUnion A T₀ n B) = ENNReal.ofReal (uiptWeight p H) *
    ∑ j : I, ENNReal.ofReal (w j / ∑ i, w i) *
      ∏ i : I, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i)
  rw [uipt_markedUnion A T₀ n hR hfin hlocal U hU B hB, hW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : 0 < ∑ i : I, w i := Finset.sum_pos (fun i _ => hw i) ⟨j, Finset.mem_univ j⟩
  have hf : ENNReal.ofReal (a * ∑ i, w i) * ENNReal.ofReal (w j / ∑ i, w i) =
      ENNReal.ofReal (a * w j) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha hs.le)]
    congr 1
    field_simp
  have hprod :
      (∏ i : I, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i)) =
      (∏ i ∈ (Finset.univ : Finset I).erase j, boltzmann (ℓ i) (B i)) * U (ℓ j) (B j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only [ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hside, hprod, ← mul_assoc (ENNReal.ofReal (a * ∑ i, w i)), hf, ← hc]
  ac_rfl

/-- The marked union with unrestricted tests has mass equal to the UIPT history weight. -/
theorem uipt_markedUnion_univ (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    U T₀.perimeter (markedUnion A T₀ n (fun _ => univ)) =
      ENNReal.ofReal (uiptWeight T₀.perimeter H) := by
  let p := T₀.perimeter
  let ℓ : I → ℕ := fun i => (H).holes[i].length
  let w : I → ℝ := fun i => cycleWeight (ℓ i)
  let a := criticalWeight ^ (H).innerVertices / C p * ((H).holes.map fun c => Z c.length).prod
  have hw (i : I) : 0 < w i :=
    div_pos (C_pos_of_pos (hole_pos A T₀ n i)) (Z_pos partitionFunction (hole_pos A T₀ n i))
  have hsum : uiptWeight p H = a * ∑ i, w i := by
    simp only [uiptWeight, ← List.ofFn_getElem_eq_map, List.sum_ofFn, a, w, cycleWeight, ℓ,
      Fin.getElem_fin]
  rw [uipt_markedUnion_formula A T₀ n hR hfin hlocal U hU _ (fun _ => MeasurableSet.univ)]
  change ENNReal.ofReal (uiptWeight p H) *
    (∑ j : I, ENNReal.ofReal (w j / ∑ i, w i) *
      ∏ i : I, if i = j then U (ℓ i) univ else boltzmann (ℓ i) univ) =
      ENNReal.ofReal (uiptWeight p H)
  by_cases hI : Nonempty I
  · obtain ⟨j⟩ := hI
    have hs : 0 < ∑ i : I, w i := Finset.sum_pos (fun i _ => hw i) ⟨j, Finset.mem_univ j⟩
    have hprod (j' : I) :
        (∏ i : I, if i = j' then U (ℓ i) univ else boltzmann (ℓ i) univ) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have : IsProbabilityMeasure (boltzmann (ℓ i)) :=
        boltzmannProbability _ (hole_pos A T₀ n i)
      have : IsProbabilityMeasure (U (ℓ i)) := (hU _ (hole_pos A T₀ n i)).1
      simp
    simp only [hprod, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i).le hs.le),
      ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one, mul_one]
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [hsum]

/-- The unrestricted marked union, intersected with the filling tests, is the tested union. -/
theorem markedUnion_eq_inter (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    markedUnion A T₀ n B =
      markedUnion A T₀ n (fun _ => univ) ∩ fillingEvent A n H B := by
  apply Subset.antisymm
  · intro T hT
    exact ⟨markedUnion_mono A T₀ n (fun _ => subset_univ _) hT,
      markedUnion_subset_fillingEvent A T₀ n B hB hT⟩
  · rintro T ⟨hT, hF⟩
    obtain ⟨⟨j, x⟩, hx⟩ := mem_iUnion.mp hT
    have hxB (i : {i : I // i ≠ j}) : (x.val i).rep ∈ B i.val := by
      have hi : i.val.val < (A.explore T n).holes.length :=
        (same_hole_count hx.1) ▸ i.val.isLt
      have hc := List.getElem?_eq_getElem (l := (A.explore T n).holes) hi
      obtain ⟨t, ht, hct⟩ := hF.2 i.val _ hc
      obtain ⟨u, hu, hcu⟩ := hx.2 i.val _ hc
      have hij : i.val.val ≠ j.val := fun he => i.property (Fin.ext he)
      have hxu : (x.val i).rep.Iso u := by
        simpa only [isoClass, mem_ofPred_eq, Subtype.coe_eta, ite_eq_right hij,
          sideRepresentatives_apply A T₀ n j x.val i.val i.property] using hu
      exact (mem_iff_of_measurableSet (hB i.val)
        (isoSetoid.iseqv.trans hxu (isFilling_unique hcu hct))).mpr ht
    let y : AcceptedSideClasses A T₀ n j B := ⟨x.val, hxB⟩
    refine mem_iUnion.mpr ⟨⟨j, y⟩, hx.1, ?_⟩
    intro i c hc
    obtain ⟨u, hu, hcu⟩ := hx.2 i c hc
    refine ⟨u, ?_, hcu⟩
    by_cases hij : i = j.val
    · subst i
      obtain ⟨t, ht, hct⟩ := hF.2 j c hc
      have hu' : u ∈ (univ : Set Triangulation) ∩ {T | ¬ Finite T.Dart} := by simpa using hu
      have huB : u ∈ B j :=
        (mem_iff_of_measurableSet (hB j) (isFilling_unique hct hcu)).mp ht
      simpa using (show u ∈ B j ∩ {T | ¬ Finite T.Dart} from ⟨huB, hu'.2⟩)
    · simpa only [ite_eq_right hij] using hu

/-- History representatives of perimeter `p` whose UIPT weights sum to one.
The normalization can be supplied by the cycle-weight induction. -/
def HistoryNormalization : Prop :=
  ∀ (A : PeelingAlgorithm) (n p : ℕ), 1 ≤ p →
    ∃ s : Set Triangulation, s.Countable ∧
      (∀ T ∈ s, T.perimeter = p) ∧
      (∀ T ∈ s, ∀ V ∈ s, (A.explore T n).Same (A.explore V n) → T = V) ∧
      ∑' T : s, ENNReal.ofReal (uiptWeight p (A.explore T.val n)) = 1

/-- The UIPT weight is invariant under isomorphism of reachable exploration states. -/
theorem same_uiptWeight (hR : ReachableRegions) {V : Triangulation}
    (h : (H).Same (A.explore V n)) (p : ℕ) :
    uiptWeight p H = uiptWeight p (A.explore V n) := by
  have hi := same_innerVertices hR (explore_reachable A T₀ n)
    (explore_reachable A V n) h
  have hh := same_perimeters h
  unfold uiptWeight
  rw [hi]
  have hZ := congrArg (List.map Z) hh
  have hw := congrArg (List.map cycleWeight) hh
  simp only [List.map_map, Function.comp_def, cycleWeight] at hZ hw
  rw [hZ, hw]

private theorem ae_mem_of_measure_one {X J : Type*} [MeasurableSpace X] [Countable J]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : J → Set X}
    (hE : ∀ i, MeasurableSet (E i)) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (h : ∑' i, μ (E i) = 1) : ∀ᵐ x ∂μ, ∃ i, x ∈ E i := by
  have hm := MeasurableSet.iUnion hE
  have hu : μ (⋃ i, E i) = 1 := (measure_iUnion hd hE).trans h
  have hfull : (⋃ i, E i) =ᵐ[μ] (univ : Set X) :=
    ae_eq_of_subset_of_measure_ge (subset_univ _) (by rw [measure_univ, hu])
      hm.nullMeasurableSet (measure_ne_top μ univ)
  filter_upwards [hfull] with x hx
  exact mem_iUnion.mp (hx.mpr (mem_univ x))

private theorem measure_le_of_ae_cover {X J : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : J → Set X} {S V : Set X}
    (hae : ∀ᵐ x ∂μ, ∃ i, x ∈ E i) (h : ∀ i, S ∩ E i ⊆ V) : μ S ≤ μ V := by
  apply measure_mono_ae
  filter_upwards [hae] with x hx hS
  obtain ⟨i, hi⟩ := hx
  exact h i ⟨hS, hi⟩

private theorem same_of_mem_historyEvents {A : PeelingAlgorithm} {n : ℕ}
    {T V W : Triangulation} (hTW : W ∈ historyEvent A T n) (hVW : W ∈ historyEvent A V n) :
    (A.explore T n).Same (A.explore V n) := by
  have hv (Z : Triangulation) := valid_of_reachable (explore_reachable A Z n)
  exact same_trans (hv T) hTW (same_symm (hv V) (hv W) hVW)

private theorem markedUnion_subset_historyEvent (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) : markedUnion A T n (fun _ => univ) ⊆ historyEvent A T n :=
  fun _ h => (markedUnion_subset_fillingEvent A T n _ (fun _ => MeasurableSet.univ) h).1

private theorem history_cover (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (A : PeelingAlgorithm) (n p : ℕ) (hp : 1 ≤ p) {s : Set Triangulation} [Countable s]
    (hper : ∀ T ∈ s, T.perimeter = p)
    (hd : ∀ T ∈ s, ∀ V ∈ s, (A.explore T n).Same (A.explore V n) → T = V)
    (hs : ∑' T : s, ENNReal.ofReal (uiptWeight p (A.explore T.val n)) = 1) :
    ∀ᵐ W ∂U p, ∃ T : s, W ∈ markedUnion A T.val n (fun _ => univ) := by
  let : IsProbabilityMeasure (U p) := (hU _ hp).1
  let E (T : s) := markedUnion A T.val n (fun _ => univ)
  have he (T : s) : U p (E T) = ENNReal.ofReal (uiptWeight p (A.explore T.val n)) := by
    have h := uipt_markedUnion_univ A T.val n hR hfin hlocal U hU
    rwa [hper T T.property] at h
  have hdis : Pairwise (fun i j : s => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hTi hTj
    have hi := markedUnion_subset_historyEvent A i.val n hTi
    have hj := markedUnion_subset_historyEvent A j.val n hTj
    exact hij (Subtype.ext (hd i i.property j j.property (same_of_mem_historyEvents hi hj)))
  have hm (i : s) : MeasurableSet (E i) :=
    measurableSet_markedUnion A i.val n hlocal _ (fun _ => MeasurableSet.univ)
  have hmass : ∑' i, U p (E i) = 1 := by
    simp_rw [he]
    exact hs
  exact ae_mem_of_measure_one hm hdis hmass

/-- Once the weights sum to one, the marked union leaves no residual UIPT mass at any history. -/
theorem uipt_historyEvent (hR : ReachableRegions) (hfin : FiniteLaw) (hlocal : MixedLocality)
    (hnorm : HistoryNormalization)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    U T₀.perimeter (historyEvent A T₀ n) = ENNReal.ofReal (uiptWeight T₀.perimeter H) := by
  let p := T₀.perimeter
  let S := historyEvent A T₀ n
  let V := markedUnion A T₀ n (fun _ => univ)
  obtain ⟨s, hs, hper, hd, hsum⟩ := hnorm A n p T₀.perimeter_pos
  let : Countable s := hs.to_subtype
  let E (T : s) := markedUnion A T.val n (fun _ => univ)
  have hae : ∀ᵐ W ∂U p, ∃ T : s, W ∈ E T :=
    history_cover hR hfin hlocal U hU A n p T₀.perimeter_pos hper hd hsum
  have he : U p V = ENNReal.ofReal (uiptWeight p H) :=
    uipt_markedUnion_univ A T₀ n hR hfin hlocal U hU
  change U p S = ENNReal.ofReal (uiptWeight p H)
  apply le_antisymm ?_ (he ▸ measure_mono (markedUnion_subset_historyEvent A T₀ n))
  by_cases h : ∃ T : s, (H).Same (A.explore T.val n)
  · obtain ⟨T, hT⟩ := h
    have hup : U p S ≤ U p (E T) := by
      apply measure_le_of_ae_cover hae
      intro i W hW
      have hi := markedUnion_subset_historyEvent A i.val n hW.2
      have h₀ : W ∈ historyEvent A T₀ n := hW.1
      have ht₀ := same_symm (valid_of_reachable (explore_reachable A T₀ n))
        (valid_of_reachable (explore_reachable A T.val n)) hT
      have hti := same_trans (valid_of_reachable (explore_reachable A T.val n)) ht₀
        (same_of_mem_historyEvents h₀ hi)
      have ht : T = i := Subtype.ext (hd T T.property i i.property hti)
      exact ht.symm ▸ hW.2
    have hm : U p (E T) = ENNReal.ofReal (uiptWeight p (A.explore T.val n)) := by
      have h' := uipt_markedUnion_univ A T.val n hR hfin hlocal U hU
      rwa [hper T T.property] at h'
    exact hup.trans_eq (hm.trans (congrArg ENNReal.ofReal (same_uiptWeight A T₀ n hR hT p).symm))
  · have hup : U p S ≤ U p ∅ := by
      apply measure_le_of_ae_cover hae
      intro i W hW
      have hi := markedUnion_subset_historyEvent A i.val n hW.2
      exact (h ⟨i, same_of_mem_historyEvents hW.1 hi⟩).elim
    exact hup.trans (by simp)

/-- The UIPT half of Proposition 3, with its frozen quantifiers and normalization. -/
def InfiniteLaw : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i => h.holes[i].length
    let w : Fin h.holes.length → ℝ := fun j => C (ℓ j) / Z (ℓ j)
    let S := {T : Triangulation | h.Same (A.explore T n)}
    ∀ U : ℕ → Measure Triangulation, (∀ q, 1 ≤ q → IsUIPT q (U q)) →
      U p S = ENNReal.ofReal (uiptWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        U p (fillingEvent A n h B) = U p S * ∑ j, ENNReal.ofReal (w j / ∑ i, w i) *
          ∏ i, if i = j then U (ℓ i) (B i) else boltzmann (ℓ i) (B i)

/-- The UIPT half of Proposition 3 follows from locality and history-weight normalization,
together with the finite half and the existence of the reachable filling regions. -/
theorem infiniteLaw_of_locality_normalization (hR : ReachableRegions) (hfin : FiniteLaw)
    (hlocal : MixedLocality) (hnorm : HistoryNormalization) : InfiniteLaw := by
  intro A T₀ n
  dsimp only
  intro U hU
  have hm := uipt_historyEvent A T₀ n hR hfin hlocal hnorm U hU
  refine ⟨hm, ?_⟩
  intro B hB
  have ha := uipt_markedUnion_univ A T₀ n hR hfin hlocal U hU
  have hae : markedUnion A T₀ n (fun _ => univ) =ᵐ[U T₀.perimeter] historyEvent A T₀ n := by
    let : IsProbabilityMeasure (U T₀.perimeter) := (hU _ T₀.perimeter_pos).1
    apply ae_eq_of_subset_of_measure_ge _ (hm.trans ha.symm).le
      (measurableSet_markedUnion A T₀ n hlocal _ (fun _ => MeasurableSet.univ)).nullMeasurableSet
      (measure_ne_top _ _)
    intro T hT
    exact (markedUnion_subset_fillingEvent A T₀ n _ (fun _ => MeasurableSet.univ) hT).1
  have he : markedUnion A T₀ n B =ᵐ[U T₀.perimeter] fillingEvent A n (A.explore T₀ n) B := by
    rw [markedUnion_eq_inter A T₀ n B hB]
    filter_upwards [hae] with T ht
    apply propext
    constructor
    · exact fun h => h.2
    · intro h
      have hT : T ∈ historyEvent A T₀ n := h.1
      exact ⟨ht.mpr hT, h⟩
  change _ = U T₀.perimeter (historyEvent A T₀ n) * _
  rw [← measure_congr he, hm]
  exact uipt_markedUnion_formula A T₀ n hR hfin hlocal U hU B hB

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
