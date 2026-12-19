/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemModel

/-!
# Measurability and independence at ranked births
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

private def aboveMark (m : ℕ) (w : ℕ → ℕ × ℕ) : Set ℕ := {k | m ≤ (w k).2}

private theorem lt_encard_aboveMark_iff (m j : ℕ) (w : ℕ → ℕ × ℕ) :
    (j : ℕ∞) < (aboveMark m w).encard ↔
      ∃ s : Finset ℕ, s.card = j + 1 ∧ ∀ k ∈ s, m ≤ (w k).2 := by
  constructor
  · intro h
    have hj : (↑(j + 1) : ℕ∞) ≤ (aboveMark m w).encard := by
      generalize he : (aboveMark m w).encard = c at h ⊢
      cases c using ENat.recTopCoe with
      | top => exact le_top
      | coe k => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h : j < k)
    obtain ⟨s, hs, hc⟩ := exists_subset_encard_eq hj
    have hf := finite_of_encard_eq_coe hc
    exact ⟨hf.toFinset, by exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hc,
      fun k hk => hs (hf.mem_toFinset.mp hk)⟩
  · rintro ⟨s, hs, hm⟩
    have h := encard_le_encard (s := (s : Set ℕ)) (t := aboveMark m w) (fun k hk => hm k hk)
    rw [Set.encard_coe_eq_coe_finsetCard, hs] at h
    exact (by exact_mod_cast Nat.lt_succ_self j : (j : ℕ∞) < (↑(j + 1) : ℕ∞)).trans_le h

private theorem measurableSet_exceeds_rank (m j : ℕ) :
    MeasurableSet {w | (j : ℕ∞) < (aboveMark m w).encard} := by
  have he : {w | (j : ℕ∞) < (aboveMark m w).encard} =
      ⋃ s : Finset ℕ, ⋃ _ : s.card = j + 1, ⋂ k ∈ s, {w : ℕ → ℕ × ℕ | m ≤ (w k).2} := by
    ext w
    simp only [mem_ofPred_eq, lt_encard_aboveMark_iff, mem_iUnion, mem_iInter, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_pi_apply k).snd

/-- All ranked starting perimeters are measurable functions of the marked career. -/
theorem measurable_rankedDaughter (j : ℕ) :
    Measurable (fun w : ℕ → ℕ × ℕ => rankedDaughter w j) := by
  let P (m : ℕ) := {w | 0 < m ∧ (j : ℕ∞) < (aboveMark m w).encard}
  have hP (m : ℕ) : MeasurableSet (P m) := by
    by_cases hm : 0 < m
    · simpa only [P, hm, true_and] using measurableSet_exceeds_rank m j
    · simp [P, hm]
  have hpos (k : ℕ) (hk : k ≠ 0) :
      {w | rankedDaughter w j = k} = P k ∩ ⋂ m, ⋂ _ : k < m, (P m)ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    let B : Set ℕ := {m | w ∈ P m}
    change sSup B = k ↔ k ∈ B ∧ ∀ m > k, m ∉ B
    constructor
    · intro he
      have hb : BddAbove B := by
        by_contra hn
        rw [Nat.sSup_of_not_bddAbove hn] at he
        exact hk he.symm
      have hne : B.Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty.mp hn, csSup_empty] at he
        exact hk he.symm
      exact ⟨he ▸ Nat.sSup_mem hne hb, fun m hm hB =>
        (not_le_of_gt hm) (he ▸ le_csSup hb hB)⟩
    · rintro ⟨h, hup⟩
      have hb : k ∈ upperBounds B := fun x hx => le_of_not_gt (fun hl => hup x hl hx)
      exact le_antisymm (csSup_le ⟨k, h⟩ hb) (le_csSup ⟨k, hb⟩ h)
  have hm (k : ℕ) (hk : k ≠ 0) : MeasurableSet {w | rankedDaughter w j = k} := by
    rw [hpos k hk]
    exact (hP k).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => (hP m).compl)
  apply measurable_to_countable'
  intro k
  by_cases hk : k = 0
  · subst k
    have he : (fun w : ℕ → ℕ × ℕ => rankedDaughter w j) ⁻¹' {0} =
        (⋃ k, ⋃ _ : k ≠ 0, {w | rankedDaughter w j = k})ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        exists_prop]
      constructor
      · rintro h ⟨k, hk, rfl⟩
        exact hk h
      · intro h
        by_contra hn
        exact h ⟨rankedDaughter w j, hn, rfl⟩
    rw [he]
    exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => hm k hk).compl
  · exact hm k hk

/-- The recursion selecting a driver's career at its birth perimeter is measurable. -/
theorem measurable_markedCell (p : ℕ) (u : Ulam) :
    Measurable (fun D : MarkedSeedSpace => markedCell p D u) := by
  induction u with
  | nil => exact (measurable_pi_apply p).comp (measurable_pi_apply [])
  | cons j u ih =>
    have he : Measurable fun z : MarkedSeedSpace × ℕ => z.1 (j :: u) z.2 :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply k).comp (measurable_pi_apply (j :: u))
    exact he.comp (measurable_id.prodMk ((measurable_rankedDaughter j).comp ih))

/-- The marked career depends only on the seeds indexed by its suffix ancestors. -/
theorem markedCell_eq_of_suffix (p : ℕ) (u : Ulam) {D E : MarkedSeedSpace}
    (h : ∀ v, v <:+ u → D v = E v) : markedCell p D u = markedCell p E u := by
  induction u with
  | nil => exact congrFun (h [] List.suffix_rfl) p
  | cons j u ih =>
    have he := ih (fun v hv => h v (hv.trans (List.suffix_cons j u)))
    rw [markedCell, markedCell, he, h _ List.suffix_rfl]

/-- A mother's marked career is independent of the complete seed of her daughter. -/
theorem indepFun_markedCell_child {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → MarkedSeedSpace} (hD : IsMarkedDriving D μ) (p : ℕ) (u : Ulam) (j : ℕ) :
    IndepFun (fun ω => markedCell p (D ω) u) (fun ω => D ω (j :: u)) μ := by
  classical
  let S : Set Ulam := {v | v <:+ u}
  let T : Set Ulam := {j :: u}
  have hdis : Disjoint S T := by
    refine Set.disjoint_left.mpr fun v hv ht => ?_
    have he : v = j :: u := ht
    subst v
    have h := List.IsSuffix.length_le hv
    simp at h
  have hMeas (u : Ulam) : Measurable fun ω => D ω u :=
    Measurable.of_eval fun m => Measurable.of_eval (hD.measurable u m)
  have h := hD.indep.indepFun_set S T hdis hMeas
  let extend (x : S → ℕ → ℕ → ℕ × ℕ) : MarkedSeedSpace :=
    fun v => if hv : v ∈ S then x ⟨v, hv⟩ else fun _ _ => (0, 0)
  have hext : Measurable extend := by
    apply Measurable.of_eval
    intro v
    by_cases hv : v ∈ S
    · simpa [extend, hv] using (measurable_pi_apply (⟨v, hv⟩ : S) :
        Measurable fun x : S → ℕ → ℕ → ℕ × ℕ => x ⟨v, hv⟩)
    · simp [extend, hv]
  have hc : (fun ω => markedCell p (extend fun v : S => D ω v) u) =
      fun ω => markedCell p (D ω) u := by
    funext ω
    apply markedCell_eq_of_suffix
    intro v hv
    have hs : v ∈ S := hv
    simp [extend, hs]
  have hi := h.comp ((measurable_markedCell p u).comp hext)
    (measurable_pi_apply (⟨j :: u, rfl⟩ : T))
  change IndepFun (fun ω => markedCell p (extend fun v : S => D ω v) u)
    (fun ω => D ω (j :: u)) μ at hi
  rwa [hc] at hi

/-- Conditional on the mother's complete marked career and its selected birth perimeter,
the daughter's marked career has the driver's law at that perimeter. This identity is
expressed on a measurable maternal event with a prescribed birth perimeter. -/
theorem daughter_career_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → MarkedSeedSpace} (hD : IsMarkedDriving D μ) (p : ℕ) (u : Ulam) (j m : ℕ)
    {B C : Set (ℕ → ℕ × ℕ)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    μ {ω | markedCell p (D ω) u ∈ B ∧
        rankedDaughter (markedCell p (D ω) u) j = m ∧ markedCell p (D ω) (j :: u) ∈ C} =
      μ {ω | markedCell p (D ω) u ∈ B ∧ rankedDaughter (markedCell p (D ω) u) j = m} *
        μ {ω | D ω (j :: u) m ∈ C} := by
  let S := B ∩ (fun w => rankedDaughter w j) ⁻¹' {m}
  let T := (fun z : ℕ → ℕ → ℕ × ℕ => z m) ⁻¹' C
  have hS : MeasurableSet S := hB.inter (measurable_rankedDaughter j (measurableSet_singleton _))
  have hT : MeasurableSet T := measurable_pi_apply m hC
  have he : {ω | markedCell p (D ω) u ∈ B ∧
      rankedDaughter (markedCell p (D ω) u) j = m ∧ markedCell p (D ω) (j :: u) ∈ C} =
      (fun ω => markedCell p (D ω) u) ⁻¹' S ∩ (fun ω => D ω (j :: u)) ⁻¹' T := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, S, T, mem_singleton_iff, markedCell]
    constructor
    · rintro ⟨h, rfl, hk⟩
      exact ⟨⟨h, rfl⟩, hk⟩
    · rintro ⟨⟨h, he⟩, hk⟩
      exact ⟨h, he, by rwa [he]⟩
  rw [he]
  exact (indepFun_markedCell_child hD p u j).measure_inter_preimage_eq_mul S T hS hT


end Lemma17Node
end PlanarMapsGrowthFragmentations
