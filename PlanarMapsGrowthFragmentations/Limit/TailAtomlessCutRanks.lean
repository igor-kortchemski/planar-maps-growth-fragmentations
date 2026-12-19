/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiRestart

/-!
# Ranked daughter labels at a deterministic cut
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open LampertiPath

/-- Change the root daughter's label, leaving every subsequent label unchanged. -/
def relabelWord (r : ℕ → ℕ) : Ulam → Ulam
  | [] => []
  | [j] => [r j]
  | i :: j :: u => i :: relabelWord r (j :: u)

@[simp] theorem relabelWord_eq_nil_iff (r : ℕ → ℕ) (u : Ulam) :
    relabelWord r u = [] ↔ u = [] := by
  cases u with
  | nil => simp [relabelWord]
  | cons i u => cases u <;> simp [relabelWord]

theorem relabelWord_cons_of_ne_nil (r : ℕ → ℕ) (i : ℕ) {u : Ulam} (hu : u ≠ []) :
    relabelWord r (i :: u) = i :: relabelWord r u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons j u => rfl

theorem relabelWord_injective {r : ℕ → ℕ} (hr : Injective r) :
    Injective (relabelWord r) := by
  intro u
  induction u with
  | nil => intro v h; exact ((relabelWord_eq_nil_iff r v).mp h.symm).symm
  | cons i u ih =>
    intro v h
    have hv : v ≠ [] := by
      rintro rfl
      exact List.cons_ne_nil i u ((relabelWord_eq_nil_iff r _).mp h)
    obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hv
    cases u with
    | nil =>
      cases v with
      | nil => simpa [relabelWord] using hr (List.cons.inj h).1
      | cons k v =>
        have hbad := (relabelWord_eq_nil_iff r (k :: v)).mp (List.cons.inj h).2.symm
        exact (List.cons_ne_nil k v hbad).elim
    | cons k u =>
      cases v with
      | nil =>
        have hbad := (relabelWord_eq_nil_iff r (k :: u)).mp (List.cons.inj h).2
        exact (List.cons_ne_nil k u hbad).elim
      | cons l v =>
        obtain ⟨hij, huv⟩ := List.cons.inj h
        rw [hij, ih huv]

/-- An injection on daughter labels induces an injection on the non-root words. -/
def relabelNonRoot (r : ℕ ↪ ℕ) : NonRoot ↪ NonRoot where
  toFun u := ⟨relabelWord r u, fun h => u.2 ((relabelWord_eq_nil_iff r u).mp h)⟩
  inj' _ _ h := Subtype.ext (relabelWord_injective r.injective (congrArg Subtype.val h))

/-- The matching original rank, using the least index with the requested jump time. -/
noncomputable def matchingRank (b : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ :=
  open Classical in
  if h : ∃ i, b i = t then Nat.find h else 0

theorem matchingRank_spec {b : ℕ → ℝ≥0} {t : ℝ≥0} (h : ∃ i, b i = t) :
    b (matchingRank b t) = t := by
  rw [matchingRank, dite_eq_left h]
  exact Nat.find_spec h

/-- Selecting a rank from a countable list of measurable jump times is measurable. -/
theorem measurable_matchingRank {A : Type*} [MeasurableSpace A] {b : A → ℕ → ℝ≥0}
    {t : A → ℝ≥0} (hb : ∀ i, Measurable fun z => b z i) (ht : Measurable t) :
    Measurable fun z => matchingRank (b z) (t z) := by
  classical
  apply measurable_to_countable'
  intro i
  have he (j : ℕ) : MeasurableSet {z | b z j = t z} := measurableSet_eq_fun (hb j) ht
  have hnone : MeasurableSet {z | ¬ ∃ j, b z j = t z} := by
    change MeasurableSet ({z | ∃ j, b z j = t z} : Set A)ᶜ
    rw [Set.ofPred_exists]
    exact (MeasurableSet.iUnion he).compl
  have hgraph : {z | matchingRank (b z) (t z) = i} =
      ({z | b z i = t z} ∩ ⋂ j : Fin i, {z | b z j ≠ t z}) ∪
        ({z | ¬ ∃ j, b z j = t z} ∩ {z | (0 : ℕ) = i}) := by
    ext z
    by_cases hz : ∃ j, b z j = t z
    · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, hz, not_true_eq_false,
        false_and, or_false, matchingRank, dite_eq_left]
      constructor
      · intro h
        exact ⟨h ▸ Nat.find_spec hz, fun j => Nat.find_min hz (h.symm ▸ j.isLt)⟩
      · rintro ⟨hi, hlt⟩
        exact (Nat.find_eq_iff hz).mpr ⟨hi, fun j hj => hlt ⟨j, hj⟩⟩
    · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, hz, not_false_eq_true,
        true_and, matchingRank, dite_eq_right]
      exact ⟨Or.inr, fun h => h.elim (fun h => (hz ⟨i, h.1⟩).elim) id⟩
  change MeasurableSet {z | matchingRank (b z) (t z) = i}
  rw [hgraph]
  refine ((he i).inter (MeasurableSet.iInter fun j : Fin i => (he j).compl)).union
    (hnone.inter ?_)
  exact measurableSet_eq_fun
    (measurable_const : Measurable fun _ : A => (0 : ℕ)) measurable_const

/-- An affine restart identifies the ranked future jumps with an injective sublist of the
original ranked jumps. -/
theorem matchingRank_postCut {f g : ℝ≥0 → ℝ} {a d : ℝ≥0} {x : ℝ}
    (hd : 0 < d) (hx : 0 < x)
    (hf : IsCadlag f) (hg : IsCadlag g)
    {Tf Tg : ℝ≥0} (hfabs : ∀ t ≥ Tf, f t = 0) (hgabs : ∀ t ≥ Tg, g t = 0)
    (hfi : {t | 0 < drop f t}.Infinite) (hgi : {t | 0 < drop g t}.Infinite)
    (hdrop : ∀ t > 0, drop f (a + d * t) = x * drop g t) :
    let b := fun i => (jumpTime f i).toNNReal
    let b' := fun i => (jumpTime g i).toNNReal
    let r := fun j => matchingRank b (a + d * b' j)
    Injective r ∧ range r = {i | a < b i} ∧
      ∀ j, b (r j) = a + d * b' j ∧ jumpSize f (r j) = x * jumpSize g j := by
  dsimp only
  let b := fun i => (jumpTime f i).toNNReal
  let b' := fun i => (jumpTime g i).toNNReal
  let r := fun j => matchingRank b (a + d * b' j)
  change Injective r ∧ range r = {i | a < b i} ∧ _
  obtain ⟨hfRank, hfEnum⟩ := jumpTime_jumpSize_enumeration hf hfabs hfi
  obtain ⟨hgRank, hgEnum⟩ := jumpTime_jumpSize_enumeration hg hgabs hgi
  have hpos (j : ℕ) : 0 < b' j := by
    have hj : 0 < drop g (b' j) := (hgRank j).1
    by_contra! h
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hj
    exact (lt_irrefl _ hj)
  have heq (j : ℕ) : b (r j) = a + d * b' j := by
    apply matchingRank_spec
    obtain ⟨i, hi, -⟩ := hfEnum (a + d * b' j) (by
      rw [hdrop _ (hpos j)]
      exact mul_pos hx (hgRank j).1)
    exact ⟨i, hi.1⟩
  have hinj {F : ℝ≥0 → ℝ} (hF : ∀ i, IsRankedJump F i (jumpTime F i).toNNReal) :
      Injective fun i => (jumpTime F i).toNNReal := by
    intro i j h
    have hi := (hF i).2
    change (jumpTime F i).toNNReal = (jumpTime F j).toNNReal at h
    rw [h] at hi
    exact Nat.cast_inj.mp (hi.symm.trans (hF j).2)
  have hmono : StrictMono (fun t => a + d * t) :=
    fun _ _ h => add_lt_add_right (strictMono_mul_left_of_pos hd h) a
  refine ⟨fun i j h => hinj hgRank (hmono.injective ((heq i).symm.trans (h ▸ heq j))), ?_, ?_⟩
  · ext i
    constructor
    · rintro ⟨j, rfl⟩
      rw [mem_ofPred_eq, heq]
      exact lt_add_of_pos_right _ (mul_pos hd (hpos j))
    · intro hi
      let t := (b i - a) / d
      have ht : 0 < t := div_pos (tsub_pos_of_lt hi) hd
      have hti : a + d * t = b i := by
        dsimp [t]
        rw [mul_div_cancel₀ _ hd.ne']
        exact add_tsub_cancel_of_le (show a ≤ b i from hi.le)
      have hgt : 0 < drop g t := by
        have h := (hfRank i).1
        change 0 < drop f (b i) at h
        rw [← hti, hdrop _ ht] at h
        exact pos_of_mul_pos_right h hx.le
      obtain ⟨j, hj, -⟩ := hgEnum t hgt
      have hj' : b' j = t := hj.1
      exact ⟨j, hinj hfRank ((heq j).trans (by rw [hj', hti]))⟩
  · intro j
    refine ⟨heq j, ?_⟩
    change drop f (b (r j)) = x * drop g (b' j)
    rw [heq, hdrop _ (hpos j)]

end PlanarMapsGrowthFragmentations.TailAtomless
