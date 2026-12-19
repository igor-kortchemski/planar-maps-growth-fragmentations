/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25HistoryLower
public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialWeights

/-!
# Realizing the two marked trials on fresh stateful history classes
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

/-- Which oriented event realizes a marked strictly largest step. -/
def trialOrientation (z k : ℕ) (flip : Bool) : Event :=
  .split (if flip then z - 1 - k else k)

private theorem trialOrientation_inj {z k l : ℕ} {a b : Bool}
    (hk : k + 1 < z - k) (hl : l + 1 < z - l)
    (h : trialOrientation z k a = trialOrientation z l b) : k = l ∧ a = b := by
  cases a <;> cases b <;> simp [trialOrientation] at h ⊢ <;> omega

private theorem trialOrientation_admissible {z k : ℕ} (hk : k + 1 < z - k) (a : Bool) :
    Admissible z (trialOrientation z k a) := by
  cases a <;> simp [trialOrientation, Admissible] <;> omega

private theorem trialOrientation_sum {z k : ℕ} (hk : k + 1 < z - k) :
    (∑ a : Bool, ENNReal.ofReal (eventWeight z (trialOrientation z k a))) =
      ENNReal.ofReal (markedKernel z (z - k, k + 1)) := by
  rw [Fintype.sum_bool]
  simp only [trialOrientation, Bool.false_eq_true, ↓reduceIte, eventWeight]
  rw [add_comm, ← ENNReal.ofReal_add
      (K1Weights.bSplit_nonneg partitionFunction (by omega) (by omega))
    (K1Weights.bSplit_nonneg partitionFunction (by omega) (by omega) : 0 ≤ bSplit z (z - 1 - k))]
  rw [largest_split_eq hk, largest_markedKernel_split hk]

private theorem marked_grow_weight {z : ℕ} (hz : 1 ≤ z) :
    markedKernel z (z + 1, 0) = bNew z := by
  rw [largest_markedKernel_grow hz, ← largest_grow_eq hz]

/-- A lower bound for successful trial histories, derived by induction over the
number of available steps. In a live history the policy must select the trial
hole. A growth or a permitted small split must continue with its larger child.
A prescribed winning jump may instead invoke a lower bound for a subsequent phase. -/
theorem history_trial_lower {σ : Type*} (P : Policy σ) (Q : LargestTrial)
    (G : Triangulation → ℕ → ℕ → Prop) {E : Set Triangulation} (hE : MeasurableSet E)
    (γ : ℝ≥0∞)
    (hzone : ∀ z, Q.live z → 1 ≤ z ∧ Disjoint (Finset.range (Q.cutoff z)) (Q.winning z) ∧
      ∀ k ∈ Finset.range (Q.cutoff z) ∪ Q.winning z, k + 1 < z - k)
    (hchoice : ∀ T n z, Finite T.Dart → T.perimeter = 1 → G T n z → Q.live z →
      ∃ i : Fin (P.run T n).1.holes.length,
        (P.run T n).1.holes[i].length = z ∧
          P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some (i.val, 0))
    (hterminal : ∀ T n z, Finite T.Dart → T.perimeter = 1 → G T n z →
      ¬ Q.live z → Q.target z → boltzmann 1 (finiteMonogonHistory P T n) * γ ≤
        boltzmann 1 (finiteMonogonHistory P T n ∩ E))
    (htrans : ∀ T n z, Finite T.Dart → T.perimeter = 1 → G T n z → Q.live z →
      ∀ L R : List (List T.Dart), ∀ c : List T.Dart, ∀ i k : ℕ, ∀ hk : k < c.length,
      i = L.length →
      P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some (i, k) →
      (P.run T n).1.holes = L ++ c :: R →
      P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]) → c.length = z →
      ∀ U ∈ finiteMonogonHistory P T n, ∀ e : Event,
        (P.run U (n + 1)).1.holes.map List.length =
          L.map List.length ++ replacementPerimeters z e ++ R.map List.length →
        (e = .grow → G U (n + 1) (z + 1)) ∧
        (∀ l < Q.cutoff z, ∀ flip, e = trialOrientation z l flip → G U (n + 1) (z - l)) ∧
        (∀ l ∈ Q.winning z, ∀ flip, e = trialOrientation z l flip →
          boltzmann 1 (finiteMonogonHistory P U (n + 1)) * γ ≤
            boltzmann 1 (finiteMonogonHistory P U (n + 1) ∩ E))) :
    ∀ N T n z, Finite T.Dart → T.perimeter = 1 →
      (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) → G T n z →
      boltzmann 1 (finiteMonogonHistory P T n) * (ENNReal.ofReal (Q.success N z) * γ) ≤
        boltzmann 1 (finiteMonogonHistory P T n ∩ E) := by
  have terminal (N : ℕ) (T : Triangulation) (n z : ℕ) (hf : Finite T.Dart)
      (hp : T.perimeter = 1) (hg : G T n z) (hl : ¬Q.live z) :
      boltzmann 1 (finiteMonogonHistory P T n) * (ENNReal.ofReal (Q.success N z) * γ) ≤
        boltzmann 1 (finiteMonogonHistory P T n ∩ E) := by
    have he : Q.success N z = if Q.target z then 1 else 0 := by
      cases N <;> simp [LargestTrial.success, hl]
    rw [he]
    split
    · simpa only [ENNReal.ofReal_one, one_mul] using hterminal T n z hf hp hg hl (by assumption)
    · simp
  intro N
  induction N with
  | zero =>
    intro T n z hf hp _ hg
    by_cases h : Q.live z
    · simp [LargestTrial.success, h]
    · exact terminal _ _ _ _ hf hp hg h
  | succ N ih =>
    intro T n z hf hp hsteps hg
    let : Finite T.Dart := hf
    by_cases hl : Q.live z
    swap
    · exact terminal _ _ _ _ hf hp hg hl
    obtain ⟨hz, hdis, hstrict⟩ := hzone z hl
    obtain ⟨i, hi, hchoose⟩ := hchoice T n z hf hp hg hl
    let c := (P.run T n).1.holes[i]
    obtain ⟨d, hd, hn⟩ := selected_of_choice P (P.run_reachable T n) i.isLt hchoose
    have hc : 0 < c.length := by
      change 0 < (P.run T n).1.holes[i].length
      rw [hi]
      omega
    have hed : c[0] = d := Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hd)
    subst d
    let H := (P.run T n).1.holes
    let L := H.take i
    let R := H.drop (i.val + 1)
    have hh : H = L ++ c :: R := by
      change H = H.take i.val ++ H[i.val] :: H.drop (i.val + 1)
      rw [← List.singleton_append, ← List.append_assoc,
        List.take_append_getElem (show i.val < H.length from i.isLt), List.take_append_drop]
    have hc' : c.length = z := hi
    let K := Finset.range (Q.cutoff z) ∪ Q.winning z
    let ι := Option ((↑K : Type) × Bool)
    let e : ι → Event := fun x => match x with
      | none => .grow
      | some (k, flip) => trialOrientation z k.val flip
    let F (k : ℕ) : ℝ≥0∞ :=
      if k ∈ Q.winning z then 1 else ENNReal.ofReal (Q.success N (z - k))
    let v : ι → ℝ≥0∞ := fun x => (match x with
      | none => ENNReal.ofReal (Q.success N (z + 1))
      | some (k, _) => F k.val) * γ
    have hin : Set.InjOn e (Finset.univ : Finset ι) := by
      intro x _ y _ hxy
      cases x with
      | none => cases y with
        | none => rfl
        | some y => cases y; simp [e, trialOrientation] at hxy
      | some x =>
        obtain ⟨k, a⟩ := x
        cases y with
        | none => simp [e, trialOrientation] at hxy
        | some y =>
          obtain ⟨l, b⟩ := y
          obtain ⟨hkl, hab⟩ := trialOrientation_inj (hstrict _ k.property)
            (hstrict _ l.property) (Option.some.inj (congrArg some hxy))
          have hkl' : k = l := Subtype.ext hkl
          subst l
          subst b
          rfl
    have had (x : ι) (_ : x ∈ Finset.univ) : Admissible c.length (e x) := by
      rw [hc']
      cases x with
      | none => trivial
      | some x => exact trialOrientation_admissible (hstrict _ x.1.property) x.2
    have hsum : (∑ x : ι, ENNReal.ofReal (eventWeight c.length (e x)) * v x) =
        ENNReal.ofReal (Q.success (N + 1) z) * γ := by
      rw [hc', Fintype.sum_option, Fintype.sum_prod_type]
      change (ENNReal.ofReal (bNew z) * (ENNReal.ofReal (Q.success N (z + 1)) * γ) +
        ∑ x : ↥K, ∑ flip : Bool, ENNReal.ofReal
          (eventWeight z (trialOrientation z x.val flip)) * (F x.val * γ)) = _
      simp_rw [← Finset.sum_mul, trialOrientation_sum (hstrict _ (Subtype.property _))]
      rw [Finset.sum_coe_sort K (fun k => ENNReal.ofReal (markedKernel z (z - k, k + 1)) *
        (F k * γ))]
      rw [Finset.sum_union hdis]
      have hgood :
          (∑ k ∈ Finset.range (Q.cutoff z),
            ENNReal.ofReal (markedKernel z (z - k, k + 1)) * (F k * γ)) =
          (∑ k ∈ Finset.range (Q.cutoff z), ENNReal.ofReal
            (markedKernel z (z - k, k + 1) * Q.success N (z - k))) * γ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hkw : k ∉ Q.winning z := fun hw => Finset.disjoint_left.mp hdis hk hw
        rw [show F k = ENNReal.ofReal (Q.success N (z - k)) from ite_eq_right hkw,
          ← mul_assoc, ← ENNReal.ofReal_mul
          (K1Weights.markedKernel_nonneg partitionFunction _ _)]
      have hwin :
          (∑ k ∈ Q.winning z, ENNReal.ofReal (markedKernel z (z - k, k + 1)) * (F k * γ)) =
          (∑ k ∈ Q.winning z, ENNReal.ofReal (markedKernel z (z - k, k + 1))) * γ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => by simp [F, hk]
      rw [hgood, hwin, ← mul_assoc, ← marked_grow_weight hz,
        ← ENNReal.ofReal_mul (K1Weights.markedKernel_nonneg partitionFunction _ _)]
      simp only [LargestTrial.success, ite_eq_left hl]
      have hn' a : 0 ≤ markedKernel z a := K1Weights.markedKernel_nonneg partitionFunction _ _
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hn' _) (add_nonneg
        (mul_nonneg (hn' _) (Q.success_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hn' _) (Q.success_nonneg _ _))),
        ENNReal.ofReal_add (mul_nonneg (hn' _) (Q.success_nonneg _ _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (hn' _) (Q.success_nonneg _ _)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn' _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hn' _) (Q.success_nonneg _ _))]
      simp only [add_mul]
      abel
    rw [← hsum]
    apply history_step_lower P Finset.univ e hin v T hp n hsteps hc hh hn had hE
    intro x _ U hU hq
    have hh' := P.memory_eq_of_sameHistory hsteps hU.2.2
    obtain ⟨f, hf'⟩ := hU.2.2 n le_rfl
    have hselU : (P.selected (P.run U n).1 (P.run U n).2).isSome := by
      rw [← hh', P.selected_iso hf', Option.isSome_map, hn]
      rfl
    let hfull : ∀ j < n + 1, (P.selected (P.run U j).1 (P.run U j).2).isSome := by
      intro j hj
      by_cases he : j = n
      · subst j
        exact hselU
      · exact history_steps P hsteps hU.2.2 j (by omega)
    have hiL : i.val = L.length := by
      change i.val = (H.take i.val).length
      rw [List.length_take, min_eq_left (show i.val ≤ H.length from i.isLt.le)]
    have ht := htrans T n z hf hp hg hl L R c i 0 hc hiL hchoose hh hn hc' U hU (e x)
      (by simpa only [hc'] using hq)
    cases x with
    | none => exact ih U (n + 1) _ hU.1 hU.2.1 hfull (ht.1 rfl)
    | some x =>
      obtain ⟨k, flip⟩ := x
      by_cases hw : k.val ∈ Q.winning z
      · simpa [v, F, hw] using ht.2.2 k.val hw flip rfl
      · have hk := (Finset.mem_union.mp k.property).resolve_right hw
        simpa [v, F, hw] using ih U (n + 1) _ hU.1 hU.2.1 hfull
          (ht.2.1 k.val (Finset.mem_range.mp hk) flip rfl)

end Lemma25Node
end PlanarMapsGrowthFragmentations
