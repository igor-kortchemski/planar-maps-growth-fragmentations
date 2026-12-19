/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootEvents
public import PlanarMapsGrowthFragmentations.Layers.TwigClockGeometry

/-!
# Comparing initial height profiles along the same oriented peeling career

Encode a cycle of perimeter `m`, minimum height `h`, and high count `j` by `h * m + j`.
The larger successor cycle updates this integer in an order-preserving way. Raising every
initial height by one commutes with the update.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry PeelingD2 Proposition3Finite WithHoles Twigs

/-- The number of vertices at the higher old level on the continuing cycle. -/
def retainedHigh (m j : ℕ) : Event → ℕ
  | .close => 0
  | .grow => j + 1
  | .split k => if m - k ≤ k + 1 then min j (k + 1) else j - k

/-- Update the sum of the heights on the continuing cycle from the old sum and oriented event. -/
def profileStep (m : ℕ) (e : Event) (s : ℕ) : ℕ :=
  (s / m) * eventPerimeter m e + retainedHigh m (s % m) e

private theorem retainedHigh_mono (m : ℕ) (e : Event) :
    Monotone fun j => retainedHigh m j e := by
  intro i j hij
  cases e with
  | close => exact le_rfl
  | grow => exact Nat.succ_le_succ hij
  | split k =>
    simp only [retainedHigh]
    split_ifs
    · exact min_le_min_right _ hij
    · exact Nat.sub_le_sub_right hij _

private theorem retainedHigh_le {m j : ℕ} (hj : j ≤ m) (e : Event) :
    retainedHigh m j e ≤ eventPerimeter m e := by
  cases e with
  | close => exact le_rfl
  | grow => exact Nat.succ_le_succ hj
  | split k =>
    simp only [retainedHigh, eventPerimeter]
    split_ifs
    · exact (min_le_right _ _).trans (le_max_left _ _)
    · exact (Nat.sub_le_sub_right hj _).trans (le_max_right _ _)

/-- The update preserves the order of the encoded height profiles. -/
theorem profileStep_mono {m : ℕ} (hm₀ : 0 < m) (e : Event) : Monotone (profileStep m e) := by
  intro i j hij
  have hd := Nat.div_le_div_right (c := m) hij
  rcases hd.eq_or_lt with he | he
  · have hm : i % m ≤ j % m := by
      have hi := Nat.mod_add_div i m
      have hj := Nat.mod_add_div j m
      rw [he] at hi
      omega
    unfold profileStep
    rw [he]
    exact Nat.add_le_add_left (retainedHigh_mono m e hm) _
  · let q := eventPerimeter m e
    change i / m * q + retainedHigh m (i % m) e ≤ j / m * q + retainedHigh m (j % m) e
    calc
      _ ≤ i / m * q + q := Nat.add_le_add_left (retainedHigh_le (Nat.mod_lt i hm₀).le e) _
      _ = (i / m + 1) * q := by rw [Nat.add_mul, one_mul]
      _ ≤ j / m * q := Nat.mul_le_mul_right q he
      _ ≤ _ := Nat.le_add_right _ _

/-- Raising every height by one raises the updated sum by the successor perimeter. -/
theorem profileStep_add_perimeter {m : ℕ} (hm : 0 < m) (e : Event) (s : ℕ) :
    profileStep m e (s + m) = profileStep m e s + eventPerimeter m e := by
  unfold profileStep
  rw [Nat.add_mod_right, Nat.add_div_right s hm,
    Nat.add_mul, one_mul]
  ac_rfl

/-- Two profiles evolving through the same oriented career stay ordered within one layer
if they started ordered within one layer. -/
theorem profile_career_compare {P L H : ℕ → ℕ} {E : ℕ → Event} {N : ℕ}
    (hP : ∀ i < N, 0 < P i ∧ P (i + 1) = eventPerimeter (P i) (E i))
    (hL : ∀ i < N, L (i + 1) = profileStep (P i) (E i) (L i))
    (hH : ∀ i < N, H (i + 1) = profileStep (P i) (E i) (H i))
    (h₀ : L 0 ≤ H 0 ∧ H 0 ≤ L 0 + P 0) :
    ∀ i ≤ N, L i ≤ H i ∧ H i ≤ L i + P i := by
  intro i
  induction i with
  | zero => exact fun _ => h₀
  | succ i ih =>
    intro hi
    have hi' : i < N := hi
    obtain ⟨hl, hh⟩ := ih hi'.le
    obtain ⟨hp, hP'⟩ := hP i hi'
    rw [hH i hi', hL i hi', hP', ← profileStep_add_perimeter hp (E i)]
    exact ⟨profileStep_mono hp _ hl, profileStep_mono hp _ hh⟩

private theorem heightSum_of_profile {T : RootedMap} {c : List T.Dart} {h j r : ℕ}
    (hc : Profile c h j r) : (heights c).sum = h * c.length + j := by
  rw [← hc.perm.sum_eq, List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat,
    hc.length]
  ring

private theorem profileStep_eq_of_profile {T : RootedMap} {c : List T.Dart} {h j r : ℕ}
    (hc : Profile c h j r) (hr : 0 < r) (e : Event) :
    profileStep c.length e (heights c).sum =
      h * eventPerimeter c.length e + retainedHigh c.length j e := by
  have hj : j < c.length := by rw [hc.length]; omega
  rw [heightSum_of_profile hc, profileStep, Nat.mul_add_mod_of_lt hj,
    Nat.mul_comm h c.length, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, add_zero]

/-- At each step with perimeter at least three, the size and encoded height of the actual
twig follow the oriented perimeter and profile updates. -/
theorem twig_profileStep {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    {u : Ulam} {i : ℕ} (hm : 3 ≤ (A.cycle T u i).length) :
    ∃ (n : ℕ) (d : T.Dart),
      let c := A.cycle T u i
      let q := A.cycle T u (i + 1)
      let E := event d (after d c)
      c ∈ (A.explore T n).holes ∧ d ∈ c ∧ A.next T (A.explore T n) = some d ∧
        q.length = eventPerimeter c.length E ∧
        (heights q).sum = profileStep c.length E (heights c).sum := by
  classical
  have hne : A.cycle T u i ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨n, d, hc, hd, hn, hq⟩ := twig_step hA hne
  refine ⟨n, d, hc, hd, hn, ?_⟩
  let c := A.cycle T u i
  let q := A.cycle T u (i + 1)
  change q = ((newCycles d c)[0]?).getD [] at hq
  have hper := peelHole_perimeters d (after d c)
  rw [Twigs.length_cons_after hd] at hper
  change q.length = eventPerimeter c.length (event d (after d c)) ∧
    (heights q).sum = profileStep c.length (event d (after d c)) (heights c).sum
  cases he : event d (after d c) with
  | close =>
    rw [he] at hper
    have := congrArg List.length hper
    have hnil : peelHole d (after d c) = [] := by simpa using this
    simp [newCycles, hnil] at hq
    simp [hq, heights, eventPerimeter, profileStep, retainedHigh]
  | grow =>
    rw [he] at hper
    have hlen : (peelHole d (after d c)).length = 1 := by
      simpa using congrArg List.length hper
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen
    have hqw : q = w := by simpa [newCycles, hw] using hq
    have hqmem : q ∈ peelHole d (after d c) := by simp [hqw, hw]
    obtain ⟨j, r, hp, hprof, _⟩ := grow_profile_of_isLayers hA hc hd hn he hqmem
    have hlen' : q.length = c.length + 1 := by rw [hprof.length, hp.length]; omega
    refine ⟨hlen', ?_⟩
    rw [heightSum_of_profile hprof, profileStep_eq_of_profile hp (Nat.succ_pos _),
      hlen']
    rfl
  | split k =>
    obtain ⟨j, r, q₁, q₂, hh, hp, h₁, h₂⟩ := split_profiles_of_isLayers hA hc hd hn he
    change peelHole d (after d c) = [q₁, q₂] at hh
    rw [hh, he] at hper
    have hlens : [q₁.length, q₂.length] = [k + 1, c.length - k] := hper
    have hlen₁ := (List.cons.inj hlens).1
    have hlen₂ := (List.cons.inj (List.cons.inj hlens).2).1
    rw [newCycles, hh, List.mergeSort_pair, hlen₁, hlen₂] at hq
    by_cases h : c.length - k ≤ k + 1
    · have hq' : q = q₁ := by simpa only [h, decide_true, ↓reduceIte,
        List.getElem?_cons_zero, Option.getD_some] using hq
      refine ⟨?_, ?_⟩
      · rw [hq', hlen₁, eventPerimeter, max_eq_left h]
      · rw [hq', profileStep_eq_of_profile hp (Nat.succ_pos _),
          heightSum_of_profile h₁, hlen₁]
        change _ = _ * (max (k + 1) (c.length - k)) +
          (if c.length - k ≤ k + 1 then min j (k + 1) else j - k)
        rw [max_eq_left h, ite_eq_left h]
    · have hq' : q = q₂ := by simpa only [h, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.getElem?_cons_zero, Option.getD_some] using hq
      refine ⟨?_, ?_⟩
      · rw [hq', hlen₂, eventPerimeter, max_eq_right (le_of_not_ge h)]
      · rw [hq', profileStep_eq_of_profile hp (Nat.succ_pos _),
          heightSum_of_profile h₂, hlen₂]
        change _ = _ * (max (k + 1) (c.length - k)) +
          (if c.length - k ≤ k + 1 then min j (k + 1) else j - k)
        rw [max_eq_right (le_of_not_ge h), ite_eq_right h]

private theorem profileStep_add_mul {m : ℕ} (hm : 0 < m) (e : Event) (s h : ℕ) :
    profileStep m e (s + h * m) = profileStep m e s + h * eventPerimeter m e := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, profileStep_add_perimeter hm, ih, Nat.succ_mul,
      Nat.add_assoc]

/-- Dividing the height sum of a live cycle by its perimeter gives its minimum height. -/
theorem twig_heightSum_div_perimeter {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : Ulam} {i : ℕ} (hi : A.cycle T u i ≠ []) :
    (heights (A.cycle T u i)).sum / (A.cycle T u i).length =
      (minOn T.toRootedMap (A.cycle T u i)).toNat := by
  obtain ⟨n, d, hc, hd, hn, _⟩ := twig_step hA hi
  obtain ⟨j, r, hw⟩ := after_heights_of_isLayers hA hc hd hn
  have hp := profile_at_peel hd hw
  have hj : j < (A.cycle T u i).length := by rw [hp.length]; omega
  rw [heightSum_of_profile hp, Nat.mul_comm (T.height (T.origin d)),
    Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero,
    hp.minOn (Nat.succ_pos _), ENat.toNat_natCast]

/-- A career with an arbitrary initial profile remains within one layer of the career
with an initially level boundary when the perimeters and oriented updates agree. -/
theorem centeredMinimum_compare_level_profile {P L H : ℕ → ℕ} {E : ℕ → Event} {N : ℕ}
    (hP : ∀ i ≤ N, 0 < P i)
    (hstep : ∀ i < N, P (i + 1) = eventPerimeter (P i) (E i))
    (hL : ∀ i < N, L (i + 1) = profileStep (P i) (E i) (L i))
    (hH : ∀ i < N, H (i + 1) = profileStep (P i) (E i) (H i))
    (h₀ : L 0 = 0) {i : ℕ} (hi : i ≤ N) :
    H 0 / P 0 + L i / P i ≤ H i / P i ∧
      H i / P i ≤ H 0 / P 0 + L i / P i + 1 := by
  let h := H 0 / P 0
  let L' := fun k => L k + h * P k
  have hL' (k : ℕ) (hk : k < N) : L' (k + 1) = profileStep (P k) (E k) (L' k) := by
    change L (k + 1) + h * P (k + 1) = profileStep (P k) (E k) (L k + h * P k)
    rw [hL k hk, hstep k hk, profileStep_add_mul (hP k hk.le)]
  have hcompare : L' 0 ≤ H 0 ∧ H 0 ≤ L' 0 + P 0 := by
    have hdiv := Nat.mod_add_div (H 0) (P 0)
    have hrem := Nat.mod_lt (H 0) (hP 0 (Nat.zero_le _))
    rw [show L' 0 = P 0 * (H 0 / P 0) by simp [L', h, h₀, mul_comm]]
    omega
  obtain ⟨hlo, hhi⟩ := profile_career_compare (fun k hk => ⟨hP k hk.le, hstep k hk⟩)
    hL' hH hcompare i hi
  have hLow := Nat.div_le_div_right (c := P i) hlo
  have hHigh := Nat.div_le_div_right (c := P i) hhi
  have he : L' i / P i = L i / P i + h := Nat.add_mul_div_right _ _ (hP i hi)
  rw [he] at hLow
  rw [Nat.add_div_right _ (hP i hi), he] at hHigh
  change h + L i / P i ≤ H i / P i ∧ H i / P i ≤ h + L i / P i + 1
  rw [add_comm h (L i / P i)]
  exact ⟨hLow, hHigh⟩

/-- The selected twig and a fresh root use the same oriented updates above a
perimeter cutoff of two. -/
structure SharesOrientedCareer (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (U : Triangulation) : Prop where
  perimeter : ∀ i, (A.cycle T u i).length = (A.cycle U [] i).length
  step : ∀ i, 3 ≤ (A.cycle T u i).length → ∃ E : Event,
    let m := (A.cycle T u i).length
    (A.cycle T u (i + 1)).length = eventPerimeter m E ∧
      (heights (A.cycle T u (i + 1))).sum = profileStep m E (heights (A.cycle T u i)).sum ∧
      (heights (A.cycle U [] (i + 1))).sum = profileStep m E (heights (A.cycle U [] i)).sum

/-- The centered minimum of a twig differs from the height of a fresh root with the same
oriented career by at most one, up to the last living cycle reached above the cutoff. -/
theorem SharesOrientedCareer.centeredMinHeight_compare {A : PeelingAlgorithm}
    (hA : A.IsLayers) {T U : Triangulation} {u : Ulam}
    (h : SharesOrientedCareer A T u U) {N : ℕ}
    (hP : ∀ i < N, 3 ≤ (A.cycle T u i).length) (hN : A.cycle T u N ≠ []) :
    let M₀ := (minOn T.toRootedMap (A.cycle T u 0)).toNat
    let M := (minOn T.toRootedMap (A.cycle T u N)).toNat
    (A.minHeight U N).toNat + M₀ ≤ M ∧ M ≤ (A.minHeight U N).toNat + M₀ + 1 := by
  classical
  let P (i : ℕ) := (A.cycle T u i).length
  let L (i : ℕ) := (heights (A.cycle U [] i)).sum
  let H (i : ℕ) := (heights (A.cycle T u i)).sum
  let E (i : ℕ) := if hi : i < N then (h.step i (hP i hi)).choose else .close
  have he (i : ℕ) (hi : i < N) : P (i + 1) = eventPerimeter (P i) (E i) ∧
      H (i + 1) = profileStep (P i) (E i) (H i) ∧
      L (i + 1) = profileStep (P i) (E i) (L i) := by
    simpa only [E, dite_eq_left hi] using (h.step i (hP i hi)).choose_spec
  have hpos (i : ℕ) (hi : i ≤ N) : 0 < P i := by
    rcases hi.lt_or_eq with hi' | rfl
    · exact lt_of_lt_of_le (by norm_num) (hP i hi')
    · exact List.length_pos_iff.mpr hN
  have h₀ : L 0 = 0 := by
    change (heights U.boundary).sum = 0
    rw [heights, List.sum_eq_zero_iff]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact height_boundary U.perimeter_pos hd
  have hcomp := centeredMinimum_compare_level_profile hpos (fun i hi => (he i hi).1)
    (fun i hi => (he i hi).2.2) (fun i hi => (he i hi).2.1) h₀ (le_refl N)
  have hMeq (i : ℕ) (hi : i ≤ N) :
      H i / P i = (minOn T.toRootedMap (A.cycle T u i)).toNat :=
    twig_heightSum_div_perimeter hA (List.length_pos_iff.mp (hpos i hi))
  have hLeq : L N / P N = (A.minHeight U N).toNat := by
    change L N / (A.cycle T u N).length = _
    rw [h.perimeter]
    apply twig_heightSum_div_perimeter hA
    apply List.length_pos_iff.mp
    rw [← h.perimeter]
    exact hpos N le_rfl
  rw [hMeq 0 (Nat.zero_le _), hMeq N le_rfl, hLeq] at hcomp
  dsimp only
  rw [Nat.add_comm (A.minHeight U N).toNat (minOn T.toRootedMap (A.cycle T u 0)).toNat]
  exact hcomp

end PlanarMapsGrowthFragmentations.Corollary18Node
