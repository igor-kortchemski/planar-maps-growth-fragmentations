/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Ordered lists of filling events for Proposition 3
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting RootStep

/-- Each hole has a filling in its corresponding set. -/
def HasFillings (T : Triangulation) (holes : List (List T.Dart))
    (sets : List (Set Triangulation)) : Prop :=
  List.Forall₂ (fun c B => ∃ t ∈ B, T.IsFilling c t) holes sets

/-- Ordered replacement perimeters for a peel. -/
def replacementPerimeters (q : ℕ) : Event → List ℕ
  | .close => []
  | .grow => [q + 1]
  | .split j => [j + 1, q - j]

/-- Joint probability for an ordered family of independent fillings. -/
noncomputable def fillingProduct (qs : List ℕ) (Bs : List (Set Triangulation)) : ℝ≥0∞ :=
  (List.zipWith (fun q B => boltzmann q B) qs Bs).prod

/-- The probability multiplier belonging to a peeling event. -/
noncomputable def eventWeight (q : ℕ) : Event → ℝ
  | .close => bClose
  | .grow => bNew q
  | .split j => bSplit q j

/-- The event at boundary index `k` in a polygon and the restrictions on its new fillings. -/
def stepEvent (q k : ℕ) (E : Event) (Bs : List (Set Triangulation)) : Set Triangulation :=
  {t | t.perimeter = q ∧ ∃ d : t.Dart, t.boundary[k]? = some d ∧
    event d (after d t.boundary) = E ∧ HasFillings t ((start t.toRootedMap).peel d).holes Bs}

theorem fillingProduct_append {qs rs : List ℕ} {Bs Cs : List (Set Triangulation)}
    (h : qs.length = Bs.length) :
    fillingProduct (qs ++ rs) (Bs ++ Cs) = fillingProduct qs Bs * fillingProduct rs Cs := by
  induction qs generalizing Bs with
  | nil => cases Bs <;> simp_all [fillingProduct]
  | cons q qs ih =>
    cases Bs with
    | nil => simp at h
    | cons B Bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simpa [fillingProduct, mul_assoc] using congrArg (boltzmann q B * ·) (ih h)

theorem forall₂_append_iff {α β : Type*} {R : α → β → Prop}
    {l l' : List α} {m m' : List β} (h : l.length = m.length) :
    List.Forall₂ R (l ++ l') (m ++ m') ↔ List.Forall₂ R l m ∧ List.Forall₂ R l' m' := by
  constructor
  · intro h'
    have h₁ := List.forall₂_take l.length h'
    have h₂ := List.forall₂_drop l.length h'
    rw [List.take_left, h, List.take_left] at h₁
    rw [List.drop_left, h, List.drop_left] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact List.rel_append h₁ h₂

theorem hasFillings_map {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap)
    {holes : List (List T.Dart)} {Bs : List (Set Triangulation)}
    (h : HasFillings T holes Bs) : HasFillings U (holes.map (List.map e.darts)) Bs := by
  rw [HasFillings, List.forall₂_map_left_iff]
  exact h.imp fun _ _ ⟨t, ht, hfill⟩ => ⟨t, ht, map_filling e hfill⟩

theorem stepEvent_mono_iso {q k : ℕ} {E : Event} {Bs : List (Set Triangulation)}
    {T U : Triangulation} (hIso : T.Iso U) (h : T ∈ stepEvent q k E Bs) :
    U ∈ stepEvent q k E Bs := by
  obtain ⟨e⟩ := iso_mapIso hIso
  obtain ⟨hp, d, hd, he, hf⟩ := h
  have hh : ((start U.toRootedMap).peel (e.darts d)).holes =
      ((start T.toRootedMap).peel d).holes.map (List.map e.darts) :=
    map_peel_holes e (by simp [start, map_boundary e]) d
  have hEvent : event d (after d T.boundary) =
      event (e.darts d) (after (e.darts d) U.boundary) := by
    have hm := map_peelHole e d (after d T.boundary)
    rw [map_after e, map_boundary e] at hm
    apply (peelHole_perimeters_eq_iff
      (hlen := by rw [← map_boundary e, ← map_after e, List.length_map])).mp
    rw [← hm, List.map_map]
    simp [Function.comp_def]
  refine ⟨e.perimeter.symm.trans hp, e.darts d, ?_, hEvent.symm.trans he, ?_⟩
  · rw [← map_boundary e, List.getElem?_map, hd]
    rfl
  · rw [hh]
    exact hasFillings_map e hf

theorem holes_start_peel {T : Triangulation} {d : T.Dart} (hd : d ∈ T.boundary) :
    ((start T.toRootedMap).peel d).holes = peelHole d (after d T.boundary) := by
  simp [start, peel, hd]

theorem replacement_perimeters (T : RootedMap) {c : List T.Dart} {d : T.Dart}
    (hd : d ∈ c) (E : Event) (he : event d (after d c) = E) :
    (peelHole d (after d c)).map List.length = replacementPerimeters c.length E := by
  have hlen : (d :: after d c).length = c.length := by rw [cons_after hd, List.length_rotate]
  rw [peelHole_perimeters, he]
  cases E <;> simp only [replacementPerimeters] <;> rw [hlen]

private theorem filling_unique : RootStep.FillingUnique := fun _ _ _ _ => isFilling_iff_iso

/-- The one-step Boltzmann laws in ordered list form. -/
theorem boltzmann_stepEvent {q k : ℕ} {E : Event} {Bs : List (Set Triangulation)}
    (hk : k < q) (hE : match E with | .close => q = 2 | .grow => True | .split j => j < q)
    (hlen : (replacementPerimeters q E).length = Bs.length)
    (hB : ∀ B ∈ Bs, MeasurableSet B) :
    boltzmann q (stepEvent q k E Bs) =
      ENNReal.ofReal (eventWeight q E) * fillingProduct (replacementPerimeters q E) Bs := by
  cases E with
  | close =>
    have hnil : Bs = [] := List.length_eq_zero_iff.mp hlen.symm
    subst Bs
    have heq : stepEvent q k .close [] = closeEvent q k := by
      ext T
      refine and_congr_right (fun hp => exists_congr fun d => and_congr_right fun hd => ?_)
      refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
      have hm := List.mem_iff_getElem?.mpr ⟨k, hd⟩
      have h := replacement_perimeters T.toRootedMap hm .close he
      rw [holes_start_peel hm]
      simpa [replacementPerimeters, HasFillings] using h
    rw [heq, boltzmann_close q k hk, ite_eq_left hE]
    simp [fillingProduct, replacementPerimeters, eventWeight]
  | grow =>
    cases Bs with
    | nil => simp [replacementPerimeters] at hlen
    | cons B Bs =>
      have hnil : Bs = [] := by simpa [replacementPerimeters] using hlen.symm
      subst Bs
      have heq : stepEvent q k .grow [B] = growEvent q k B := by
        ext T
        constructor
        · rintro ⟨hp, d, hd, he, hf⟩
          rw [HasFillings, List.forall₂_cons_right_iff] at hf
          obtain ⟨c, l, ⟨t, ht, hf⟩, hl, hc⟩ := hf
          have hnil := List.forall₂_nil_right_iff.mp hl
          exact ⟨hp, t, ht, d, hd, he, c, by simpa [hnil] using hc, hf⟩
        · rintro ⟨hp, t, ht, d, hd, he, c, hc, hf⟩
          exact ⟨hp, d, hd, he, hc ▸ .cons ⟨t, ht, hf⟩ .nil⟩
      rw [heq, boltzmann_grow filling_unique hk (hB B (by simp))]
      simp [eventWeight, replacementPerimeters, fillingProduct]
  | split j =>
    match Bs with
    | [] => simp [replacementPerimeters] at hlen
    | [B] => simp [replacementPerimeters] at hlen
    | B :: B' :: Bs =>
      have hnil : Bs = [] := by simpa [replacementPerimeters] using hlen.symm
      subst Bs
      have heq : stepEvent q k (.split j) [B, B'] = splitEvent q k j B B' := by
        ext T
        constructor
        · rintro ⟨hp, d, hd, he, hf⟩
          rw [HasFillings, List.forall₂_cons_right_iff] at hf
          obtain ⟨c, l, ⟨s, hs, hf⟩, hl, hc⟩ := hf
          rw [List.forall₂_cons_right_iff] at hl
          obtain ⟨c', l', ⟨t, ht, hf'⟩, hl', rfl⟩ := hl
          have hnil := List.forall₂_nil_right_iff.mp hl'
          exact ⟨hp, s, hs, t, ht, d, hd, he, c, c', by simpa [hnil] using hc, hf, hf'⟩
        · rintro ⟨hp, s, hs, t, ht, d, hd, he, c, c', hc, hf, hf'⟩
          exact ⟨hp, d, hd, he, hc ▸ .cons ⟨s, hs, hf⟩ (.cons ⟨t, ht, hf'⟩ .nil)⟩
      rw [heq, boltzmann_split filling_unique hk hE (hB B (by simp)) (hB B' (by simp))]
      simp [eventWeight, replacementPerimeters, fillingProduct, mul_assoc]

end Proposition3Finite
end PlanarMapsGrowthFragmentations
