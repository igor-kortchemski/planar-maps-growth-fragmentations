/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrialArc
public import PlanarMapsGrowthFragmentations.StageB.LemmaFStopping

/-!
# Comparing finite contours with the ideal interval before a jump crosses the inactive gap
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open PeelingD2 StatefulPeeling

/-- Translate an ideal high/low flag to an active contour label. -/
def activeLabel : Bool → Label
  | false => .low
  | true => .high

/-- The inactive gap between the endpoints of the active arc. -/
abbrev inactiveGap (g : ℕ) := List.replicate g Label.inactive

/-- A list of ideal flags encodes a finite cyclic arc separated by an inactive gap. -/
def EncodesInterval (labels : List Label) (flags : List Bool) : Prop :=
  ∃ g, labels ~r flags.map activeLabel ++ inactiveGap g

/-- The ordered finite peeling event corresponding to the oriented ideal step.
The two split indices differ as long as the continuing child is strictly larger. -/
def finiteIntervalEvent (p : ℕ) : OrientedJump → Event
  | .grow => .grow
  | .left k => .split (p - 1 - k)
  | .right k => .split k

private theorem enc_rotate (l r : List Bool) (g : ℕ) :
    r.map activeLabel ++ inactiveGap g ++ l.map activeLabel ~r
      (l ++ r).map activeLabel ++ inactiveGap g := by
  simpa only [List.map_append, List.append_assoc] using
    (List.isRotated_append (l := r.map activeLabel ++ inactiveGap g) (l' := l.map activeLabel))

private theorem low_mem_encoding (l : List Bool) (g : ℕ) :
    Label.low ∈ l.map activeLabel ++ inactiveGap g ↔ false ∈ l := by
  simp only [List.mem_append, List.mem_map, List.mem_replicate]
  constructor
  · intro h
    rcases h with ⟨e, he, ht⟩ | ⟨_, he⟩
    · cases e <;> simp_all [activeLabel]
    · cases he
  · intro h
    exact Or.inl ⟨false, h, rfl⟩

/-- Finishing a layer preserves the arc encoding and updates its flags. -/
theorem finish_encoding {s : IntervalState} {l : List Bool}
    (h : EncodesInterval s.labels l) : EncodesInterval (finishLayer s).labels (idealFinish l) := by
  obtain ⟨g, hg⟩ := h
  have he := hg.mem_iff.trans (low_mem_encoding l g)
  by_cases hl : false ∈ l
  · rw [finishLayer, ite_eq_left (he.mpr hl), idealFinish, ite_eq_left hl]
    exact ⟨g, hg⟩
  · rw [finishLayer, ite_eq_right (fun hs => hl (he.mp hs)), idealFinish, ite_eq_right hl]
    refine ⟨g, ?_⟩
    let f (z : Label) := if z = .high then Label.low else z
    have hh := hg.map f
    rw [List.map_append, List.map_replicate] at hh
    change s.labels.map f ~r (l.map (fun _ => false)).map activeLabel ++ inactiveGap g
    simp only [List.map_map] at hh ⊢
    convert hh using 2
    · apply List.map_congr_left
      intro b _
      cases b <;> rfl
    · rfl

/-- The ideal layer increment before promoting the high flags. -/
def layerIncrement (raw : List Bool) : ℕ := if false ∈ raw then 0 else 1

private def FinishedEncoding (depth : ℕ) (s : IntervalState) (raw : List Bool) : Prop :=
  EncodesInterval s.labels (idealFinish raw) ∧ s.depth = depth + layerIncrement raw

private theorem finish_encoding_depth {s : IntervalState} {l : List Bool}
    (h : EncodesInterval s.labels l) : FinishedEncoding s.depth (finishLayer s) l := by
  refine ⟨finish_encoding h, ?_⟩
  obtain ⟨g, hg⟩ := h
  have he := hg.mem_iff.trans (low_mem_encoding l g)
  by_cases hl : false ∈ l
  · rw [finishLayer, ite_eq_left (he.mpr hl), layerIncrement, ite_eq_left hl, add_zero]
  · rw [finishLayer, ite_eq_right (fun hs => hl (he.mp hs)), layerIncrement, ite_eq_right hl]

private theorem retain_nonempty_encoding {l : List Bool} (hl : l ≠ []) {a : List Label}
    (h : EncodesInterval a l) (i : ℕ) : retainOrActivate a i = a := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hl
  have hm : activeLabel b ∈ a :=
    hg.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem hb))
  have ha : a.any Label.active = true := List.any_eq_true.mpr ⟨_, hm, by cases b <;> rfl⟩
  simp [retainOrActivate, ha]

private theorem rotated_input {s : IntervalState} {j : ℕ} {l r : List Bool}
    {b : Bool} {g : ℕ}
    (h : s.labels.rotate j =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel)) :
    s.labels.length = l.length + 1 + r.length + g := by
  have he := congrArg List.length h
  simp only [List.length_rotate, List.length_cons, List.length_append, List.length_map,
    List.length_replicate] at he
  omega

private theorem drop_left_count {α : Type*} (l r : List α) (b : α) :
    (l ++ b :: r).drop (l.length + 1) = r := by
  simp [List.drop_append]

private theorem take_left_count {α : Type*} (l r : List α) (b : α) :
    (l ++ b :: r).take (l.length + 1) = l ++ [b] := by
  simp [List.take_append]

private theorem finiteInterval_grow_depth {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel)) :
    FinishedEncoding s.depth (s.advance pos (finiteIntervalEvent s.labels.length .grow))
      (idealRetain (idealRaw (l ++ b :: r) l.length .grow)) := by
  have hraw : idealRaw (l ++ b :: r) l.length .grow = l ++ b :: true :: r := by
    simp only [idealRaw, take_left_count, drop_left_count, List.append_assoc, List.cons_append,
      List.nil_append]
  have hret : idealRetain (idealRaw (l ++ b :: r) l.length .grow) = l ++ b :: true :: r := by
    rw [hraw]
    simp [idealRetain]
  unfold IntervalState.advance finiteIntervalEvent
  rw [h, hret]
  apply finish_encoding_depth
  refine ⟨g, ?_⟩
  simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    activeLabel] using (enc_rotate l (b :: true :: r) g)

/-- At the normalized peeled edge, growth commutes with the finite-cycle encoding
of the ideal arc. The active prefix `l` lies before the peeled edge. -/
theorem finiteInterval_grow {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel)) :
    EncodesInterval (s.advance pos (finiteIntervalEvent s.labels.length .grow)).labels
      (idealStep (l ++ b :: r) l.length .grow) :=
  (finiteInterval_grow_depth h).1

private theorem finiteInterval_right_depth {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g k : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel))
    (hgap : k < g) (hlarge : 2 * k + 1 < s.labels.length) :
    FinishedEncoding s.depth (s.advance pos (finiteIntervalEvent s.labels.length (.right k)))
      (idealRetain (idealRaw (l ++ b :: r) l.length (.right k))) := by
  let t := r.map activeLabel ++ inactiveGap g ++ l.map activeLabel
  have hlen := rotated_input h
  have hlt : k < (t.drop k).length := by
    simp [t]
    omega
  have hdrop : t.drop k =
      (r.drop k).map activeLabel ++ inactiveGap (g - (k - r.length)) ++ l.map activeLabel := by
    simp only [t, List.append_assoc]
    rw [List.drop_append, List.length_map, List.drop_append,
      List.length_replicate, List.drop_replicate, List.map_drop]
    have hz : k - r.length - g = 0 := by omega
    simp [hz]
  have hraw : idealRaw (l ++ b :: r) l.length (.right k) = l ++ b :: r.drop k := by
    simp only [idealRaw, take_left_count, List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.drop_drop, drop_left_count]
  have hret : idealRetain (idealRaw (l ++ b :: r) l.length (.right k)) = l ++ b :: r.drop k := by
    rw [hraw]
    simp [idealRetain]
  unfold IntervalState.advance finiteIntervalEvent
  rw [h, hret]
  let first := finishLayer { s with
    labels := retainOrActivate ((t.drop k).headD (activeLabel b) :: t.take k) 0 }
  let second := finishLayer { s with
    hole := s.hole + 1
    labels := retainOrActivate (activeLabel b :: t.drop k) 1 }
  change FinishedEncoding s.depth (if (t.drop k).length ≤ k then first else second)
    (l ++ b :: r.drop k)
  rw [ite_eq_right (not_le_of_gt hlt)]
  let raw := activeLabel b :: t.drop k
  have henc : EncodesInterval raw (l ++ b :: r.drop k) := by
    refine ⟨g - (k - r.length), ?_⟩
    change activeLabel b :: t.drop k ~r _
    rw [hdrop]
    simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using
      enc_rotate l (b :: r.drop k) (g - (k - r.length))
  dsimp only [second]
  rw [retain_nonempty_encoding (by simp) henc]
  exact finish_encoding_depth henc

/-- The ordered left split retains the original hole index when the largest child is strict. -/
theorem advance_left_shape {s : IntervalState} {pos : Position}
    {head : Label} {t : List Label} {k : ℕ}
    (h : s.labels.rotate pos.2 = head :: t) (hlarge : 2 * k + 1 < s.labels.length) :
    s.advance pos (finiteIntervalEvent s.labels.length (.left k)) =
      finishLayer { s with
        labels := retainOrActivate ((t.drop (t.length - k)).headD head ::
          t.take (t.length - k)) 0 } := by
  have hl := congrArg List.length h
  simp only [List.length_rotate, List.length_cons] at hl
  have he : s.labels.length - 1 - k = t.length - k := by omega
  have hk : (t.drop (t.length - k)).length ≤ t.length - k := by
    simp only [List.length_drop]
    omega
  unfold IntervalState.advance finiteIntervalEvent
  rw [h]
  dsimp only
  rw [he, ite_eq_left hk]

/-- A rightward jump smaller than the inactive gap agrees with interval deletion on
the line. A strict size inequality selects the right child as the continuing hole. -/
theorem finiteInterval_right {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g k : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel))
    (hgap : k < g) (hlarge : 2 * k + 1 < s.labels.length) :
    EncodesInterval (s.advance pos (finiteIntervalEvent s.labels.length (.right k))).labels
      (idealStep (l ++ b :: r) l.length (.right k)) :=
  (finiteInterval_right_depth h hgap hlarge).1

private theorem finiteInterval_left_depth {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g k : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel))
    (hgap : k < g) (hlarge : 2 * k + 1 < s.labels.length) :
    FinishedEncoding s.depth (s.advance pos (finiteIntervalEvent s.labels.length (.left k)))
      (idealRetain (idealRaw (l ++ b :: r) l.length (.left k))) := by
  let t := r.map activeLabel ++ inactiveGap g ++ l.map activeLabel
  rw [advance_left_shape h hlarge]
  apply finish_encoding_depth
  by_cases hk0 : k = 0
  · subst k
    simp only [Nat.sub_zero, List.drop_length, List.headD_nil, List.take_length,
      idealRaw, take_left_count, drop_left_count]
    have henc : EncodesInterval (activeLabel b :: t) (l ++ b :: r) := by
      exact ⟨g, by
        simpa only [t, List.map_append, List.map_cons, List.cons_append, List.append_assoc]
          using enc_rotate l (b :: r) g⟩
    rw [show l ++ [b] ++ r = l ++ b :: r by simp]
    change EncodesInterval (retainOrActivate (activeLabel b :: t) 0) (idealRetain (l ++ b :: r))
    rw [retain_nonempty_encoding (by simp) henc, idealRetain, ite_eq_right (by simp)]
    exact henc
  · by_cases hk : k ≤ l.length
    · let u := l.take (l.length - k)
      obtain ⟨a, v, hv⟩ : ∃ a v, l.drop (l.length - k) = a :: v := by
        cases hh : l.drop (l.length - k) with
        | nil =>
          have hd := congrArg List.length hh
          simp only [List.length_drop, List.length_nil] at hd
          omega
        | cons a v => exact ⟨a, v, rfl⟩
      have hl : l = u ++ a :: v := by
        rw [← hv, List.take_append_drop]
      have hu : u.length = l.length - k := by simp [u]
      let p := r.map activeLabel ++ inactiveGap g ++ u.map activeLabel
      have htp : t = p ++ (a :: v).map activeLabel := by
        dsimp only [t, p]
        rw [hl, List.map_append]
        simp only [List.append_assoc]
      have hlp : t.length - k = p.length := by
        simp only [t, p, List.length_append, List.length_map, List.length_replicate, hu]
        omega
      have hraw : idealRaw (l ++ b :: r) l.length (.left k) = u ++ a :: r := by
        simp only [idealRaw, drop_left_count]
        have he : l.length + 1 - k = u.length + 1 := by omega
        rw [he, hl, List.append_assoc]
        have hh : (u ++ a :: (v ++ b :: r)).take (u.length + 1) = u ++ [a] :=
          take_left_count u (v ++ b :: r) a
        change (u ++ a :: (v ++ b :: r)).take (u.length + 1) ++ r = _
        rw [hh, List.append_assoc]
        rfl
      change EncodesInterval (retainOrActivate ((t.drop (t.length - k)).headD (activeLabel b) ::
        t.take (t.length - k)) 0) (idealRetain (idealRaw (l ++ b :: r) l.length (.left k)))
      rw [hraw, idealRetain, ite_eq_right (by simp), hlp, htp,
        List.drop_append_length, List.take_append_length]
      have henc : EncodesInterval (activeLabel a :: p) (u ++ a :: r) := by
        exact ⟨g, by
          simpa only [p, List.map_append, List.map_cons, List.cons_append, List.append_assoc]
            using enc_rotate u (a :: r) g⟩
      have he : ((a :: v).map activeLabel).headD (activeLabel b) = activeLabel a := rfl
      rw [he, retain_nonempty_encoding (by simp) henc]
      exact henc
    · let g' := g - (k - l.length)
      let p := r.map activeLabel ++ inactiveGap g'
      have htp : t = p ++ inactiveGap (g - g') ++ l.map activeLabel := by
        have hg : g' + (g - g') = g := by dsimp [g']; omega
        have hgap' : inactiveGap g' ++ inactiveGap (g - g') = inactiveGap g := by
          change List.replicate g' Label.inactive ++ List.replicate (g - g') Label.inactive =
            List.replicate g Label.inactive
          rw [← List.replicate_add, hg]
        dsimp only [t, p]
        rw [← hgap']
        simp only [List.append_assoc]
      have hlp : t.length - k = p.length := by
        simp only [t, p, List.length_append, List.length_map, List.length_replicate, g']
        omega
      have hhead : (inactiveGap (g - g') ++ l.map activeLabel).headD (activeLabel b) =
          Label.inactive := by
        have he : 0 < g - g' := by dsimp [g']; omega
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
        rw [hu]
        rfl
      have hraw : idealRaw (l ++ b :: r) l.length (.left k) = r := by
        simp only [idealRaw, drop_left_count, show l.length + 1 - k = 0 by omega,
          List.take_zero, List.nil_append]
      change EncodesInterval (retainOrActivate ((t.drop (t.length - k)).headD (activeLabel b) ::
        t.take (t.length - k)) 0) (idealRetain (idealRaw (l ++ b :: r) l.length (.left k)))
      rw [hraw, hlp, htp, List.append_assoc, List.drop_append_length,
        List.take_append_length, hhead]
      by_cases hr : r = []
      · subst r
        simp only [p, List.map_nil, List.nil_append, idealRetain, ite_true]
        have hno : (Label.inactive :: inactiveGap g').any Label.active = false := by
          apply List.any_eq_false.mpr
          intro z hz
          have he : z = Label.inactive := by
            rcases List.mem_cons.mp hz with he | he
            · exact he
            · exact List.eq_of_mem_replicate he
          subst z
          decide
        rw [retainOrActivate, ite_eq_right (by rw [hno]; decide), List.set_cons_zero]
        exact ⟨g', List.IsRotated.refl _⟩
      · rw [idealRetain, ite_eq_right hr]
        have henc : EncodesInterval (Label.inactive :: p) r := by
          refine ⟨g' + 1, ?_⟩
          change [Label.inactive] ++ p ~r _
          have hh : p ++ [Label.inactive] = r.map activeLabel ++ inactiveGap (g' + 1) := by
            dsimp only [p, inactiveGap]
            rw [List.replicate_succ', List.append_assoc]
          rw [← hh]
          exact List.isRotated_append
        rw [retain_nonempty_encoding hr henc]
        exact henc


/-- A leftward jump with strict largest-child choice agrees with ideal deletion
as long as it cannot cross the inactive gap. This includes loss of the whole
old active arc, when the fallback activates the third vertex. -/
theorem finiteInterval_left {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g k : ℕ}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel))
    (hgap : k < g) (hlarge : 2 * k + 1 < s.labels.length) :
    EncodesInterval (s.advance pos (finiteIntervalEvent s.labels.length (.left k))).labels
      (idealStep (l ++ b :: r) l.length (.left k)) :=
  (finiteInterval_left_depth h hgap hlarge).1

/-- At the normalized peeled edge, an ideal step reproduces both the new flags
and the increment of the finite contour's layer clock. -/
theorem finiteInterval_step_depth {s : IntervalState} {pos : Position} {l r : List Bool}
    {b : Bool} {g : ℕ} {e : OrientedJump}
    (h : s.labels.rotate pos.2 =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel))
    (hsize : e = .grow ∨ e.loss < g ∧ 2 * e.loss + 1 < s.labels.length) :
    let next := s.advance pos (finiteIntervalEvent s.labels.length e)
    EncodesInterval next.labels (idealStep (l ++ b :: r) l.length e) ∧
      next.depth = s.depth + layerIncrement (idealRetain (idealRaw (l ++ b :: r) l.length e)) := by
  cases e with
  | grow => exact finiteInterval_grow_depth h
  | left k =>
    obtain ⟨hk, hp⟩ := hsize.resolve_left (by simp)
    exact finiteInterval_left_depth h hk hp
  | right k =>
    obtain ⟨hk, hp⟩ := hsize.resolve_left (by simp)
    exact finiteInterval_right_depth h hk hp

/-- A choice of the outgoing edge of a specified active vertex is available in any
encoding of the ideal flags. The chosen index is in the finite cyclic contour. -/
theorem EncodesInterval.outgoing {labels : List Label} {l r : List Bool} {b : Bool}
    (h : EncodesInterval labels (l ++ b :: r)) :
    ∃ j < labels.length, ∃ g, labels.rotate j =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel) := by
  obtain ⟨g, t, ht⟩ := h
  have hp : 0 < labels.length := by
    have hh := congrArg List.length ht
    simp only [List.length_rotate, List.length_append, List.length_map, List.length_replicate,
      List.length_cons] at hh
    omega
  refine ⟨(t + l.length) % labels.length, Nat.mod_lt _ hp, g, ?_⟩
  rw [List.rotate_mod, ← List.rotate_rotate, ht, List.map_append, List.append_assoc,
    ← (show (l.map activeLabel).length = l.length from List.length_map activeLabel),
    List.rotate_append_length_eq]
  rfl

private theorem retain_length (labels : List Label) (j : ℕ) :
    (retainOrActivate labels j).length = labels.length := by
  unfold retainOrActivate
  split <;> simp

/-- A strict largest-child step has precisely the ideal perimeter increment. -/
theorem finiteInterval_length {s : IntervalState} {pos : Position} {a : Label}
    {t : List Label} {e : OrientedJump}
    (h : s.labels.rotate pos.2 = a :: t)
    (hlarge : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    ((s.advance pos (finiteIntervalEvent s.labels.length e)).labels.length : ℤ) =
      (s.labels.length : ℤ) + jumpIncrement e := by
  have hl := congrArg List.length h
  simp only [List.length_rotate, List.length_cons] at hl
  cases e with
  | grow =>
    unfold IntervalState.advance finiteIntervalEvent
    rw [h]
    simp [(finishLayer_counts _).1, jumpIncrement, hl]
  | left k =>
    have hk : 2 * k + 1 < s.labels.length := hlarge.resolve_left (by simp)
    rw [advance_left_shape h hk, (finishLayer_counts _).1, retain_length]
    simp only [List.length_cons, List.length_take, jumpIncrement]
    omega
  | right k =>
    have hk : 2 * k + 1 < s.labels.length := hlarge.resolve_left (by simp)
    have hlt : k < (t.drop k).length := by simp only [List.length_drop]; omega
    unfold IntervalState.advance finiteIntervalEvent
    rw [h]
    dsimp only
    rw [ite_eq_right (not_le_of_gt hlt), (finishLayer_counts _).1, retain_length]
    simp only [List.length_cons, List.length_drop, jumpIncrement]
    omega

/-- On the active arc, any specified ideal edge and oriented jump with adequate
inactive gap and strict largest-child margin can be lifted to a finite step. -/
theorem finiteInterval_step {s : IntervalState} {l r : List Bool} {b : Bool}
    {e : OrientedJump} (h : EncodesInterval s.labels (l ++ b :: r))
    (hmargin : e = .grow ∨
      (l ++ b :: r).length + e.loss < s.labels.length ∧ 2 * e.loss + 1 < s.labels.length) :
    ∃ j < s.labels.length, (∃ g, s.labels.rotate j =
      activeLabel b :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel)) ∧
      let s' := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
      EncodesInterval s'.labels (idealStep (l ++ b :: r) l.length e) ∧
        (s'.labels.length : ℤ) = (s.labels.length : ℤ) + jumpIncrement e := by
  obtain ⟨j, hj, g, hg⟩ := h.outgoing
  have hl : s.labels.length = l.length + 1 + r.length + g := rotated_input hg
  refine ⟨j, hj, ⟨g, hg⟩, ?_, ?_⟩
  · cases e with
    | grow => exact finiteInterval_grow hg
    | left k =>
      obtain ⟨hgap, hlarge⟩ := hmargin.resolve_left (by simp)
      have hk : k < g := by
        simp only [List.length_append, List.length_cons, OrientedJump.loss] at hgap
        omega
      exact finiteInterval_left hg hk hlarge
    | right k =>
      obtain ⟨hgap, hlarge⟩ := hmargin.resolve_left (by simp)
      have hk : k < g := by
        simp only [List.length_append, List.length_cons, OrientedJump.loss] at hgap
        omega
      exact finiteInterval_right hg hk hlarge
  · exact finiteInterval_length (pos := (s.hole, j)) hg (hmargin.imp_right And.right)

/-- A controlled ideal trace specifies an outgoing edge at every step and keeps
each split below both the inactive-gap and largest-child thresholds. -/
def ControlledIntervalTrace : List Bool → ℤ → List (ℕ × OrientedJump) → Prop
  | _, _, [] => True
  | flags, p, (j, e) :: trace =>
    j < flags.length ∧
      (e = .grow ∨ (flags.length : ℤ) + (e.loss : ℤ) < p ∧ 2 * (e.loss : ℤ) + 1 < p) ∧
      ControlledIntervalTrace (idealStep flags j e) (p + jumpIncrement e) trace

/-- Two replays agree when each finite transition uses the encoded oriented event
and reproduces both the ideal flags and the next perimeter. -/
def MatchesIntervalTrace :
    IntervalState → List Bool → List (ℕ × OrientedJump) → List ℕ → Prop
  | _, _, [], [] => True
  | s, flags, (j, e) :: trace, k :: edges =>
    k < s.labels.length ∧
      (∃ b g, flags[j]? = some b ∧ s.labels.rotate k =
        activeLabel b :: ((flags.drop (j + 1)).map activeLabel ++ inactiveGap g ++
          (flags.take j).map activeLabel)) ∧
      let s' := s.advance (s.hole, k) (finiteIntervalEvent s.labels.length e)
      EncodesInterval s'.labels (idealStep flags j e) ∧
        (s'.labels.length : ℤ) = (s.labels.length : ℤ) + jumpIncrement e ∧
        MatchesIntervalTrace s' (idealStep flags j e) trace edges
  | _, _, _, _ => False

/-- The finite contour can replay a controlled ideal trace with the same labels
(up to cyclic rotation and the inactive gap) and perimeter increments at every step. -/
theorem finiteInterval_trace {s : IntervalState} {flags : List Bool}
    {trace : List (ℕ × OrientedJump)} (henc : EncodesInterval s.labels flags)
    (h : ControlledIntervalTrace flags s.labels.length trace) :
    ∃ edges, MatchesIntervalTrace s flags trace edges := by
  induction trace generalizing s flags with
  | nil => exact ⟨[], trivial⟩
  | cons step trace ih =>
    obtain ⟨j, e⟩ := step
    obtain ⟨hj, hm, ht⟩ := h
    let l := flags.take j
    let b := flags[j]
    let r := flags.drop (j + 1)
    have hflags : flags = l ++ b :: r := by
      have hh := List.take_append_drop j flags
      rw [List.drop_eq_getElem_cons hj] at hh
      exact hh.symm
    have hjl : l.length = j := by simp [l, Nat.min_eq_left hj.le]
    have hmargin : e = .grow ∨
        (l ++ b :: r).length + e.loss < s.labels.length ∧
          2 * e.loss + 1 < s.labels.length := by
      rw [← hflags]
      rcases hm with he | ⟨ha, hb⟩
      · exact Or.inl he
      · exact Or.inr ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
    obtain ⟨k, hk, ⟨g, hg⟩, hnext, hp⟩ := finiteInterval_step (hflags ▸ henc) hmargin
    rw [← hflags, hjl] at hnext
    let s' := s.advance (s.hole, k) (finiteIntervalEvent s.labels.length e)
    have hh : ControlledIntervalTrace (idealStep flags j e) s'.labels.length trace := by
      change ControlledIntervalTrace _ _ _ at ht
      rwa [show (s'.labels.length : ℤ) = _ from hp]
    obtain ⟨edges, he⟩ := ih hnext hh
    exact ⟨k :: edges, hk, ⟨b, g, List.getElem?_eq_getElem hj, hg⟩, hnext, hp, he⟩

/-- The active lengths before each peel and all perimeter positions obey the
deterministic cutoffs for phase one. -/
def BoundedIntervalTrace (B : ℕ) (M p₀ : ℤ) :
    List Bool → ℤ → List (ℕ × OrientedJump) → Prop
  | _, p, [] => |p - p₀| ≤ M
  | flags, p, (j, e) :: trace =>
    |p - p₀| ≤ M ∧ flags.length ≤ B ∧ j < flags.length ∧
      BoundedIntervalTrace B M p₀ (idealStep flags j e) (p + jumpIncrement e) trace

private theorem BoundedIntervalTrace.position {B : ℕ} {M p₀ p : ℤ}
    {flags : List Bool} {trace : List (ℕ × OrientedJump)}
    (h : BoundedIntervalTrace B M p₀ flags p trace) : |p - p₀| ≤ M := by
  cases trace with
  | nil => exact h
  | cons a t => obtain ⟨j, e⟩ := a; exact h.1

/-- Bounded displacement and bounded active length keep each phase-one jump
away from the wrap-around and largest-child thresholds. -/
theorem BoundedIntervalTrace.controlled {B : ℕ} {M p₀ p : ℤ}
    {flags : List Bool} {trace : List (ℕ × OrientedJump)}
    (h : BoundedIntervalTrace B M p₀ flags p trace)
    (hlarge : (B : ℤ) + 5 * M + 1 < p₀) :
    ControlledIntervalTrace flags p trace := by
  induction trace generalizing flags p with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨j, e⟩ := a
    obtain ⟨hpos, hB, hj, ht⟩ := h
    have hn := ht.position
    have hp₁ := (abs_le.mp hpos).1
    have hp₂ := (abs_le.mp hpos).2
    have hnext := (abs_le.mp hn).1
    have hM : 0 ≤ M := (abs_nonneg _).trans hpos
    have ha : (flags.length : ℤ) ≤ B := by exact_mod_cast hB
    refine ⟨hj, ?_, ih ht⟩
    cases e with
    | grow => exact Or.inl rfl
    | left k =>
      simp only [jumpIncrement, OrientedJump.loss] at hnext ⊢
      exact Or.inr ⟨by omega, by omega⟩
    | right k =>
      simp only [jumpIncrement, OrientedJump.loss] at hnext ⊢
      exact Or.inr ⟨by omega, by omega⟩

/-- A feasible long-perimeter phase-one trace lifts to finite contours. -/
theorem finiteInterval_bounded_trace {s : IntervalState} {flags : List Bool}
    {trace : List (ℕ × OrientedJump)} {B : ℕ} {M : ℤ}
    (henc : EncodesInterval s.labels flags)
    (h : BoundedIntervalTrace B M s.labels.length flags s.labels.length trace)
    (hlarge : (B : ℤ) + 5 * M + 1 < s.labels.length) :
    ∃ edges, MatchesIntervalTrace s flags trace edges :=
  finiteInterval_trace henc (h.controlled hlarge)

private theorem finish_inactive (s : IntervalState) :
    (finishLayer s).labels.count .inactive = s.labels.count .inactive := by
  unfold finishLayer
  split
  · rfl
  · change (s.labels.map (fun x => if x = .high then Label.low else x)).count .inactive = _
    induction s.labels with
    | nil => rfl
    | cons a t ih => cases a <;> simp [ih]

private theorem retain_inactive (a : List Label) (j : ℕ) :
    (retainOrActivate a j).count .inactive ≤ a.count .inactive := by
  unfold retainOrActivate
  split
  · exact le_rfl
  · by_cases h : j < a.length
    · rw [List.count_set h]
      change _ - _ + 0 ≤ _
      omega
    · rw [List.set_eq_of_length_le (Nat.le_of_not_gt h)]

private theorem head_take_inactive (a : Label) (t : List Label) (i : ℕ) :
    ((t.drop i).headD a :: t.take i).count .inactive ≤ (a :: t).count .inactive := by
  cases h : t.drop i with
  | nil => exact ((List.take_sublist i t).cons_cons a).count_le _
  | cons b r =>
    have hh := congrArg (List.count Label.inactive) (List.take_append_drop i t)
    rw [h] at hh
    simp only [List.count_append, List.count_cons, List.headD_cons] at hh ⊢
    omega

/-- Even when the active arc wraps around the whole finite cycle, the number of
inactive labels cannot increase at an oriented locally largest peel. -/
theorem finiteCycle_inactive_count {s : IntervalState} {pos : Position} {a : Label}
    {t : List Label} {e : OrientedJump}
    (h : s.labels.rotate pos.2 = a :: t)
    (hlarge : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    (s.advance pos (finiteIntervalEvent s.labels.length e)).labels.count .inactive ≤
      s.labels.count .inactive := by
  have hc := (List.rotate_perm s.labels pos.2).count_eq Label.inactive
  rw [h] at hc
  rw [← hc]
  have hl := congrArg List.length h
  simp only [List.length_rotate, List.length_cons] at hl
  cases e with
  | grow =>
    unfold IntervalState.advance finiteIntervalEvent
    rw [h, finish_inactive]
    cases a <;> simp
  | left k =>
    have hk : 2 * k + 1 < s.labels.length := hlarge.resolve_left (by simp)
    rw [advance_left_shape h hk, finish_inactive]
    exact (retain_inactive _ _).trans (head_take_inactive _ _ _)
  | right k =>
    have hk : 2 * k + 1 < s.labels.length := hlarge.resolve_left (by simp)
    have hlt : k < (t.drop k).length := by simp only [List.length_drop]; omega
    unfold IntervalState.advance finiteIntervalEvent
    rw [h]
    dsimp only
    rw [ite_eq_right (not_le_of_gt hlt), finish_inactive]
    exact (retain_inactive _ _).trans (((List.drop_sublist k t).cons_cons a).count_le _)

/-- If the active arc has at least four squared scales besides the peeled origin,
one orientation works for every size in the target jump window. The forward
window includes the third vertex of the split triangle. -/
theorem phaseTwo_cycle_orientation {l r : List Bool} {g s : ℕ}
    (h : 4 * s ^ 2 ≤ l.length + r.length) :
    (∀ k < 2 * s ^ 2, ∀ z ∈ (r.map activeLabel ++ inactiveGap g ++
      l.map activeLabel).take (k + 1), z.active = true) ∨
    (∀ k < 2 * s ^ 2, ∀ z ∈ (r.map activeLabel ++ inactiveGap g ++
      l.map activeLabel).reverse.take k, z.active = true) := by
  have ha (a : List Bool) (z : Label) (hz : z ∈ a.map activeLabel) :
      z.active = true := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    cases b <;> decide
  have hsize : 2 * (2 * s ^ 2) ≤ (l.map activeLabel).length + (r.map activeLabel).length := by
    simpa only [List.length_map, ← Nat.mul_assoc] using h
  rcases active_window_either_side (fun z : Label => z.active = true)
      (l.map activeLabel) (inactiveGap g) (r.map activeLabel) hsize (ha l) (ha r) with hr | hl
  · exact Or.inl fun k hk z hz => hr z ((List.take_sublist_take_left (by omega)).subset hz)
  · exact Or.inr fun k hk z hz => hl z ((List.take_sublist_take_left hk.le).subset hz)

/-- The active count is the length of the ideal arc. -/
theorem EncodesInterval.active_count {labels : List Label} {flags : List Bool}
    (h : EncodesInterval labels flags) : labels.countP Label.active = flags.length := by
  obtain ⟨g, hg⟩ := h
  rw [hg.perm.countP_eq, List.countP_append, List.countP_map, List.countP_replicate]
  have hh : Label.active ∘ activeLabel = fun _ => true := by
    funext b
    cases b <;> rfl
  simp [hh, Label.active]

/-- At the actual low-origin peel chosen on the finite cycle, the orientation
selects a well-defined offset in the encoded ideal arc. -/
theorem EncodesInterval.at_low {labels : List Label} {flags : List Bool} {j : ℕ}
    (h : EncodesInterval labels flags) (hj : labels[j]? = some .low) :
    ∃ (l r : List Bool) (g : ℕ), flags = l ++ false :: r ∧
      labels.rotate j =
        Label.low :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel) := by
  obtain ⟨g, hrot⟩ := h
  let w := flags.map activeLabel ++ inactiveGap g
  have hw : w ~r labels.rotate j := hrot.symm.trans (List.IsRotated.forall labels j).symm
  obtain ⟨k, hk⟩ := hw
  have hlen : w.length = labels.length := hrot.perm.length_eq.symm
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  let i := k % w.length
  have hi : i < w.length := Nat.mod_lt _ (by omega)
  have he : w.rotate i = labels.rotate j := by rw [List.rotate_mod, hk]
  have hlo : w[i]? = some .low := by
    rw [← List.head?_rotate hi, he, List.head?_rotate hj', hj]
  have hif : i < flags.length := by
    by_contra hn
    have hh : (flags.map activeLabel).length ≤ i := by simp; omega
    change (flags.map activeLabel ++ inactiveGap g)[i]? = some .low at hlo
    rw [List.getElem?_append_right hh, List.getElem?_replicate] at hlo
    split at hlo <;> contradiction
  have hb : flags[i] = false := by
    change (flags.map activeLabel ++ inactiveGap g)[i]? = some .low at hlo
    rw [List.getElem?_append_left (by simpa using hif), List.getElem?_map,
      List.getElem?_eq_getElem hif, Option.map_some, Option.some_inj] at hlo
    cases hf : flags[i] <;> simp [hf, activeLabel] at hlo ⊢
  let l := flags.take i
  let r := flags.drop (i + 1)
  have hflag : flags = l ++ false :: r := by
    have h := List.take_append_drop i flags
    rw [List.drop_eq_getElem_cons hif, hb] at h
    exact h.symm
  refine ⟨l, r, g, hflag, ?_⟩
  have hil : (l.map activeLabel).length = i := by simp [l, Nat.min_eq_left hif.le]
  rw [← he, show w = l.map activeLabel ++ ((false :: r).map activeLabel ++ inactiveGap g) by
    dsimp [w]; rw [hflag]; simp only [List.map_append, List.append_assoc], ← hil,
    List.rotate_append_length_eq]
  rfl

/-- A singleton activation at an in-range contour index encodes the initial ideal arc. -/
theorem singleton_encoding {p i : ℕ} (hi : i < p) :
    EncodesInterval ((inactiveGap p).set i Label.low) [false] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [List.take_replicate, List.length_replicate, Nat.min_eq_left hi.le,
    List.drop_replicate, ite_eq_left hi]
  refine ⟨p - 1, ?_⟩
  have hlen : p - (i + 1) + i = p - 1 := by omega
  have h := List.isRotated_append (l := inactiveGap i)
    (l' := Label.low :: inactiveGap (p - (i + 1)))
  simpa only [List.cons_append, ← List.replicate_add, hlen, List.map_cons,
    List.map_nil, List.nil_append, activeLabel] using h

end LemmaF
end PlanarMapsGrowthFragmentations
