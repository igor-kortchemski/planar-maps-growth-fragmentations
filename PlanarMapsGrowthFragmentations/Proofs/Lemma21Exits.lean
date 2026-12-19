/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import Mathlib.Data.Finset.Image

/-!
# Finite exits from a block of the Ulam tree
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.Lemma21Proof

private theorem mem_block_cons {j k : ℕ} {u : Ulam} :
    j :: u ∈ ulamBlock k ↔ u.length + 1 ≤ k ∧ j < k ∧ ∀ i ∈ u, i < k := by
  simp [ulamBlock, or_imp, forall_and]

private theorem block_suffix {v u : Ulam} {k : ℕ} (h : v <:+ u) (hu : u ∈ ulamBlock k) :
    v ∈ ulamBlock k :=
  ⟨h.sublist.length_le.trans hu.1, fun j hj => hu.2 j (h.sublist.subset hj)⟩

def words (b : ℕ) : ℕ → Finset Ulam
  | 0 => {[]}
  | d + 1 => insert [] ((Finset.range b).biUnion fun j => (words b d).image (List.cons j))

private theorem mem_words (b d : ℕ) (u : Ulam) :
    u ∈ words b d ↔ u.length ≤ d ∧ ∀ i ∈ u, i < b := by
  induction d generalizing u with
  | zero => cases u <;> simp [words]
  | succ d ih =>
    cases u with
    | nil => simp [words]
    | cons j u =>
      simp only [words, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨i, hi, v, hv, rfl, rfl⟩
        exact ⟨(ih _).1 hv |>.1, fun a ha =>
          (List.mem_cons.1 ha).elim (fun h => h ▸ hi) ((ih _).1 hv |>.2 a)⟩
      · intro ⟨hd, hb⟩
        exact ⟨j, hb j (by simp), u, (ih u).2 ⟨hd, fun i hi => hb i (by simp [hi])⟩,
          rfl, rfl⟩

/-- Finite presentation of the block of labels with bounded depth and child index. -/
def block (k : ℕ) : Finset Ulam := words k k

@[simp] theorem mem_block {k : ℕ} {u : Ulam} : u ∈ block k ↔ u ∈ ulamBlock k :=
  mem_words k k u

private theorem cycle_zero (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) :
    A.cycle T u 0 = ((A.twigStart T u).map Prod.snd).getD [] := by
  cases h : A.twigStart T u <;> simp [PeelingAlgorithm.cycle, PeelingAlgorithm.twigFrom, h]

/-- At height zero relative size is the birth perimeter. -/
theorem relativeSize_zero (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) :
    A.relativeSize T u 0 = (A.cycle T u 0).length := by
  have he : ∃ k, (0 : ℕ) ≤ T.cycleDist (A.cycle T u k) (A.cycle T u 0) := ⟨0, by simp⟩
  unfold PeelingAlgorithm.relativeSize PeelingAlgorithm.firstLength
  rw [dite_eq_left he]
  apply congrArg (fun k => (A.cycle T u k).length)
  apply Nat.eq_zero_of_le_zero
  exact @Nat.find_min' _ (fun _ => Classical.propDecidable _) he 0 (by simp)

/-- The initial cycle at the root is the boundary. -/
theorem root_birth (A : PeelingAlgorithm) (T : Triangulation) :
    (A.cycle T [] 0).length = T.perimeter := by
  rw [cycle_zero]
  simp [PeelingAlgorithm.twigStart, RootedMap.boundary]

private theorem child_birth_antitone (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) :
    Antitone fun j => (A.cycle T (j :: u) 0).length := by
  intro i j hij
  simp only [cycle_zero, PeelingAlgorithm.twigStart]
  cases h : A.twigStart T u with
  | none => simp
  | some x =>
    simp only [Option.bind_some]
    have hs : (A.daughters T x).Pairwise fun a b => b.2.length ≤ a.2.length := by
      unfold PeelingAlgorithm.daughters
      apply List.Pairwise.imp (fun h => of_decide_eq_true h)
      apply List.pairwise_mergeSort
      · simp only [decide_eq_true_eq]
        exact fun _ _ _ hab hbc => hbc.trans hab
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact fun _ _ => le_total _ _
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    by_cases hj : j < (A.daughters T x).length
    · have hi := hij.trans hj
      simpa only [getElem?_pos, hi, hj, Option.map_some, Option.getD_some] using
        List.Pairwise.rel_getElem_of_lt hi hj hs hij
    · simp [getElem?_neg, hj]

/-- Every good label outside a block has a good witness in the next block. -/
theorem exists_good_exit {A : PeelingAlgorithm} {ε : ℝ} {p k : ℕ} {T : Triangulation}
    {u : Ulam} (hu : u ∈ good A ε p T) (hout : u ∉ ulamBlock k) :
    ∃ v ∈ block (k + 1), v ∉ ulamBlock k ∧ v ∈ good A ε p T := by
  induction u with
  | nil => exact False.elim (hout (by simp [ulamBlock]))
  | cons j u ih =>
    have hgu : u ∈ good A ε p T := fun v hv => hu v (hv.trans (u.suffix_cons j))
    by_cases hb : u ∈ ulamBlock k
    · let i := min j k
      have hnext : i :: u ∈ ulamBlock (k + 1) :=
        mem_block_cons.2 ⟨by have := hb.1; omega, by dsimp [i]; omega,
          fun a ha => (hb.2 a ha).trans (Nat.lt_succ_self k)⟩
      refine ⟨i :: u, mem_block.2 hnext, ?_, ?_⟩
      · intro hv
        obtain ⟨hd, hi, hr⟩ := mem_block_cons.1 hv
        have hj : j < k := by dsimp [i] at hi; omega
        exact hout (mem_block_cons.2 ⟨hd, hj, hr⟩)
      · intro v hv
        rcases List.suffix_cons_iff.1 hv with rfl | hv
        · exact (hu _ List.suffix_rfl).trans_le
            (by exact_mod_cast child_birth_antitone A T u (min_le_left j k))
        · exact hgu _ hv
    · exact ih hgu hb

/-- All ancestors of a candidate exit belong to the same finite enlarged block. -/
theorem suffix_mem_block {v u : Ulam} {k : ℕ} (hv : v <:+ u) (hu : u ∈ block k) :
    v ∈ block k :=
  mem_block.2 (block_suffix hv (mem_block.1 hu))

end PlanarMapsGrowthFragmentations.Lemma21Proof
