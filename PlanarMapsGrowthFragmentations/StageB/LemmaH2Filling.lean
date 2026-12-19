/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem2Geometry
public import PlanarMapsGrowthFragmentations.StageB.Fillings
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Geometry
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2History

/-!
# The volume test in a finite side filling
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Finite

/-- A finite polygon whose volume exceeds the threshold and whose vertices are within the
specified distance of its boundary. -/
def largeFilling (p N h : ℕ) : Set Triangulation :=
  {V | Finite V.Dart ∧ V.perimeter = p ∧ N < V.innerVertices ∧
    ∀ x : V.Vertex, V.height x ≤ h}

/-- The bounded-height volume test on finite polygons is measurable. -/
theorem measurableSet_largeFilling (p N h : ℕ) : MeasurableSet (largeFilling p N h) := by
  apply measurable_finite_event p {V | N < V.innerVertices ∧ ∀ x : V.Vertex, V.height x ≤ h}
  intro V W hIso hV
  obtain ⟨e⟩ := Counting.iso_mapIso hIso
  refine ⟨e.innerVertices ▸ hV.1, ?_⟩
  intro x
  by_contra! hbad
  have hw : ∃ y : W.Vertex, ((h + 1 : ℕ) : ℝ) ≤ W.height y :=
    ⟨x, by exact_mod_cast hbad⟩
  obtain ⟨y, hy⟩ := T2b.height_event_iso _ (Triangulation.isoSetoid.iseqv.symm hIso) hw
  have hy' : h + 1 ≤ V.height y := by exact_mod_cast hy
  exact (not_le_of_gt (Nat.lt_succ_self h)) (hy'.trans (hV.2 y))

/-- After increasing the daughter scale by a fixed integer factor, the bounded-height filling
has more than `s ^ 4` vertices with uniformly positive Boltzmann probability. -/
theorem largeFilling_probability :
    ∃ L H : ℕ, 1 ≤ L ∧ 1 ≤ H ∧ ∃ c : ℝ, 0 < c ∧
      ∀ s p : ℕ, 1 ≤ s → (L * s) ^ 2 ≤ p → p ≤ 3 * (L * s) ^ 2 →
        ENNReal.ofReal c ≤ boltzmann p (largeFilling p (s ^ 4) (H * s)) := by
  obtain ⟨a, A, c, ha, hA, hc, hfill⟩ := StageB.Fillings.exists_large_boundedHeight_filling
  let L : ℕ := ⌈1 + a⁻¹⌉₊
  let H : ℕ := ⌈A * (L : ℝ)⌉₊
  have hL : 1 ≤ L := by
    apply Nat.ceil_pos.mpr
    positivity
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hH : 1 ≤ H := Nat.ceil_pos.mpr (by positivity)
  have hcL : 1 < a * (L : ℝ) ^ 4 := by
    have hl := Nat.le_ceil (1 + a⁻¹)
    have hpow : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
      simpa using
      pow_le_pow_right₀ hLR (show 1 ≤ 4 by decide)
    have hh := mul_le_mul_of_nonneg_left (hl.trans hpow) ha.le
    rw [mul_add, mul_one, mul_inv_cancel₀ ha.ne'] at hh
    linarith
  refine ⟨L, H, hL, hH, c, hc, fun s p hs hps hsp => ?_⟩
  refine (hfill (L * s) p (Nat.mul_pos hL hs) hps hsp).trans (measure_mono_ae ?_)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with V hV
  rintro ⟨hvol, hheight⟩
  refine ⟨hV.1, hV.2, ?_, ?_⟩
  · have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hh := mul_lt_mul_of_pos_right hcL (pow_pos hsR 4)
    push_cast at hvol
    rw [mul_pow, ← mul_assoc] at hvol
    exact_mod_cast (show (s : ℝ) ^ 4 < V.innerVertices by
      rw [one_mul] at hh
      exact hh.trans_le hvol)
  · intro x
    let : Finite V.Dart := hV.1
    let : Finite V.Vertex := Quotient.finite _
    have hi : BddAbove (range V.height) := (Set.finite_range V.height).bddAbove
    have hx : (V.height x : ℝ) ≤ ((⨆ y, V.height y : ℕ) : ℝ) := by
      exact_mod_cast le_ciSup hi x
    have hHS : A * ((L * s : ℕ) : ℝ) ≤ ((H * s : ℕ) : ℝ) := by
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact_mod_cast hx.trans (hheight.trans hHS)

/-- A successful daughter filling makes the ambient ball large when its boundary is already
within the prescribed radius. -/
theorem not_rootSmallBall_of_largeFilling {T V : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) (hf : T.IsFilling c V) {p r s h : ℕ}
    (hbound : ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r)
    (hV : V ∈ largeFilling p (s ^ 4) h) : T ∉ rootSmallBall (r + h) s :=
  fun hsmall => hV.2.2.1.not_ge ((filling_volume_le_root_ball hc hf hbound hV.2.2.2).trans hsmall)

/-- The successful filling test on an unmarked daughter multiplies the spine-history
probability by its Boltzmann success probability. -/
theorem policy_marked_largeFilling_mass {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n s h : ℕ) (j i : Fin (P.run T n).1.holes.length) (hij : i ≠ j)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    {c : ℝ} (hc : ENNReal.ofReal c ≤
      boltzmann (P.run T n).1.holes[i].length
        (largeFilling (P.run T n).1.holes[i].length (s ^ 4) h)) :
    U T.perimeter (policyMarkedEvent P T n j (fun _ => univ)) * ENNReal.ofReal c ≤
      U T.perimeter (policyMarkedEvent P T n j (fun k => if k = i.val then
        largeFilling (P.run T n).1.holes[i].length (s ^ 4) h else univ)) := by
  rw [policy_marked_side_mass P T n j i hij U hU _ (measurableSet_largeFilling _ _ _)]
  exact mul_le_mul_right hc _

/-- If the daughter boundary has already been reached within radius `r`, passing the
bounded-height filling test rules out the small ambient root ball of radius `r + h`. -/
theorem policy_marked_root_ball_success {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T : Triangulation) (n s r h : ℕ) (j i : Fin (P.run T n).1.holes.length) (hij : i ≠ j)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    {c : ℝ} (hc : ENNReal.ofReal c ≤
      boltzmann (P.run T n).1.holes[i].length
        (largeFilling (P.run T n).1.holes[i].length (s ^ 4) h))
    (hbound : ∀ V ∈ policyMarkedEvent P T n j (fun _ => univ), ∀ C : List V.Dart,
      (P.run V n).1.holes[i.val]? = some C →
        ∀ d ∈ C, V.graph.dist (V.origin V.root) (V.origin d) ≤ r) :
    let S := policyMarkedEvent P T n j (fun _ => univ)
    U T.perimeter S * ENNReal.ofReal c ≤ U T.perimeter (S ∩ (rootSmallBall (r + h) s)ᶜ) := by
  intro S
  refine (policy_marked_largeFilling_mass P T n s h j i hij U hU hc).trans (measure_mono ?_)
  intro V hV
  have hprefix : V ∈ S := by
    refine ⟨hV.1, fun l C hC => ?_⟩
    obtain ⟨F, _, hf, hmark⟩ := hV.2 l C hC
    exact ⟨F, mem_univ _, hf, hmark⟩
  have hsame := hprefix.1 n le_rfl
  have hi : i.val < (P.run V n).1.holes.length := (same_hole_count hsame) ▸ i.isLt
  let C := (P.run V n).1.holes[i.val]'hi
  have hC : (P.run V n).1.holes[i.val]? = some C := List.getElem?_eq_getElem hi
  obtain ⟨F, hF, hf, _⟩ := hV.2 i.val C hC
  have hreach := P.run_reachable V n
  obtain ⟨_, hR⟩ := reachableRegions V _ hreach
  have henc := hR.encloses (valid_of_reachable hreach).external (List.mem_of_getElem? hC)
  have htest : F ∈ largeFilling (P.run T n).1.holes[i].length (s ^ 4) h := by
    simpa only [ite_true] using hF
  exact ⟨hprefix, not_rootSmallBall_of_largeFilling henc hf (hbound V hprefix C hC) htest⟩

end LemmaH2
end PlanarMapsGrowthFragmentations
