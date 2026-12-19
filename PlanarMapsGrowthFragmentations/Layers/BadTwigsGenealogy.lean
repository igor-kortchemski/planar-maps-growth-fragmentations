/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsWeights
public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import PlanarMapsGrowthFragmentations.Peeling.FillingBasic

/-!
# Good and bad left-twigs

The Ulam word `j :: u` is a daughter of `u`. Its suffixes are itself and the suffixes of its mother,
which gives the local form of the good-twig predicate used in Lemma B3.1.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs

/-- Goodness of a daughter is goodness of its mother together with the strict threshold inequality
for the daughter's own first cycle. -/
theorem good_cons_iff (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (j : ℕ) (u : List ℕ) : good A ε p T (j :: u) ↔
      ε * p < (A.cycle T (j :: u) 0).length ∧ good A ε p T u := by
  constructor
  · intro h
    refine ⟨h (j :: u) (by rfl), ?_⟩
    intro v hv
    exact h v (hv.trans (List.tail_suffix (j :: u)))
  · rintro ⟨hj, hu⟩ v hv
    obtain rfl | hv : v = j :: u ∨ v <:+ u := List.suffix_cons_iff.mp hv
    · exact hj
    · exact hu v hv

/-- Badness is inherited by every daughter of a bad twig. -/
theorem bad_of_bad_parent {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    {u : List ℕ} (hu : u ∉ good A ε p T) (j : ℕ) : j :: u ∉ good A ε p T := by
  intro h
  exact hu ((good_cons_iff A ε p T j u).mp h).2

/-- A bad daughter of a good mother is bad specifically because its birth perimeter does not exceed
`ε p`. -/
theorem birth_le_of_bad_of_good_parent {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ}
    {T : Triangulation} {j : ℕ} {u : List ℕ} (hu : u ∈ good A ε p T)
    (hbad : j :: u ∉ good A ε p T) :
    ((A.cycle T (j :: u) 0).length : ℝ) ≤ ε * p := by
  by_contra h
  exact hbad ((good_cons_iff A ε p T j u).mpr ⟨not_le.mp h, hu⟩)

/-- The weight assigned to a bad daughter of a good mother is at most its would-be good weight. -/
theorem uWeight_le_good_weight_of_bad_of_good_parent {A : PeelingAlgorithm}
    {ε : ℝ} {p : ℕ} {T : Triangulation} {j : ℕ} {u : List ℕ}
    (hs : 1 ≤ (A.cycle T (j :: u) 0).length)
    (hu : u ∈ good A ε p T) (hbad : j :: u ∉ good A ε p T) :
    uWeight (A.cycle T (j :: u) 0).length ≤
      ε * p * volumeWeight (A.cycle T (j :: u) 0).length := by
  exact uWeight_le_of_le hs (birth_le_of_bad_of_good_parent hu hbad)

/-- The root is good when `p ≥ 1` and `ε < 1`. -/
theorem good_root {A : PeelingAlgorithm} {p : ℕ} (hp : 1 ≤ p)
    {ε : ℝ} (hε : ε < 1) (T : Triangulation) (hTp : T.perimeter = p) :
    [] ∈ good A ε p T := by
  intro v hv
  have hvnil : v = [] := List.suffix_nil.mp hv
  subst v
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hεp : ε * (p : ℝ) < p := by nlinarith
  have hperim : (p : ℝ) ≤ T.boundary.length := by
    have hn : p ≤ T.boundary.length := by
      rw [PeelingD2.length_boundary, hTp]
    exact_mod_cast hn
  simpa only [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, Option.bind_some,
    PeelingAlgorithm.twigFrom, Option.map_some, Option.getD_some] using hεp.trans_le hperim

end BadTwigs
end PlanarMapsGrowthFragmentations
