# Random planar maps & growth-fragmentations

[![CI](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: a strict build, the two Challenges, and the
axioms of the 47 theorems. On 20 December 2026, the full preflight of
[Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations, passed on commit
`38023fa` for both entries: [main](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/runs/50559842453) and [limit process](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/runs/50559845397).
The statements and proofs are unchanged since that commit. Details are in the
[report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of *Random planar maps & growth-fragmentations* by Jean
Bertoin, Nicolas Curien and Igor Kortchemski, *Annals of Probability* 46 (2018), no. 1, 207–260,
[doi:10.1214/17-AOP1183](https://doi.org/10.1214/17-AOP1183)
([arXiv:1507.02265v2](https://arxiv.org/abs/1507.02265v2)). **All 27 numbered results of the paper
are stated in Lean and proved, together with 20 companion statements. Four printed statements are
corrected ([below](#main-results)).**

The Lean kernel checks all 47 proofs with [pinned dependencies](#verify). Proposition 9 uses the
invariance principle proved in [self-similar-markov-chains](https://github.com/igor-kortchemski/self-similar-markov-chains/tree/c9b713cd69849bb387cb3d0ffbec9bbb42d782de).
This repository proves Lemma 3 and Corollaries 3 and 4 of Bertoin (2017) for the growth-fragmentation
of the paper. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenges.

Links: [statements](PlanarMapsChallenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

Explore a Boltzmann triangulation $T^{(p)}$ of the $p$-gon by peeling. Cut it at a given height from
its boundary, and record the perimeters of the cycles that separate the unexplored parts. Rescaled by
$p$, with the height rescaled by $\sqrt p$, these perimeters converge to a self-similar
growth-fragmentation $\mathbf X$ of index $-1/2$, driven by an explicit Lévy process $\xi$
(Theorem 1). Cutting away the parts enclosed by small cycles moves few vertices far, on the scale $\sqrt p$
(Theorem 2). The height of $T^{(p)}$, divided by $\sqrt p$, converges to a multiple of the
extinction time of $\mathbf X$ (Corollary 27).

Names are in the namespace `PlanarMapsGrowthFragmentations`. The statements are in
[Statements](PlanarMapsGrowthFragmentations/Statements) and the theorems in
[Results](PlanarMapsGrowthFragmentations/Results).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean) | the rescaled perimeters of the cycles at heights $\lfloor r\sqrt p\rfloor$ converge in law, for the $J_1$ topology on $\ell^3_\downarrow$, to $\mathbf X(3r/(2\sqrt\pi))$ |
| Theorem 2 | [`theorem2`](PlanarMapsGrowthFragmentations/Statements/Discrete.lean) | for every $\delta>0$, the probability that $T$ and its cut at perimeter $\varepsilon p$ are at Hausdorff distance at least $\delta\sqrt p$ tends to 0 as $\varepsilon\to0$, uniformly in $p$ |
| Propositions 3, 5–7 | [`proposition3`](PlanarMapsGrowthFragmentations/Statements/Discrete.lean), … | law of the peeling exploration; the volume and cycle martingales |
| Proposition 9, Lemma 13 | [`proposition9`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean), [`lemma13`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean) | scaling limit of the locally largest cycle and, jointly, of its height up to the entrance time below $\varepsilon p$ |
| Proposition 12 | [`proposition12`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean) | the same, at heights |
| Proposition 15 | [`proposition15`](PlanarMapsGrowthFragmentations/Statements/Discrete.lean) | the sum of the cubed perimeters of the lost cycles, divided by $p^3$ and maximized over heights, tends to zero in probability as $\varepsilon\to0$, uniformly in $p\ge1$ |
| Proposition 16 | [`proposition16`](PlanarMapsGrowthFragmentations/Statements/Discrete.lean) | the largest number of inner vertices in a hole filling of the cut, divided by $p^2$, tends to zero in probability as $\varepsilon\to0$, uniformly in $p\ge1$ |
| Corollaries 18, 19 | [`corollary18`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean), [`corollary19`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean) | joint convergence of the cells and of their birth heights |
| Proposition 23, Lemma 24 | [`proposition23`](PlanarMapsGrowthFragmentations/Statements/StageB.lean), [`lemma24`](PlanarMapsGrowthFragmentations/Statements/StageB.lean) | Proposition 23 for uniform triangulations with $n$ vertices, Lemma 24 for Boltzmann monogons with at least $n$ inner vertices: the probability of a ball of radius $\varepsilon n^{1/4}$ with at most $\delta n$ vertices tends to 0 as $\delta\to0$, uniformly in $n$ |
| Lemma 25 | [`lemma25`](PlanarMapsGrowthFragmentations/Statements/StageB.lean) | coupling of a large monogon with a Boltzmann $p$-gon that fills one of its cycles |
| Corollary 26 | [`corollary26`](PlanarMapsGrowthFragmentations/Statements/StageB.lean) | the probability of a ball of radius $\varepsilon\sqrt p$ with at most $\delta p^2$ vertices in $T^{(p)}$ tends to 0 as $\delta\to0$, uniformly in $p\ge1$ |
| Corollary 27 | [`corollary27`](PlanarMapsGrowthFragmentations/Statements/Scaling.lean) | $\mathrm{Height}(T^{(p)})/\sqrt p$ converges in law to a multiple of the extinction time of $\mathbf X$ |

The other numbered results are Corollaries 4 and 8, Lemmas 10, 14, 17 and 20–22, and Proposition 11.
The companion statements cover the exact enumeration, the existence of the UIPT and of the
processes, and facts on the limit process, among them results of Bertoin (2017) that the paper cites.
The [report](FORMALIZATION_REPORT.md#result-correspondence) lists all 47 theorems.

**Corrections.** Four printed statements are corrected: the constant of Lemma 10(ii), the filtration
of Proposition 11, the births of Lemma 17, and the supremum of Corollary 26. So are equation (18),
the hypothesis behind the law of the locally largest cycle, and the value of $\Psi'(0)$. Several
proofs need repairs. In particular, Corollary 26 does not follow from Lemmas 24 and 25 near the
boundary, and is proved here directly. See [Corrections to the
paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

**Proof routes.** Theorem 2 is proved by a fifth-moment bound on the height, without Section 5. Proposition 23
is proved by discrete estimates on the peeling, without the Brownian map. Lemma 25 and
Corollary 26 have new proofs. The report [describes them](FORMALIZATION_REPORT.md#proofs-and-their-relation-to-the-paper).

**Compared statements.** Two files restate the results with Mathlib alone, including every
definition they use. [PlanarMapsChallenge.lean](PlanarMapsChallenge.lean) states the 27 numbered results and 15
companion statements. [PlanarMapsChallengeLimit.lean](PlanarMapsChallengeLimit.lean) states five facts on the limit
process. A local version of the check of Lean's Comparator has verified that the theorems proved here are exactly
these.

Not formalized: Conjecture 1, the remarks, and Section 5.4 (universality).

## Where to start

- [PlanarMapsChallenge.lean](PlanarMapsChallenge.lean) and [PlanarMapsChallengeLimit.lean](PlanarMapsChallengeLimit.lean): the statements
  with all their definitions, importing only Mathlib. Their `sorry`s are deliberate, since these
  files only state; [PlanarMapsSolution.lean](PlanarMapsSolution.lean) and [PlanarMapsSolutionLimit.lean](PlanarMapsSolutionLimit.lean)
  export the proved declarations for the comparison.
- [Defs/](PlanarMapsGrowthFragmentations/Defs): maps, triangulations with holes, the peeling, cell
  systems and the Skorokhod space.
- [Statements/](PlanarMapsGrowthFragmentations/Statements): the 47 statements, in four files.
- [Results/](PlanarMapsGrowthFragmentations/Results): one theorem per statement, and
  [Proofs/](PlanarMapsGrowthFragmentations/Proofs) and
  [StageB/](PlanarMapsGrowthFragmentations/StageB): the proofs. Each file begins with a short
  description.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`). It also pins three public repositories:
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0`,
[percolation-looptrees](https://github.com/igor-kortchemski/percolation-looptrees) and
[self-similar-markov-chains](https://github.com/igor-kortchemski/self-similar-markov-chains). All
pins are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/planar-maps-growth-fragmentations.git
cd planar-maps-growth-fragmentations
lake exe cache get
lake build --wfail PlanarMapsGrowthFragmentations PlanarMapsSolution PlanarMapsSolutionLimit
lake build PlanarMapsChallenge PlanarMapsChallengeLimit
```

Do not run `lake update`. In VS Code, open the cloned folder itself. The full build has about 5,300
jobs.

To compare a Challenge with its Solution, run
`python3 -I scripts/local_compare.py ../compare-out` from the clone, adding
`--config limit/comparator.json` for the second entry. The output folder must lie outside the clone
and be new or empty. The script checks three things:
- the declarations of the configuration match, with every constant they reach;
- they use only the permitted axioms;
- the Solution replays in two kernel checkers shipped with Lean, `leanchecker` and NanoDa.

It runs without the sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of the
47 theorems; it does not run the comparison.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, a
coauthor of the paper. They used Claude (Anthropic), GPT (OpenAI) and Kimi (Moonshot AI) models, and
Gemini (Google) for one review. The statements were drafted and audited against the paper by
independent agents of several model families. Readers who had not seen the paper read them back,
and Igor Kortchemski approved them before the proofs began. The statements did not change after
that. The kernel checked every proof, and independent agents audited the main ones. No human
line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/issues) or
a pull request, keeping the pinned versions and the statements unchanged.
