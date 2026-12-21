# Formalization report

Lean 4 formalization of *Random planar maps & growth-fragmentations* by Jean Bertoin, Nicolas
Curien and Igor Kortchemski. Names are in the namespace `PlanarMapsGrowthFragmentations`.
Notation is that of the paper.

## Scope and versions

- **Paper formalized:** arXiv:1507.02265v2, whose PDF has SHA-256
  `8de2295f23878b152ed3ba46de50cc573cf7fee4579d0a6dfe3771ef12530ba5`. The published version, Ann.
  Probab. 46 (2018), no. 1, 207–260, doi:10.1214/17-AOP1183, has the same numbering.
- **In scope:** the 27 numbered results: Theorems 1 and 2; Propositions 3, 5, 6, 7, 9, 11, 12, 15,
  16 and 23; Lemmas 10, 13, 14, 17, 20, 21, 22, 24 and 25; Corollaries 4, 8, 18, 19, 26 and 27.
  The Lean kernel checks the proofs with [pinned dependencies](README.md#verify). Proposition 9
  uses the invariance principle proved in `self-similar-markov-chains`. This repository proves
  Lemma 3 and Corollaries 3 and 4 of Bertoin (2017) for the growth-fragmentation of the paper.
- **Added statements:** 20 companion statements. Some are facts that the paper uses without a
  number, such as the exact enumeration, the existence of the UIPT and of the processes, or results
  of Bertoin (2017) on the limit process. Others show that the hypotheses of the numbered results
  can be met.
- **Not formalized:** Conjecture 1, the remarks, and Section 5.4 (universality).

## Result correspondence

The statements are in `PlanarMapsGrowthFragmentations/Statements/`, in `Discrete`, `Limit`,
`Scaling` or `StageB`. Each is a proposition `Name : Prop`, and the theorem `name : Name`, with a
lowercase initial, is in `PlanarMapsGrowthFragmentations/Results/`. All 47 are proved. "Entry" says
which Challenge states the result: 1 for [PlanarMapsChallenge.lean](PlanarMapsChallenge.lean), 2 for
[PlanarMapsChallengeLimit.lean](PlanarMapsChallengeLimit.lean).

| Paper | Lean | File | Entry | Notes |
| --- | --- | --- | --- | --- |
| Theorem 1 | `theorem1` | `Scaling` | 1 | heights read at $\lfloor r\sqrt p\rfloor$ (F3); asserts that the limit is well defined (F4) |
| Theorem 2 | `theorem2` | `Discrete` | 1 | any peeling by layers at each cutoff level (F1) |
| Proposition 3 | `proposition3` | `Discrete` | 1 | both laws, $\mathbb P^{(p)}$ and $\mathbb P^{(p)}_\infty$ |
| Corollary 4 | `corollary4` | `Discrete` | 1 | |
| Proposition 5 | `proposition5` | `Discrete` | 1 | |
| Proposition 6 | `proposition6` | `Discrete` | 1 | |
| Proposition 7 | `proposition7` | `Discrete` | 1 | |
| Corollary 8 | `corollary8` | `Discrete` | 1 | "increasing" read as nondecreasing |
| Proposition 9 | `proposition9` | `Scaling` | 1 | for every Markov chain with the transitions $\mathbf b$ |
| Lemma 10 | `lemma10` | `Discrete` | 1 | corrected constant in (ii) (C1) |
| Proposition 11 | `proposition11` | `Discrete` | 1 | filtration $(\mathcal F_{\theta_r})$ (C2) |
| Proposition 12 | `proposition12` | `Scaling` | 1 | |
| Lemma 13 | `lemma13` | `Scaling` | 1 | jointly with Proposition 9 and the entrance time |
| Lemma 14 | `lemma14` | `Discrete` | 1 | F1 |
| Proposition 15 | `proposition15` | `Discrete` | 1 | F1 |
| Proposition 16 | `proposition16` | `Discrete` | 1 | maximum volume of a hole filling in units of $p^2$ (F1) |
| Lemma 17 | `lemma17` | `Scaling` | 1 | births marked (C3) |
| Corollary 18 | `corollary18` | `Scaling` | 1 | F3 |
| Corollary 19 | `corollary19` | `Scaling` | 1 | F3 |
| Lemma 20 | `lemma20` | `Limit` | 1 | |
| Lemma 21 | `lemma21` | `Scaling` | 1 | the inner limit exists, as printed |
| Lemma 22 | `lemma22` | `Scaling` | 1 | the inner limit exists, as printed |
| Proposition 23 | `proposition23` | `StageB` | 1 | uniform triangulations with $n\ge3$ vertices, in the monogon representation |
| Lemma 24 | `lemma24` | `StageB` | 1 | |
| Lemma 25 | `lemma25` | `StageB` | 1 | coupling as a law on pairs; for all large $p$, as the proof gives |
| Corollary 26 | `corollary26` | `StageB` | 1 | supremum over $p\ge1$ (C4) |
| Corollary 27 | `corollary27` | `Scaling` | 1 | and the extinction time is almost surely finite |

Added statements, proved:

| Lean | File | Entry | Statement |
| --- | --- | --- | --- |
| `enumeration` | `Discrete` | 1 | the exact number of triangulations of the $p$-gon with $n$ inner vertices |
| `partitionFunction` | `Discrete` | 1 | the formula for $Z(p)$, with convergence of the series |
| `boltzmannProbability` | `Discrete` | 1 | $\mathbb P^{(p)}$ is a probability measure |
| `uiptExists`, `uiptUnique` | `Discrete` | 1 | the UIPT of the $p$-gon exists and its law is unique |
| `fillingsAtStoppingTime` | `Discrete` | 1 | the fillings of the holes at a stopping time are independent Boltzmann triangulations |
| `locallyLargestChain` | `Discrete` | 1 | law of the perimeters of the locally largest cycles, with the daughters (C6) |
| `layersExist` | `Discrete` | 1 | a peeling by layers exists, at every cutoff level |
| `ballEqLayers` | `Discrete` | 1 | equation (27): $B_r(T)=\mathcal H_{\theta_r}(T)$ |
| `existsLargestCycleChain` | `Scaling` | 1 | a Markov chain as in Proposition 9 exists |
| `existsMarkedDriving` | `Scaling` | 1 | the discrete marked driving paths exist |
| `existsCellSystem` | `Limit` | 1 | independent copies of $\xi$, one per cell, exist |
| `cellRegularity` | `Limit` | 1 | almost surely, the conventions in the definition of a cell system are never used |
| `fixedTimeSummability` | `Limit` | 1 | the claim of Section 4.1: at a fixed time the sizes are $q$-summable for $q\in[2,3]$ |
| `finiteExtinction` | `Limit` | 1 | Corollary 3 of Bertoin (2017): the extinction time is almost surely finite |
| `psiDrift` | `Limit` | 2 | $\Psi'(0)=-8/3+(8/9)(17-6\pi)<0$ (C7) |
| `kappaFormula` | `Limit` | 2 | equation (33) for $\kappa$, and $\{q>0:\kappa(q)\le0\}=[2,3]$ |
| `xiCharacteristicFunction` | `Limit` | 2 | the Lévy–Khinchin formula for $\xi$ (C8) |
| `bertoinLemma3` | `Limit` | 2 | Lemma 3 of Bertoin (2017), for $2<q<3$ |
| `bertoinCorollary4` | `Limit` | 2 | Corollary 4 of Bertoin (2017), for $2<q<3$ |

## Corrections to the paper

Where a printed statement, a formula or a step it relies on is false, the Lean statements and
definitions use the corrected form:

1. **(C1) Lemma 10(ii), and the drift in the proof of Proposition 9.** The constant is
   $32(3\pi-7)/9$, not $8(3\pi-7)/9$.
   Finite sums agree: $-8.6212\,t$ at $p=32768$, against the limit $-8.6214\,t$.
2. **(C2) Proposition 11.** $(M_{\theta_r})$ is a martingale for the filtration
   $(\mathcal F_{\theta_r})_{r\ge0}$, not for $(\mathcal F_n)$.
3. **(C3) Lemma 17.** Births are marked. A daughter of perimeter 1 leaves the size of the mother
   unchanged, so it is not a negative jump.
4. **(C4) Corollary 26.** The supremum is over $p\ge1$, not over $n$: as printed, the event depends
   on $p$ and the estimate holds at a fixed $p$ only.
5. **(C5) Equation (18).** The printed transitions count the split of a cycle of odd perimeter into
   two equal parts twice, once with the wrong target, so that for every odd $p$ the transitions out of
   $p$ have total mass above 1 ($(4-\sqrt3)/2$ at $p=1$).
6. **(C6) The law of the locally largest cycle** (before (18)) holds only if the algorithm stops
   when no hole is left: an algorithm that peels once at $p=2$ and then stops is a counterexample.
7. **(C7) The drift of $\xi$.** $\Psi'(0)=-8/3+(8/9)(17-6\pi)\approx-4.311$; the paper prints
   $6\pi-18$ for $17-6\pi$.
8. **(C8) The compensator in $\Phi_0$** (proof of Proposition 9) is $-i\lambda x$, not $+i\lambda x$:
   otherwise the integral diverges.

Several proofs need repairs, and the formalization supplies them. They concern Propositions 15 and 16,
Lemma 17, Corollaries 18 and 19 and the identity before Corollary 19, equation (29), Lemmas 21, 22
and 25, and the deduction of Corollary 26. For Proposition 16, the bound uses the growth rate $27/2$
instead of $12\sqrt3$. The proof of Lemma 25 bounds the volume event and the perimeter event
separately, which does not bound their intersection. Corollary 26 does not follow from Lemmas 24 and
25 at vertices near the boundary, since a ball of the disk is contained in, and may be much smaller
than, the ball of the ambient map. Each of these statements is true, and each is proved here.

## Form of the statements

- **(F1)** Theorem 2, Lemma 14 and Propositions 15 and 16 hold for any peeling by layers at each
  cutoff level, frozen below that level. This contains the paper's single algorithm restricted to
  cycles of perimeter at least $c$.
- **(F2)** A map is a set of darts with an edge involution and a vertex rotation, finite or
  infinite, up to rooted isomorphism. Loops and multiple edges are allowed, as for type I
  triangulations, and the external face is a simple cycle. A peeling algorithm may use only what
  has been revealed. "Peeling by layers" is a property of an algorithm, and each statement holds for
  every algorithm that has it. When a split gives two cycles of equal perimeter, a fixed rule
  chooses the one that continues.
- **(F3)** Heights are integers. A process at real time $r$ is read at height $\lfloor r\sqrt p\rfloor$,
  as Proposition 12 does.
- **(F4)** Theorem 1 also asserts that its limit is well defined: almost surely, the cubes of the
  cell sizes are summable at all times. The limit is built from independent copies of $\xi$, one per
  cell. The results hold for every such family, on every probability space, and `existsCellSystem`
  shows that one exists.
- **(F5)** In Section 5, a ball is the set of vertices at graph distance at most $\lfloor r\rfloor$
  from its centre, which may be any vertex, boundary vertices included. Limits as $\delta\to0$ are
  taken from above. A uniform triangulation of the sphere with $n$ vertices is read as a triangulation
  of the monogon with $n-1$ inner vertices, which preserves distances. In Lemma 25 the coupling is a
  probability measure on pairs, and the $p$-gon fills a simple cycle of perimeter $p$ of the monogon.

## Proofs and their relation to the paper

The proofs follow the paper for Sections 2 to 4, with the repairs above. The following departures
are substantive.

- **Theorem 2** is proved without Section 5. A fifth-moment bound on the height of a Boltzmann
  triangulation, along the tree of cycles of the peeling, controls the triangulations cut away.
- **Proposition 9** uses the invariance principle for self-similar Markov chains of Bertoin and
  Kortchemski, from the dependency `self-similar-markov-chains`.
- **Results of Bertoin (2017)** on the growth-fragmentation $\mathbf X$, which the paper cites, are
  proved here for this process (`bertoinLemma3`, `bertoinCorollary4`, `finiteExtinction`).
- **Proposition 23** is proved without the Brownian map, by discrete estimates on the peeling. The
  main ingredients are a tail bound for small balls centred on the boundary of a Boltzmann
  triangulation, a re-rooting argument, and a multiscale amplification of first-moment bounds on the
  number of vertices with a small ball.
- **Lemma 24** follows from Proposition 23 by a uniform bound on the conditioned tail.
- **Lemma 25** is proved by successive conditional lower bounds. The exploration first reaches a hole
  of perimeter $Kp$, with probability at least $c\,p^{-3}$, then produces a side hole holding at least
  $p^2$ vertices, and the continuing cycle then hits perimeter exactly $p$. This avoids the total
  variation estimate and the facts on the UIPT that the paper cites.
- **Corollary 26** is proved directly, without Lemmas 24 and 25. Vertices on the boundary are handled
  by rotating the root and the boundary tail bound. Inner vertices are handled by an annulus bound
  that compares the exploration with the UIPT, or by the boundary bound after the exploration reaches
  the boundary. The multiscale amplification then concludes.

Dependencies:
- `random-trees-lean` gives the Skorokhod space, weak convergence, Lévy processes and the
  enumeration of triangulations with a simple boundary.
- `percolation-looptrees` gives the UIPT of the sphere and the one-hole peeling.
- `self-similar-markov-chains` gives the scaling limit used for Proposition 9.

None of them is imported by the Challenges.

## Verification

The [Challenges](#result-correspondence) restate the compared results and every definition they use,
importing only Mathlib. Their `sorry`s are deliberate, since a Challenge only states.
`PlanarMapsChallenge.lean` (entry 1, 42 results, 970 lines) also declares, with deliberate holes, two lemmas
that Lean generates automatically inside the definitions of the peeling filtration and of
Proposition 3: `PeelingAlgorithm.filtration._proof_2` and `Proposition3._proof_2`. They are listed in
[comparator.json](comparator.json), so that the comparison checks that their statements agree with
those of the development, where they are proved. `PlanarMapsChallengeLimit.lean` (entry 2, five results)
covers the facts on the limit process. They are split off because one Challenge holding both would
exceed the size limit of the Palomar registry.

The following checks ran on 20 December 2026 on commit `38023fa`. The statements and proofs are unchanged.

- **Local Comparator:** `scripts/local_compare.py`, run for each configuration. The declarations of
  [comparator.json](comparator.json) (44) and of [limit/comparator.json](limit/comparator.json) (5)
  match the Solution, together with every constant they reach, and use only the permitted axioms.
  The Solution replays in `leanchecker` and NanoDa.
- **Clean build:** in a fresh clone, with the commands of the [README](README.md#verify), the strict
  build of the library and of both Solutions and the build of both Challenges succeed.
- **Axioms:** the 47 results depend only on `propext`, `Classical.choice` and `Quot.sound`. There is
  no `sorry` outside the Challenges. The
  axioms were printed in the fresh clone.
- **Anchors:** every selected name has a declaration line of its own in its Challenge.
- **CI:** the [workflow](.github/workflows/lean_action_ci.yml) passed on
  [`38023fa`](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/runs/50559828199).
- **Palomar preflight:** the full mechanical preflight of Palomar's official verifier (pipeline
  `c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`), run by the maintainer, passed on `38023fa` for
  [entry 1](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/runs/50559842453) and [entry 2](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations/actions/runs/50559845397), with the kernel checkers con-ron and
  NanoDa. This is the submitter's check, distinct from Palomar's own verification of a submitted
  commit.
