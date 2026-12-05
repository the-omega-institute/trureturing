---
slug: krapivsky-plakhov-2025-spanning-cube-necessity
bibkey: krapivskyplakhov2025consensus
doi: null
url: https://arxiv.org/abs/2509.01024v3
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result
---

# Krapivsky–Plakhov spanning-cube necessity

## Problem

Krapivsky and Plakhov conjecture in §VII, p. 8 that a connected graph
on \(2^k\) vertices reaches consensus in finite time almost surely if it
contains a spanning \(k\)-cube and that finite consensus is never reached
for the other graphs. The standing general-position condition is equation
(3), p. 2. The registered target is the necessity clause at \(k=3\).
[arXiv v3](https://arxiv.org/pdf/2509.01024v3) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37337)

| Source clause | Lean counterpart |
| --- | --- |
| Connected simple graph on eight vertices | `SimpleGraph (Fin 8)` with `G.Connected` |
| No spanning three-dimensional cube | `¬ HasSpanningCube G`, excluding every vertex bijection that carries all cube edges into the graph |
| General position | `GeneralPosition x`, requiring both the vanishing integer sum and the vanishing real scalar product |
| Compromise by averaging the two old opinions | `average` on unordered edges, applied chronologically by `run` |
| Equal-rate edge choices | `edgeLaw`, the uniform distribution on the graph's unordered edge subtype, and the independent product `tapeLaw` |
| Impossibility of finite-time consensus | `claim` states the implied probability-zero assertion. Its literal Lean negation is `result`. |

## Motivation

The conjecture proposes that the cube is necessary for arbitrarily initialized
finite-time averaging under equal-rate edge selection. An exact eight-vertex
example tests that necessity without changing the update rule.

## Gap

The version-pinned statement is the arXiv v3 necessity clause. The preregistration
records the literature and duplicate checks, including prior work on the
arbitrary matching and on spanning-cube sufficiency.

## Route

Resolve the graph on the registered labels and compare its edge set with the
cube. Verify the finite averaging word on every real state, construct a
general-position state, and analyze occurrences of the word in the iid tape.

## Falsifier

On vertices 0 through 7 take the two four-cycles 0–1–2–3–0 and
4–5–6–7–4 and the matching 04, 15, 27, 36. This is the existing Wagner
graph `EightVertexQutritBound.W` with label map \((0,4,5,1,7,3,2,6)\).
The graph is connected and has twelve edges. A spanning three-cube also
has twelve edges and is bipartite, while the cycle 0–1–2–7–4–0 excludes
a bipartition of the witness.

The chronological word is
\[
(01,23,12,30,\ 45,67,56,74,\ 04,15,27,36).
\]
It sends every real state to its arithmetic mean at all vertices. The two
squares reach their respective means after four internal updates each.
The four disjoint matching edges then take the mean of the two means.
Shi, Li, Mikael Johansson and Karl H. Johansson describe this use of
arbitrary final matchings in §2.4, pp. 8–9.
[Finite-time Convergent Gossiping](https://arxiv.org/html/1206.0992v6#S2.SS4)

An independent uniform edge tape gives the word probability \(12^{-12}\)
in each disjoint block of twelve. The second Borel–Cantelli lemma shows
that almost surely some block equals the word. The end of that block
gives a single finite consensus time for every real initial state on
the tape. Powers \(t^i\) of the base-two Liouville number give an actual
equation (3) witness since transcendence forbids any nonzero integer
polynomial from vanishing at \(t\).

## Evidence

The proof reuses `EdgeExpansion.cubeGraph` and
`EightVertexQutritBound.W`. The scoped Lean check verifies the exact
edge set, cube exclusion, averaging identity, general-position witness,
iid law and almost-sure conclusion. The result's axiom closure is
`propext`, `Classical.choice` and `Quot.sound`.

The live construction in `result` includes the twelve-edge all-state
averaging identity and a positive-probability occurrence on a noncube
graph. The utility header designates `result` for the refutation exemption.
The supporting proof lemmas are private.

## Triage

- **Proved (Lean).** The eight-vertex necessity clause has a counterexample.
  The two equal-sized squares are averaged internally, so every vertex in
  a square carries its square's mean. At that point each cross-edge of
  any perfect matching between the squares performs the same arithmetic
  operation and uses disjoint endpoints. The arbitrary matching of Shi
  et al. produces the global mean while allowing a five-cycle, which
  excludes a spanning cube. A prescribed word occurs almost surely
  under the specified iid law.
- **Proved in the cited literature.** The spanning-cube sufficiency
  survives: the cube can be split recursively into two lower-dimensional
  cubes with a matching between them, and additional edges still allow
  every edge of the successful word to be sampled with positive
  probability. Krapivsky and Plakhov's complete-graph theorem also survives:
  consensus occurs almost surely for powers of two, and in general
  position no finite word yields consensus for other vertex counts
  (pp. 2–3, 7–8). Their dyadic-coefficient obstruction to non-power-of-two
  counts applies to arbitrary graphs. The source's four-vertex
  characterization and leaf obstruction are compatible with this
  eight-vertex witness. These literature statements are outside the
  present Lean result.
- **Open.** The full classification of connected graphs on powers of two
  admitting finite-time consensus remains a separate problem. A recursive
  decomposition into equal-size subgraphs each admitting exact averaging,
  joined by an arbitrary perfect matching, is a sufficient construction
  suggested by the mechanism and the prior literature. Its necessity
  and a complete eight-vertex classification are unproved here. The
  classification direction in §VII must therefore be revised to allow
  cube-free witnesses. Questions on perturbed or weighted compromise and
  consensus-time distributions lie outside the refuted clause.

## ASSUMED-UNVERIFIED

The journal full text was outside the verified source scope. The literature
screen does not establish priority beyond its inspected sources.
