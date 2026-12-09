---
slug: wei-yang-2024-associated-mersenne-hamiltonian-cycle
bibkey: wei2024associatedmersenne
doi: 10.48550/arXiv.2407.08237
url: https://arxiv.org/abs/2407.08237v1
triage: theorem
motivation_gids:
  - D5/S1/Words/AssociatedMersenne/SingleRunDegrees.singleRun_degree
---

# Wei–Yang Question 6.1 (Hamiltonian-cycle clause)

## Problem

Which associated Mersenne graphs $\mathcal{M}_n$ contain a Hamiltonian cycle
(a spanning simple cycle), for $n\ge 0$? This is the Hamiltonian-cycle clause of
Wei and Yang’s Question 6.1 and includes $\mathcal{M}_0$ as specified in #42114.

For context, the full source question reads as follows. [arXiv:2407.08237v1, §6, p. 17](https://arxiv.org/pdf/2407.08237v1#page=17)

> Which Associated Mersenne graphs $\mathcal{M}_n$ are Hamiltonian or have a Hamiltonian path?

The second clause asks which $\mathcal{M}_n$ have a Hamiltonian path.
That classification remains outside the scope of this result.

A vertex is a labelled circular binary word of length $n$ in which every run of
$r$ ones is followed by at least $r+1$ zeros. The all-zero word is included.
Edges join words at Hamming distance one. Wei and Yang specify the empty word
as the only vertex of $\mathcal{M}_0$, which therefore has no edges. A simple
cycle has length at least three. [arXiv:2407.08237v1, §1, pp. 3–4](https://arxiv.org/pdf/2407.08237v1#page=3)

## Motivation

The one-run degree formula identifies a family of degree-two vertices whose
neighbors can be specified by their labelled positions. The target and literature
scope are registered in [#42114](https://github.com/the-omega-institute/trureturing/issues/42114).

## Gap

The one-run degree formula counts neighbors. The obstruction requires their
identities, distinctness of the two run families, and closure of their union
under the successor in any proposed spanning cyclic order.

The preregistration records no resolution of the cycle clause in the inspected
arXiv version, bounded repository issue and PR searches, or citing titles in
OpenAlex W4410910170. [OpenAlex](https://openalex.org/W4410910170)

## Route

The vertex carrier is the subtype of Boolean functions on `Fin n` satisfying
`CircularWords.Admissible`. The condition requires a zero for positive $n$ and
checks that the first $r+1$ positions of the zero gap following each run of $r$
ones are zero. The $r=0$ case restates the known zero at the marked position.
Graph adjacency is exactly one Boolean flip. Each flip changes
its chosen coordinate and preserves all others. Conversely, at a unique
differing coordinate, the two Boolean values are complements.

At $n=0$, there is exactly one Boolean function on the empty coordinate type,
and it is admissible. An edge would require a coordinate in `Fin 0`. Every
closed walk is therefore the length-zero walk, which fails `IsCycle`.

For $n\ge5$, put $r=\lfloor(n-1)/2\rfloor$ and index the words by
$i\in\mathbb{Z}/n\mathbb{Z}$. Write $L_i$ for the length-$r$ run starting at
$i$ and $S_i$ for the length-$(r-1)$ run starting there, with zeros elsewhere.
Both families are admissible. Each word has a unique positive run start.
Thus the members are distinct within each family, and their different run
lengths distinguish the two families. Since $2r<n\le2r+2$ and $r\ge2$,
`SingleRunDegrees.singleRun_degree` gives degree two for $L_i$. Deleting its
last and first ones gives $S_i$ and $S_{i+1}$, respectively.

The forced edges form the simple cycle with order
$S_0,L_0,S_1,L_1,\ldots,S_{n-1},L_{n-1},S_0$. At $L_i$ both incident edges
must appear in every proposed spanning cyclic order. At $S_i$ the forced
edges from $L_{i-1}$ and $L_i$ exhaust its two cycle neighbors. The vertex
set of this cycle is therefore closed under the successor of any proposed
spanning cyclic order. The all-zero word lies outside the set, whereas
iterating the successor from a cycle vertex in a spanning cyclic order
visits every vertex.

For $n=1,2$, the zero word has degree zero. For $n=3,4$, a singleton has
degree one. Either degree rules out the two distinct cycle neighbors required
at every vertex.

## Falsifier

A spanning simple cycle at any word length, a mismatch between the paper's
graph and the formal model, or a prior resolution inside the preregistered
literature scope would invalidate the corresponding publication claim.

## Evidence

The publication source names
`D5/S1/Words/AssociatedMersenne/HamiltonianCycle.no_hamiltonian_cycle`
with the following walk-level statement.

```lean
∀ (n : Nat) (v : Vertex n) (p : (graph n).Walk v v),
  p.IsCycle → ¬ p.tail.IsHamiltonian
```

Mathlib's `SimpleGraph.Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail`
identifies the two walk conditions with `p.IsHamiltonianCycle`. The statement
therefore excludes such a walk at every vertex and every word length, including
zero. The pinned cycle predicate requires length at least three, including when
the graph has a single vertex.

The Reg registration reads the cycle predicate on the fiber of closed walks at
each typed pair of length and base vertex. At length five the nil walk
and the four-cycle through supports $\varnothing,\{0\},\{0,1\},\{1\}$
give readings `false` and `true`, respectively, at the zero word. The constant true readout
fails at length one because the nil walk's tail visits the sole vertex
exactly once.

The scratch Lean 4.35.0 checks verify the singleton graph with no edges at
length zero, the all-length walk equivalence, and the Reg registration term.
The compiled Reg selector uses coordinates `#[0, 1]` for `n` and `v`,
resolves the hypothesis `p.IsCycle` with `p` as the state binder, and
reconstructs the theorem statement. The theorem and registration use `propext`,
`Classical.choice`, and `Quot.sound`.

## Triage

### What the settlement shows

There is no spanning simple cycle at any word length. At $n=0$ the only walk
is the length-zero walk. The degree obstruction handles $1\le n\le4$.
At $n\ge5$ the obstruction is a proper $2n$-cycle whose edges would all be
forced in a spanning cycle.

## ASSUMED-UNVERIFIED

The source wording is from the arXiv v1 text. The full journal wording and
publication priority remain unverified. Scribe resolution binding and
repository admission, including the full Reg verdict, remain unverified.
