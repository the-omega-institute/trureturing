---
slug: oromi-pastine-2026-solvable-cddr
bibkey: oromipastine2026cddr
doi: 10.48550/arXiv.2606.14538
url: https://arxiv.org/html/2606.14538v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result
---

# Solvable Cayley graphs can be 1-CDDR and fail CDDR

## Problem

> We conjecture that for Cayley graphs over solvable groups, the 1-CDDR
> property might strictly imply CDDR, suggesting a structural rigidity
> imposed by the group’s subnormal series.

Agustín Oromí and Adrián Pastine state this conjecture in §9 of arXiv:2606.14538v1.
The paper defines 1-CDDR by the commutation of the adjacency matrix with each
distance matrix, and CDDR by pairwise commutation of the distance matrices.
[Published question](https://arxiv.org/html/2606.14538v1#S9.p4) · [Library note](../Library/GraphInvariants/oromipastine2026cddr.md)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Every finite solvable group | `(G : Type) [Group G] [Fintype G]` and `Group.IsSolvable G` |
| Inverse-closed generating set excluding the identity | `S : Set G`, `1 ∉ S`, `∀ s ∈ S, s⁻¹ ∈ S`, and `Subgroup.closure S = ⊤` |
| Cayley graph with adjacency given by $yx^{-1}\in S$ | `cayley S` pulls Mathlib's `mulCayley S` back along inversion |
| Distance matrix $A_i$ | `distanceMatrix (cayley S) i`, with integer zero-one entries defined by `SimpleGraph.dist` |
| 1-CDDR premise | $A_1 A_i=A_i A_1$ for every $i$ |
| CDDR conclusion | $A_i A_j=A_j A_i$ for every $i,j$ |
| Refutation | `result : ¬ claim` |

The paper's intersection-size formulation uses positive indices up to the
diameter. The equivalent matrix formulation in Definition 7.1 includes
index zero, and Section 2 includes the identity matrix $A_0$ in the CDDR
family. Lean quantifies over all natural indices. On the connected Cayley
graph, matrices above the diameter are zero, so the extra indices impose
no additional commutation conditions. Integer entries preserve the
intersection counts in the paper.
[Definition 7.1](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem1.p2.1) · [Section 2](https://arxiv.org/html/2606.14538v1#S2.p4.1)

## Motivation

Theorem 7.3 establishes the implication for diameter at most three.
Example 7.4 gives a separation on the nonsolvable group $S_5$.
The conjecture tests whether solvability restores the implication at
larger diameters. [Section 7](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem3)

## Gap

Tier 1. The preregistered literature screen covered the title and arXiv
identifier, distance-degree regularity terminology, related papers and
indexed citations. It found the nonsolvable example and the published
solvable-group conjecture. The scoped repository search found no
formal settlement. [Issue #45681](https://github.com/the-omega-institute/trureturing/issues/45681)

## Route

Use $G=S_4\times C_4$ with permutations written as their images of
$0,1,2,3$. Multiply permutations by composition, with the right factor
acting first. The generators are

$$
\begin{aligned}
& (0213,2),(1230,2),(2310,2),(3012,2),(3120,2),(3201,2),\\
& (1032,1),(1032,3),(3210,0),(3210,1),(3210,3).
\end{aligned}
$$

Mathlib's `Equiv.Perm.isSolvable` applies on four letters, and the
second factor is abelian. The distance table has shell sizes $1,11,40,34,10$.
The zero test, the bound across generator edges and a descending generator
at each nonidentity element certify exact graph distance and connectedness.
Connectedness gives subgroup generation. The map $y\mapsto xy^{-1}$ is
a bijection for any fixed $x$, so every vertex has the same shell sizes.

For fixed $x,z$, reindex the matrix product sum over $y$ by
$t=xy^{-1}$. Its two distances are the radii of $t$ and $t^{-1}xz^{-1}$.
When the first or second radius is one, only the eleven generators
contribute to the corresponding factor. The kernel verifies equality
of both counts at every endpoint difference and every index from zero
through four. At $g=(0231,2)$, the ordered products of the second and third
shells have multiplicities $13$ and $14$. For the paper's left-multiplication
convention these appear at matrix entry $(1,g^{-1})$.

## Falsifier

A failure of inverse closure, identity exclusion, generation, solvability,
or the shortest-walk certificate invalidates the proposed witness. A
nonzero adjacency commutator or equality of the two displayed
multiplicities also falsifies it.

## Evidence

The Lean module proves `result : ¬ claim` using the pinned
`Equiv.Perm.isSolvable`, the repository's `distance_certificate`, and
kernel reductions on the finite group. The certified-instance utility
header designates `result` as the refutation. The kernel-checked
refutation exemption applies to this sole public theorem.
[Lean module](../D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.md)

## Triage

### What the settlement shows

- **Proved.** The adjacency matrix commutes with every distance matrix
  of this solvable Cayley graph, while the distance-two and distance-three
  matrices fail to commute. The two ordered multiplicities are the
  obstruction. [OromiPastineSolvableRefutation.result](../D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.lean)
- **Proved in the source.** The implication survives at diameter at most
  three. The diameter-four witness makes that general diameter threshold
  sharp even in the solvable Cayley class. It settles the implication
  posed in §9. The other §9 questions on spectral conditions and
  obstructions to inheritance under graph products remain separate.
  [Theorem 7.3](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem3) · [Section 9](https://arxiv.org/html/2606.14538v1#S9.p4)
- **Analytic successor.** Take the Cartesian product with the standard
  cycle $C_m$ for $m\geq 3$. It is a Cayley graph over
  $(S_4\times C_4)\times C_m$ with the generators in either factor and
  identity in the other. Product distances add, so its distance matrices
  are $B_k=\sum_{a+b=k} A_a\otimes K_b$, with $K_b$ the cycle matrices.
  The cycle is 1-CDDR because its distance matrices are circulant and
  commute. Cartesian-product closure of 1-CDDR then gives that $B_1$
  commutes with every $B_k$.
  On functions constant in the cycle coordinate, $B_k$ acts by
  $\sum_{a+b=k} r_b A_a$ where $r_b$ is the row sum of $K_b$ and $r_0=1$.
  Since $A_0=I$ and $A_1$ commutes with every $A_i$, the restricted
  $[B_2,B_3]$ equals $[A_2,A_3]$. The diameter is
  $4+\lfloor m/2\rfloor$. Formalizing the family remains open in this
  dossier. [Lemma 4.5 (distance-matrix convolution)](https://arxiv.org/html/2606.14538v1#S4.Thmtheorem5) · [Theorem 7.5(2) (1-CDDR product closure)](https://arxiv.org/html/2606.14538v1#S7.I1.i2)

## ASSUMED-UNVERIFIED

The literature screen is bounded to the sources in the preregistration.
Literature priority remains unverified.
