---
slug: lin-pierson-2025-fixed-source-h-chromatic-bases
bibkey: linpierson2025distinguishability
doi: 10.48550/arXiv.2511.08665
url: https://arxiv.org/abs/2511.08665v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion
---

# Fixed-source H-chromatic bases in Lin–Pierson Question 4.3.6

## Problem

For each order $n=8,9,10,11$, Question 4.3.6 asks whether there is a
single source $G$ and a family of targets $H_\lambda$ indexed by
partitions of $n$ whose $X_G^{H_\lambda}$ span $\Lambda^n_{\mathbb Q}$.
The source and every target have $n$ vertices and may have loops.
[Question 4.3.6, p. 33](https://arxiv.org/pdf/2511.08665v1#page=33) ·
[Problem issue](https://github.com/the-omega-institute/trureturing/issues/45722)

The formal answer asserts the following three clauses together.

```lean
theorem result :
    (∃ G : LoopedGraph (Fin 8), HasSpanningFamily G) ∧
    (∃ G : LoopedGraph (Fin 9), HasSpanningFamily G) ∧
    (∀ (n : ℕ) (G : LoopedGraph (Fin n)), 10 ≤ n → ¬ HasSpanningFamily G)
```

Here `HasSpanningFamily G` quantifies over one target on `Fin n` per
partition of `n` and requires the rational span of the H-chromatic
labeling sums to equal the symmetric homogeneous subspace of degree
`n` in `n` variables. In degree `n`, all positive exponent partitions
fit in these variables, giving the coordinates of the source's
symmetric-function space.

## Motivation

Fixing the source tests how much of the symmetric space can be generated
by changing the target alone. The map from a homomorphism to its nonempty
fiber sizes is the common counting invariant. The formal bridge reuses
the fiber-size construction from the point-determining blowup development.
The frozen dichromatic partition expansion gives related partition
coordinates for graph polynomials.

## Gap

Proposition 4.3.1 gives nonexistence from order 12. Examples 4.3.2–4.3.5
give positive families at orders 4–7. Eagles et al. establish the
loopless obstruction in Proposition 9.1 and ask about the
loop-permitted case. The fixed-target results of Question 4.2.10 concern
families obtained by varying the source.
[Source note](../Library/Algebra/linpierson2025distinguishability.md) ·
[Eagles et al., §9.1](https://arxiv.org/pdf/2011.06063v2#page=35) ·
[Fixed-target result](https://github.com/the-omega-institute/trureturing/pull/37032)

## Route

In the ordinary monomial basis, each coefficient of partition type
$\lambda$ is the count of homomorphisms with nonempty fiber sizes
$\lambda$, multiplied by $(n-\ell(\lambda))!\prod_{j\ge 1}r_j(\lambda)!$.
Here $r_j(\lambda)$ counts parts of size $j$. The scale counts bijective
target labelings with prescribed exponents. Degree-$n$ symmetric
polynomials in $n$ variables admit one independent coefficient per
partition of $n$. [Lean development](../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.lean)

If $G$ has an isolated vertex, the labeling sum factors by $p_1$.
For $n\ge 3$, evaluation at $(1,1,-2,0,\ldots,0)$ annihilates every
such sum, while $p_n$ evaluates to $2+(-2)^n\ne0$.

For a source without isolates, every quotient by homomorphism fibers
also has no isolates. A two-block quotient has an edge with zero,
one, or two endpoint loops, or has just a loop on each block.
Each of the four quotient types contributes one fixed vector of
source partition counts weighted by its injective homomorphism count
into the target. For $n\ge10$, the coordinates $(n-i,i)$ for
$1\le i\le5$ form a five-dimensional quotient of the degree-$n$
symmetric space. The target rows span at most four dimensions in that
quotient. Together with the isolated-vertex case, this rules out a
spanning family for every $n\ge10$.
[Two-block obstruction](../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction.lean)

At orders $8$ and $9$ the source $K_2\sqcup K_{3,n-5}$ admits a spanning
family. The first two images must form an adjacent ordered pair in the
target. The next three images determine the common neighborhood for the
remaining $n-5$ choices. These constraints count all ordered
adjacency-preserving maps, including edges mapped to loops. The
partition columns are the decreasing lists of positive parts whose
sum is $n$.

There are $22$ partition coordinates at order $8$ and $30$ at order $9$.
In each case, group rows by the number of active target vertices and
columns by partition length. The source has no isolated vertices, so
an image lies among the active vertices. The diagonal blocks count maps
onto all those vertices. The actual count matrices share the diagonal
blocks of the tabulated matrices, whose left-inverse products are
checked modulo $101$. Invertibility over the rationals follows from
the determinant identity for block triangular matrices. The exact
coefficient scaling transfers this rank to the labeling polynomials.
[Positive cases](../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.lean)

## Falsifier

A loop-permitted source and target family of full partition rank at
any order at least ten would contradict the obstruction. At orders eight
and nine the construction requires the encoded masks to give full rank
for the stated sources. A mismatch between the actual diagonal fiber
counts and the tabulated counts, or a failed left-inverse identity, would
invalidate that certificate.

## Evidence

The [compiled endpoint](../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.lean)
uses the two explicit constructions and the uniform obstruction. Its
52 target checks cover all 22 masks at order eight and all 30 at order
nine. Each verifies actual surjective counts on its diagonal block
using a kernel computation. The two checked inverse products use the
same row and partition order as the corresponding tables.

The [literature note](../Library/Algebra/linpierson2025distinguishability.md)
records the definition, question locator, and relation to prior bounds.

## Triage

Tier 1 under the named external open-problem resolution basis in
[issue #45722](https://github.com/the-omega-institute/trureturing/issues/45722).
The bridge and obstruction apply uniformly in the order. The endpoint
uses a general soundness argument for partition-rank certificates
with two instantiations answering the published question.

## ASSUMED-UNVERIFIED

The literature scope is the works and searches identified in the
literature note and preregistration. Global priority remains unverified.
