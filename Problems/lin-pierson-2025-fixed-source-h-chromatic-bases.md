---
slug: lin-pierson-2025-fixed-source-h-chromatic-bases
bibkey: linpierson2025distinguishability
doi: 10.48550/arXiv.2511.08665
url: https://arxiv.org/html/2511.08665v1#S4.SS3.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup
---

# Fixed-source H-chromatic bases in Lin–Pierson Question 4.3.6

For each order $n=8,9,10,11$, Question 4.3.6 asks whether there is a
single source $G$ and a family of targets $H_\lambda$ indexed by
partitions of $n$ whose $X_G^{H_\lambda}$ span $\Lambda^n_{\mathbb Q}$.
Both graphs have $n$ vertices and may have loops.
[Question 4.3.6, p. 33](https://arxiv.org/pdf/2511.08665v1#page=33) ·
[Problem issue](https://github.com/the-omega-institute/trureturing/issues/45722)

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

Proposition 4.3.1 gives nonexistence from order 12. Examples 4.3.2–4.3.5
give positive families at orders 4–7. Eagles et al. establish the
loopless obstruction in Proposition 9.1 and ask about the
loop-permitted case. The fixed-target results of Question 4.2.10 concern
families obtained by varying the source.
[Source note](../Library/Algebra/linpierson2025distinguishability.md) ·
[Eagles et al., §9.1](https://arxiv.org/pdf/2011.06063v2#page=35) ·
[Fixed-target result](https://github.com/the-omega-institute/trureturing/pull/37032)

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
