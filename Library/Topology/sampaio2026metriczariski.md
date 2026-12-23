---
bibkey: sampaio2026metriczariski
authors: José Edson Sampaio
year: 2026
title: The metric Zariski multiplicity conjecture in dimension 4
doi: null
url: https://arxiv.org/abs/2610.41954v1
claim: Theorem 4.1 proves embedded bi-Lipschitz multiplicity invariance when each irreducible tangent-cone component has singular locus of dimension at most two.
strata_touched: []
license: citation-only
triage: anchor
---

# Detecting the degree of a tangent-cone component

Sampaio reduces the embedded metric Zariski conjecture to degree
invariance of irreducible homogeneous hypersurfaces. An ambient
bi-Lipschitz equivalence of germs matches the irreducible tangent-cone
components and preserves their relative multiplicities. Theorem 4.1
establishes degree invariance when the singular loci of these
components have complex dimension at most two. This covers ambient
dimension four. Ambient dimension five permits a three-dimensional
singular locus. [Theorem 2.7 and Theorem 4.1](https://arxiv.org/html/2610.41954v1)

## A linear maximal singular component in dimension five

Let $P$ be irreducible and homogeneous of degree $d\geq 3$ in five
variables. Suppose its unique three-dimensional singular component
is a linear three-plane $\Sigma$. Assume the determinant divisor
$D$ of the quadratic normal term is smooth and reduced. The degree
of $P$ is determined by the embedded homeomorphism type of its germ
within this class.

The local Milnor-fibre Euler characteristic on $\Sigma$ vanishes
off the determinant cone, where the normal equation is $uv$.
At a simple determinant zero the parameter splitting lemma gives a
Whitney umbrella times smooth factors, and the local Euler
characteristic is two. Coherence of meridians follows from the
connected regular locus of the irreducible cone. Thus the embedded
topology recovers the determinant cone. Its punctured integral
second cohomology has torsion of order $\deg D=2(d-2)$ by the
circle-bundle Gysin sequence. This determines $d$.

The request gives an explicit family with zero Euler characteristic
of the global homogeneous Milnor fibre. Its determinant cone still
recovers the degree. The proof was independently reviewed. The
general dimension-five conjecture remains open.
[Proof, family, and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1507)

## Smooth complete-intersection singular surfaces

A nonlinear maximal singular cone is also covered when its
projectivization $S$ is a smooth complete intersection of type
$(a,b)$ and the determinant divisor $D$ is nonempty and smooth.
The same local Milnor Euler test recovers both cones from the
embedded germ. Their punctured topology determines the degree
$m$ and genus $g$ of $D$ and the Euler characteristic of $S$.

Let $s=a+b$, $p=ab$, and $t=2(d-s)$. The determinant line
bundle, adjunction, and the Chern class of $S$ give
$$
m=tp,\qquad 5+(2g-2)/m=s+t,\qquad
\chi(S)=p(s^2-5s+10-p).
$$
These invariants determine $s$, $p$, and $t$. For fixed $m$ and
$s+t$, the admissible product $p$ increases with $s$. From
$s=8$ onward the Euler polynomial increases with both inputs
on $s-1\leq p\leq s^2/4$. The possible Euler values for the
six smaller sums are disjoint and are below all values for
$s\geq8$. Thus the topology determines $d$ and the unordered
bidegree of $S$.

On a linear maximal singular plane, the determinant divisor can
instead be any reduced curve. Its smooth parts still detect the
entire determinant cone by closure. Componentwise punctured-cone
torsion gives the degrees of all of its irreducible components.
Their sum is $2(d-2)$.

[Independently reviewed proofs](https://github.com/the-omega-institute/trureturing-requests/issues/1507#issuecomment-7426942836)

### Singular and repeated determinant components

For a reduced determinant on a smooth complete-intersection
surface, branch Milnor numbers and the absolute local
intersection pairings recover the arithmetic genus of the
determinant. It replaces genus in the adjunction calculation.

At a generic component of determinant multiplicity $k$, a
nonzero cubic in the null normal direction gives the local
equation $U^2+v^2(v+s^k)$ after splitting. Its Milnor fibre has
Euler characteristic $3k-1$, which recovers $k$. The simple
determinant model gives the same value at $k=1$. The local
model and its Lê numbers are in Kerner and Némethi.
[Examples 1.2 and 5.9](https://arxiv.org/html/1705.11013v1)

For $D=\sum_i k_i C_i$ on a smooth complete intersection,
recover the degree $m_i$ and arithmetic genus $g_i$ of each
reduced component and each pairwise intersection $I_{ij}$.
Writing $M=\sum_i k_i m_i$, $B=\sum_i k_i^2m_i$ and
$A=\sum_i k_i^2(2g_i-2)+2\sum_{i<j} k_i k_j I_{ij}$, adjunction
gives $tM=A-(s-5)B$. The degree is again determined by
$m=tp$ with $m=M$ and the Euler characteristic of the
singular surface. This covers weighted determinants when the
stated generic cubic condition holds on each repeated component.

[Branchwise proof](https://github.com/the-omega-institute/trureturing-requests/issues/1507#issuecomment-7427172270) · [Weighted complete-intersection calculation](https://github.com/the-omega-institute/trureturing-requests/issues/1507#issuecomment-7427397654)
