---
bibkey: jastrzebski2026center
authors: Piotr Jastrzębski and Jacek Marchwicki
year: 2026
title: Center of distances of geometric Cantorvals
doi: null
url: https://arxiv.org/abs/2612.09143v1
claim: Section 2.2 specifies the normalized odd-filled geometric Cantorval, its two-step affine recursion, and its reflection symmetry. Sections 3 and 5 prove exclusions, scaling and small-ratio inclusions in its distance center. Lemma 8.3 gives the exact affine recursion for the missing-sum set after rescaling.
strata_touched:
  - D5/S3/Topology/Measures
license: citation-only
triage: anchor
---

# Geometric adjoint Cantorvals

For $0<q<1/2$, the paper defines $C_q=A((1-q)q^{n-1})$ for
$n\ge1$, with hull $[0,1]$. At each step the left and right closed
subsegments have ratio $q$. The geometric Cantorval $\widehat C_q$
fills every odd-order open gap, retaining segment endpoints, and
excludes the even-order open gaps. Section 2.2, equations (1)–(2),
gives the four side copies of ratio $q^2$ and the central closed
interval $[q,1-q]$. Fact 2.1 gives positive scaling of distance centers.

Write $A=\widehat C_q$, $r=q^2$, $b=q-r$ and $h=1/2-q$. Let $U$
be the union of open odd-order gaps and $V=[0,1]\setminus A$ the
union of open even-order gaps. Section 8.2 defines
$M_q=[0,1]\setminus(V+V)$ through its bad-point test on $[0,m]$.
Since $V=qU\cup(1-q+qU)$, only the first copy can contribute
to a sum in $[0,q]$. For $K=[0,1]\setminus(U+U)$ this gives
$M_q\cap[0,q]=qK$. For $0<q\le1/3$, Lemma 8.3(ii) excludes
$(q^2,q]$ from $M_q$, and Lemma 8.3(i) gives
$w\in M_q\iff q^2w\in M_q$ for $w\in[0,1]$.
Consequently $qK=q^2M_q$, or $K=qM_q$. Lemma 8.3(i)–(iv)
gives the exact recurrence

$$
M_q=rM_q\cup(2q-rM_q)\cup[2q,1-q]\cup(1-q+rM_q).
$$

Multiplication by $q$ yields
$K=rK\cup(2r-rK)\cup[2r,b]\cup(b+rK)$, including the connecting
interval. The greatest element $b/(1-r)$ follows algebraically
from this recurrence.

Lemmas 3.2 and 8.2 use overlapping gap pairs to construct
midpoint failure witnesses. Lemma 3.5 excludes $(r/2,b)$ for
$q<\sqrt{2}-1$. Lemma 3.9 lifts positive distances below $q-2q^2$
by division by $r$, and Theorem 5.1 descends by multiplication by
$r$ when the resulting distance is at most $h$. Together they give
the small-distance equivalence on $[0,r/2]$ for $0<q\le1/4$,
including zero directly. Theorem 5.3 supplies the scaled intervals
$r^j[q,h]$. Theorem 5.5 and Corollaries 5.6–5.7 give the positive
discrete inclusions $q-q^n$ on their stated ranges, including every
$n\ge2$ for $q\le1/4$ and their scaled copies. Theorem 5.14
gives the general upper inclusion $h+(q/2)[2r,b]$ for
$1-4q+2q^3>0$, equivalently $q<q_3\approx0.258652$
in the geometric range. Theorem 5.13 is its $q=1/4$ case
$[17/64,35/128]$. Theorem 6.2 and Section 8 describe the center
on $[0.276,0.474]$.

For $0<q\le1/4$,
`D5.S3.Topology.Measures.AdjointCantorvalDistance.upper_band_formula`
establishes the exact variable-distance equivalence on
$[h,(1-q)/2]$ between distance membership and
$2(d-h)/q\in K$, including the converse that a missing sum
gives a partner at every point of $A$. The formal compact
fixed-point uniqueness and the exclusion of all
$d>(1-q)/2$ give the attained maximum of the entire center
$h+q^2/(2(1+q))$ using the source-derived recursion.

`D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification.all_distance_formula`
classifies the entire normalized center as
$\{0\}\cup\bigcup_{j\ge0}r^j(\{q\}\cup\{q-q^n:n\ge2\}
\cup[q,h]\cup(h+(q/2)K))$. Necessity on $[b,q]$ comes from
symmetry of the truncation $A\cap[0,(q-d)/r]$. Its endpoint
must be zero or a power of $q$. Together with scaling and the
upper-band converse this exhausts the center. The fixed preprint
and the bounded companion and repository review did not locate
this complete two-way small-ratio classification. The theorem
`literal_all_distance_formula` proves the indexed subseries and
gap-order bridge to the actual adjoint of $(q^n)_{n\ge1}$.
By positive scaling (Fact 2.1), its center is the normalized one
multiplied by $q/(1-q)$. This computes the small-ratio part of survey
Problem 35. Publication priority beyond the screened sources
remains unverified.

## Verified locator

- Fixed source: https://arxiv.org/abs/2612.09143v1
- Section 2.2, geometric construction: https://arxiv.org/html/2612.09143v1#S2.SS2
- Fact 2.1, scaling: https://arxiv.org/html/2612.09143v1#S2.Thmtheorem1
- Section 3, exclusion and lifting: https://arxiv.org/html/2612.09143v1#S3
- Section 5, small ratios: https://arxiv.org/html/2612.09143v1#S5
- Section 6, structure theorem: https://arxiv.org/html/2612.09143v1#S6
- Theorem 5.14, general upper inclusion: https://arxiv.org/html/2612.09143v1#S5.Thmtheorem14
- Lemma 8.3, exact recurrence: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3
- Section 8, exceptional set: https://arxiv.org/html/2612.09143v1#S8
- Section 10, open problems: https://arxiv.org/html/2612.09143v1#S10
- Section 12, interactive companion: https://arxiv.org/html/2612.09143v1#S12
