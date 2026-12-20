---
bibkey: jastrzebski2026center
authors: Piotr Jastrzębski and Jacek Marchwicki
year: 2026
title: Center of distances of geometric Cantorvals
doi: null
url: https://arxiv.org/abs/2612.09143v1
claim: Section 2.2 gives the normalized odd-filled geometric Cantorval. Lemma 5.4 and Theorem 5.5 give the roots and discrete inclusions. Theorem 6.1 chain A, Remark 6.3, Corollary 3.10 and Theorem 5.2 classify the center for rho < q < 69/250, and Theorem 6.2 and Section 8 classify the middle range. Combining chain A with Lemma 8.3(ii) yields a further deduction through rho down to 1379/5000. Lemma 8.3 gives the affine missing-sum recursion, and Theorem 8.4 gives the full nonrejection criterion, including infinite orbits.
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
$M_q\cap[0,q]=qK$. For $0<q\le1/3$, the first forbidden interval
$(q^2,2q-q^2)$ in Lemma 8.3(ii) contains $(q^2,q]$, and Lemma 8.3(i) gives
$w\in M_q\iff q^2w\in M_q$ for $w\in[0,1]$.
Consequently $qK=q^2M_q$, or $K=qM_q$. Lemma 8.3(i)–(iv)
gives the exact recurrence

$$
M_q=rM_q\cup(2q-rM_q)\cup[2q,1-q]\cup(1-q+rM_q).
$$

Multiplication by $q$ yields
$K=rK\cup(2r-rK)\cup[2r,b]\cup(b+rK)$, including the connecting
interval. The greatest element $b/(1-r)$ follows algebraically
from this recurrence. The frozen `upper_band_formula` at $0<q\le1/4$
uses `fixed_subset` and `fixed_unique` to prove compact fixed-point
uniqueness by repeated affine approximation and closedness.
`Intersection.compact_missing_sums` extends this construction through
$q=1/3$, deriving the same recursion directly from the odd-gap sums.

Lemmas 3.2 and 8.2 use overlapping gap pairs to construct
midpoint failure witnesses. Lemma 3.5 excludes $(r/2,b)$ for
$q<\sqrt{2}-1$. Lemma 3.9 lifts positive distances below $q-2q^2$
by division by $r$, and Theorem 5.1 descends by multiplication by
$r$ when the resulting distance is at most $h$. Together they give
the small-distance equivalence on $[0,r/2]$ for $0<q\le1/4$,
including zero directly. Theorem 5.3 supplies the scaled intervals
$r^j[q,h]$ on its stated range. For each $n\ge2$, Lemma 5.4 gives
the unique root $q_n$ of $1-4q+2q^n=0$ in $[1/4,1]$, with $q_n$
decreasing to $1/4$. Theorem 5.5 gives $q-q^n\in\mathcal C(A)$ for
$0<q\le q_n$ in the geometric range. Corollary 5.6 gives the
inclusions for smaller exponents under the same bound. Corollary 5.7
gives the inclusions and their scaled copies at $q=1/4$. Theorem 5.14
gives the general upper inclusion $h+(q/2)[2r,b]$ for
$1-4q+2q^3>0$, equivalently $q<q_3\approx0.258652$
in the geometric range. Theorem 5.13 is its $q=1/4$ case
$[17/64,35/128]$. On $[69/250,0.474]$, Theorem 6.2 says the center
consists of zero and, when $b$ belongs, all $r^j b$. Theorem 5.5
with $n=2$, Theorems 8.1 and 8.4, and the explicit subranges in
Theorem 8.7 supply the membership classification there. In particular,
Theorem 8.7 gives the trivial center on $(q^*,0.474]$ and the scaled
copies of $b$ at $q^*$ and throughout $[69/250,q_2]$, where $q^*$ is
the root of $2q^3-q^2-3q+1=0$ in $(0,1/2)$. Remark 6.3 extends chain A
of Theorem 6.1 down to the strict threshold $\rho\approx0.275823$,
the root in $(0.275,69/250)$ of
$q^6+q^4+q^3+q^2-4q+1=0$. In particular, for $\rho<q<69/250$,
chain A excludes the entire interval $(b,1/2]$. Since $q<1/3$,
$q-2q^2>q^2$, and zero witnesses failure on $[q-2q^2,b)$.
Thus the hypothesis of Corollary 3.10 holds, giving
$\mathcal C(A)\subset\{0\}\cup\{r^j b:j\ge0\}$. Theorem 5.2
includes every $r^j b$ for $q\le1-1/\sqrt2=q_2$, which includes
this interval. Hence the complete center $\{0\}\cup\{r^j b:j\ge0\}$
follows from the chain A argument on $(\rho,69/250)$. Theorem 6.2
and Section 8 join it to the upper range, giving the strict source
overlap $(\rho,1/3]$. The center at $1/3$ is trivial by Theorem 8.7(a).
At $q=\rho$ the open chain intervals meet at $U_3=L_4=q-q^3$.
Remark 6.3 also gives $q-q^3$ membership at $q=0.27$ and $q=0.275$
by the §8.3 decision procedure.

Combining the paper's exclusions gives the same scaled-distance
formula on $[1379/5000,\rho]$. Set $P(q)=q^6+q^4+q^3+q^2-4q+1$
and $P_0(q)=P(q)-q^6$. Both polynomials are strictly decreasing on
$[1379/5000,69/250]$, with $P(1379/5000)>0>P(69/250)$ and
$P_0(1379/5000)<0$. On $[1379/5000,\rho]$ the Table 1 endpoints
$U_3$ and $L_4$ therefore satisfy $U_3\le L_4$. For
$d\in[U_3,L_4]$, the displacement $m=(2d-1+2q)/r$ ranges from
$1-q+r-P_0(q)/r$ to $1-q+r+r^2$. These values lie strictly in
$(1-q+r,1)$, so Lemma 8.3(ii) gives $m\in V+V$. Write
$m=u+v$ with $u,v\in V$. The copies and reflection of §2.2
give missing points $y=q-ru$ and $z=1-q+rv$ at distance $2d$
from each other. Their midpoint lies within $r/2$ of $1/2$,
in $[q,1-q]\subset A$, and witnesses $d\notin\mathcal C(A)$.
The eight Table 1 intervals remain valid on
$[1379/5000,69/250]$, with the other six strict overlaps and
$U_8>1/2$. With the midpoint exclusion and the zero witness this
gives the hypotheses of Corollary 3.10 and Theorem 5.2.
Coverage at $\rho$ and down to $1379/5000=0.2758$ is thus a
deduction from the cited results. The preprint leaves this combined
interval implicit.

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

Problem 10.2 asks for the whole center on $(q_3,69/250)$ and a map
criterion for $q-q^n$ with $n\ge3$. The Lean theorems
`Intersection.intersection_formula` and `Intersection.literal_intersection_formula`
give the full normalized and literal centers through $q=1/3$ by intersecting
the side and central tests, including their overlapping bands. They recover
the frozen formulas on $0<q\le1/4$ and the source consequences
above. The literal formula uses the frozen gap-order and scaling bridges.
The bounded screen of the pinned preprint and companion found no uniform
center formula on $(q_3,1379/5000)$ and no uniform variable-exponent
reduction across $(q_3,69/250)$. Publication priority beyond the screened
sources remains unverified. The companion supplies a 361-point grid
for $q-q^3$. Its 114 positive decisions include 110 strictly inside
$(q_3,69/250)$, and all 361 decisions agree with exact rational orbit tests.

For $0<q\le1/3$ and $0<m\le1$, Theorem 8.4 gives $m\in M_q$ if and
only if the orbit under $\Phi_q$ never rejects, including infinite orbits.
The paper proves the infinite case by growth of bad-set measure.
`Itinerary.itinerary_iff` formalizes this core with a total real map that
fixes zero, sends finite acceptance to zero, and sends rejection and inputs
outside $[0,1]$ to the absorbing value $2$. The independent Lean proof
pulls approximants back under the affine branches and uses closedness of
$M_q$. Iterate zero accounts for the initial input's range.

`Itinerary.candidate_itinerary_iff` evaluates the same map at
$m_n=(4q-2q^n-1)/q^2$ for every $n\ge2$. The side test holds for each
$q-q^n$. The central test is automatic when $m_n\le0$, recovering
Theorem 5.5, and reduces to $m_n\in M_q$ for positive $m_n$ by $K=qM_q$.
For $n=2$ and $q>q_2$, this recovers the exceptional-set criterion of
Lemma 8.2 and Theorem 8.4 on $q\le1/3$. For $n\ge3$ the variable-exponent
reduction supplies the map criterion asked for in Problem 10.2 over its
entire interval.

## High ratios

Theorem 8.1 excludes $b=q-q^2$ from the center for all $1/3<q<1/2$.
In its high-ratio case it translates the central interval $I=(q,2b)$
by $b$ and bounds the lengths of filled components. The Lean proof
exhibits an explicit reflected even gap inside the same interval $I+b$.
[Theorem 8.1](https://arxiv.org/html/2612.09143v1#S8.Thmtheorem1)

Theorem 8.7(a) gives the full center $\{0\}$ on $[0.47,0.474]$.
Problem 10.1 asks whether the center is trivial for $0.474<q<1/2$
and reports three chains of 24, 42 and 9 triples giving the full
center on $(0.474,0.485]$. Prior checks report companion coverage beyond
$0.485$ and pointwise rational chains including $q=49/100$. The full
extent of companion overlap and publication priority remain unverified.
[Theorem 8.7(a)](https://arxiv.org/html/2612.09143v1#S8.Thmtheorem7) ·
[Problem 10.1](https://arxiv.org/html/2612.09143v1#S10.Thmtheorem1) ·
[Authors’ companion](https://cantorvals.piojas.pl/results/problem-10-1/)

Using the affine geometry in §2.2, the two-neighbor exclusion of
Lemma 3.2 and the scale-down step in Lemma 3.8,
`HighRatio.normalized_center_eq_singleton` gives a uniform translated-gap
proof of the center $\{0\}$ on $[47/100,1/2)$.
`HighRatio.literal_center_eq_singleton` uses positive scaling to give
the same center for the literal adjoint of the one-based series in
survey Problem 35.
[Survey Problem 35](https://arxiv.org/html/2512.17285v1#Thmproblem35)

## Verified locator

- Fixed source: https://arxiv.org/abs/2612.09143v1
- Section 2.2, geometric construction: https://arxiv.org/html/2612.09143v1#S2.SS2
- Fact 2.1, scaling: https://arxiv.org/html/2612.09143v1#S2.Thmtheorem1
- Section 3, exclusion and lifting: https://arxiv.org/html/2612.09143v1#S3
- Corollary 3.10, lifting the exclusion: https://arxiv.org/html/2612.09143v1#S3.Thmtheorem10
- Section 5, small ratios: https://arxiv.org/html/2612.09143v1#S5
- Theorem 5.2, scaled quadratic distances: https://arxiv.org/html/2612.09143v1#S5.Thmtheorem2
- Lemma 5.4, threshold roots: https://arxiv.org/html/2612.09143v1#S5.Thmtheorem4
- Theorem 5.5, discrete inclusions: https://arxiv.org/html/2612.09143v1#S5.Thmtheorem5
- Section 6, structure theorem: https://arxiv.org/html/2612.09143v1#S6
- Theorem 6.1, chain A exclusion: https://arxiv.org/html/2612.09143v1#S6.Thmtheorem1
- Table 1, chain A interval endpoints: https://arxiv.org/html/2612.09143v1#S6.T1
- Theorem 6.2, conditional center formula: https://arxiv.org/html/2612.09143v1#S6.Thmtheorem2
- Remark 6.3, lower-range overlap: https://arxiv.org/html/2612.09143v1#S6.Thmtheorem3
- Theorem 5.14, general upper inclusion: https://arxiv.org/html/2612.09143v1#S5.Thmtheorem14
- Lemma 8.2, quadratic candidate: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem2
- Lemma 8.3, exact recurrence: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3
- Theorem 8.4, infinite nonrejection and the quadratic candidate: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem4
- Theorem 8.7, explicit center ranges: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem7
- Section 8, exceptional set: https://arxiv.org/html/2612.09143v1#S8
- Problem 10.2, the center and variable exponent: https://arxiv.org/html/2612.09143v1#S10.Thmtheorem2
- Section 12, interactive companion: https://arxiv.org/html/2612.09143v1#S12
- Companion Problem 10.2 grid: https://cantorvals.piojas.pl/results/problem-10-2/
- Lemma 3.2, exclusion from two gaps: https://arxiv.org/html/2612.09143v1#S3.Thmtheorem2
- Lemma 3.8, scaling down: https://arxiv.org/html/2612.09143v1#S3.Thmtheorem8
- Theorem 8.1, exclusion at q−q²: https://arxiv.org/html/2612.09143v1#S8.Thmtheorem1
- Problem 10.1 and its finite reported coverage: https://arxiv.org/html/2612.09143v1#S10.Thmtheorem1
