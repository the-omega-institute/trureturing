---
slug: glab-2025-cantorval-union
bibkey: glabpruswisniowski2025achievement
doi: null
url: https://arxiv.org/abs/2512.17285v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/MarchwickiCentreGap.result
---

# An interval union of two achievable Cantorvals

## Problem

Szymon Głąb and Franciszek Prus-Wiśniowski ask, “Do there exist two achievable Cantorvals $E(x_n)$ and $E(y_n)$ such that their union $E(x_n)\cup E(y_n)$ is a closed interval?” [Problem 20](https://arxiv.org/html/2512.17285v1#Thmproblem20) · [Preregistration #45361](https://github.com/the-omega-institute/trureturing/issues/45361)

### Formal reading

The witnesses are the positive sequences
$$
(x_{3n},x_{3n+1},x_{3n+2})=q^{n+1}(4,3,2),\qquad
y_0=6/5,\qquad y_{n+1}=x_n/3
$$
for $n\ge0$ and $q=1/6$. Both have sum $T=9/5$. For each sequence, the achievement set consists of the `HasSum` values on arbitrary subsets of its indices. The survey defines gaps as connected components of the complement. The theorem proves compactness and shows that every neighborhood of every finite gap endpoint contains a distinct bounded gap and a full nondegenerate connected component of the set. This includes the endpoints $0$ and $T$ of the exterior rays, expressed using `IsLeast` and `IsGreatest`. It also gives a bounded gap in each set. The sets are distinct and their union is $[0,T]$. [Lean source](../D5/S3/Topology/Measures/GlabCantorvalUnion.lean) · [Survey definition](https://arxiv.org/html/2512.17285v1#S1.p2)

## Motivation

The survey asks about the ordinary union of two achievable Cantorvals. The known multigeometric criterion of Marchwicki, Nowakowski, and Prus-Wiśniowski gives the Cantorval type of $E(x)$ using the consecutive subsums $2$ through $7$ and $1/6<2/11$. Their adjacent sum results concern Minkowski addition. [Theorem 4.1](https://arxiv.org/html/2309.01589v1#S4.Thmtheorem1)

## Gap

The two witnesses must retain Cantorval type while jointly covering their full common hull. In particular, interval coverage must extend through arbitrarily small scales at zero and through the symmetric scales near $T$.

## Route

Set $r=1/3$, $E=E(x)$ and $F=E(y)$. Splitting on selection of the head gives $F=rE\cup(6/5+rE)$. Regrouping indexed selections in triples gives the digit alphabet $\{0,2,3,4,5,6,7,9\}$ for $E$. Adding $2$ to every ordinary base-six digit shifts $[0,1]$ by $2/5$, giving $I=[2/5,7/5]\subset E$. The point $9/10$ lies in $I$ and between the hulls of the two copies in $F$.

For each $k\ge0$, zero prefixes put $q^{k+1}I$ and $q^kI$ in $E$ and $rq^kI$ in $F$. The inequalities $r(2/5)\le q(7/5)$ and $2/5\le r(7/5)$ make the consecutive intervals overlap. Their bands overlap and reach arbitrarily near zero. The empty selection and complementing selections give the rest of $[0,T]$.

For each $k\ge1$, the actual gap $(Tq^k,2q^k)$ lies above $q^k I$ and the next smaller gap lies below it. These intervals and gaps approach zero. At a bounded gap's right endpoint, a depth with hull diameter smaller than the gap length makes every hull containing the endpoint start there. All other hulls stay outside some neighborhood by finiteness and closedness. The local affine copy transfers the gaps and the flanked intervals. Midpoints in the two flanking gaps confine the nondegenerate connected component of each interval to the same neighborhood. Complementing selected indices reflects this proof to the left endpoint. The depth-$k$ hull lengths for $E$ and $F$ are $q^kT$ and $rq^kT$ respectively.

At the exterior endpoint $0$ of $E$, the original pattern supplies the gaps and components. The upper copy of $F$ starts at $6/5$, so on $(-6/5,6/5)$ membership in $F$ agrees with membership in $rE$. The local affine transfer therefore also gives the pattern at $0$ in $F$. Reflection gives the pattern at $T$ in both sets, and the flanking gaps confine the full components there as well.

## Falsifier

An omitted endpoint, a missing overlap, or a failure of the local component property for either of the actual indexed sets would defeat the construction.

## Evidence

The theorem `result` proves the two series totals, positivity, the direct Cantorval predicates, distinctness and the full union equality. The interval argument uses `Real.ofDigits_SurjOn`, including the endpoint with all digits equal to five. The topological argument uses `local_cylinder` and `WindowPattern.component` on the live proof path. The Guthrie–Nymann classification supplies context for the topological type and the compiled proof establishes the accumulation conditions directly. [Lean source](../D5/S3/Topology/Measures/GlabCantorvalUnion.lean) · [Survey classification and definition](https://arxiv.org/html/2512.17285v1#ThmGNCTx1)

## Triage

### What the construction shows

Proved. The head term of the second series separates the two scaled copies of the first achievement set. One scaled copy interleaves with consecutive scales of the first set near zero. Reflection yields coverage near the upper endpoint.

## ASSUMED-UNVERIFIED

Publication priority for the interval union remains unverified. The preregistration records the bounded literature scope. [Preregistration #45361](https://github.com/the-omega-institute/trureturing/issues/45361) · [Literature note](../Library/Topology/glabpruswisniowski2025achievement.md)
