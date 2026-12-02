---
slug: mekera-somer-yesil-endpoint-preservation
bibkey: mekerasomeryesil2026annihilatordigraphs
doi: 10.48550/arXiv.2608.09243
url: https://arxiv.org/html/2608.09243v2#S7.p2.1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/MekeraNilpotentAdjacencyRefutation.vertex
  - D5/S0/Certificates/Algebra/MekeraNilpotentAdjacencyRefutation.arc
---

# Endpoint preservation in the annihilator digraph

## Problem

> Whether the sinks and the sources of $\overrightarrow{\Gamma}(S)$ remain end
> vertices of $\overrightarrow{\mathrm{AG}}(S)$ when $Z(S)\neq S$, in analogy
> with Theorem 3.3, is also open.

The question is for semigroups with absorbing zero. A sink has no outgoing
arc and at least one incoming arc. A source has no incoming arc and at least
one outgoing arc. The question asks for forward preservation as either kind
of endpoint. [Versioned question](https://arxiv.org/html/2608.09243v2#S7.p2.1)

## Motivation

Theorem 3.3 gives endpoint preservation between the ordinary and
extended zero-divisor digraphs. Theorem 4.6 gives a spanning inclusion
from the ordinary digraph into the annihilator digraph when $Z(S)\ne S$.
The inclusion preserves existing arcs.

## Gap

The two digraphs have the same nonzero zero divisors as vertices. In the
ordinary digraph, distinct vertices $u,v$ have an arc $u\to v$ if $uv=0$.
In the annihilator digraph, a witness must annihilate the product $uv$
on one side while annihilating neither endpoint on that side. A newly
added arc can occupy the direction in which an ordinary endpoint has no arcs.

## Route

In $M_3(\mathbb F_2)$ take the multiplicative submonoid with elements
$0,I,x,y,t,a,b,c$, where $x=E_{11}+E_{22}$, $y=E_{23}+E_{33}$,
$t=E_{11}+E_{13}$, $a=E_{23}$, $b=E_{13}$ and $c=E_{11}$.
The identity has no nonzero annihilator. The other six nonzero elements
are exactly the vertices.

## Falsifier

The product $yx$ is zero, and multiplication on the left by $x$ sends every
nonzero element to a nonzero element. So $x$ is an ordinary sink. The
identity witnesses the annihilator arc $y\to x$. The left witness $t$ for
$x\to y$ satisfies $xy=a$, $ta=0$, $tx=c\ne0$ and $ty=b\ne0$.
Taking the opposite reverses both arc relations, so the corresponding
ordinary source also has both arc directions in the annihilator digraph.

## Evidence

The Lean carrier is the submonoid of the matrix monoid with exactly the
listed matrix values. Its multiplication is inherited from the matrices
and verified against the finite product table. The sink failure is
transported to the opposite monoid, giving the source failure and the
literal negation of the Type 0 preservation claim.
[Lean result](../D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.lean) ·
[Literature note](../Library/Certificates/mekerasomeryesil2026annihilatordigraphs.md) ·
[Problem #35379](https://github.com/the-omega-institute/trureturing/issues/35379)

## Triage

### What the settlement shows

The [Lean result](../D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.lean)
proves that both forward implications fail even for finite monoids.
Under Theorem 4.6's spanning inclusion, a sink remains an endpoint exactly
when it gains no outgoing arc, and a source remains an endpoint exactly
when it gains no incoming arc. This follows from its existing incident arc
in the other direction. When the two digraphs agree, every endpoint persists.
Theorem 3.3 concerns the extended zero-divisor digraph and its conclusion
still applies there. The restriction of the endpoint question to rings
remains open in this dossier.

## ASSUMED-UNVERIFIED

The bounded literature search found no earlier settlement under these
digraph definitions. Worldwide priority remains unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35379)
