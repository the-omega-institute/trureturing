---
slug: celano-sieger-spiro-digraph-eulerian-integer-roots
bibkey: celano2025eulerian
doi: 10.5070/C65165026
url: https://arxiv.org/abs/2309.07240v2
triage: theorem
motivation_gids:
  - D5/S1/Words/DavisWidthDescentDifferenceCoprime
---

# Integer roots of digraph Eulerian polynomials

## Problem

Let \(D=(V,E)\) be a finite digraph with \(n=|V|\) and \(E\subseteq
V\times V\). The source excludes loops and repeated arcs in the same
direction and allows antiparallel arcs. For a bijection \(\sigma:V\to[n]\),
let \(d_D(\sigma)\) count the arcs \(u\to v\) with \(\sigma(u)>\sigma(v)\).
Define

\[
A_D(t)=\sum_{\sigma:V\simeq[n]}t^{d_D(\sigma)}.
\]

Celano, Sieger and Spiro ask in Question 6.5 whether there exists such a
digraph for which \(A_D(t)\) has an integral root outside \(\{0,-1\}\).
[Question 6.5](https://arxiv.org/pdf/2309.07240v2#page=34) ·
[Journal article](https://doi.org/10.5070/C65165026)

## Motivation

On a path with arcs \(i\to i+1\), each labeling descent is an adjacent
permutation descent. The frozen motivation module defines this ordinary
Eulerian enumerator in Laurent-polynomial form as the sum of the
width-one descent monomials. Shifting labels from \([n]\) to
\(\mathrm{Fin}(n)\) preserves each descent and gives the directed-path
specialization.
[Frozen descent module](../D5/S1/Words/DavisWidthDescentDifferenceCoprime.lean) ·
[Literature note](../Library/PermutationPatterns/celano2025eulerian.md)

## Gap

The authors report a negative computation through five vertices. The
registered event concerns exactly six vertices.
The source question ranges over every finite order and every admissible
integer, with both directions of an unordered pair permitted.
[Original question](https://arxiv.org/pdf/2309.07240v2#page=34) ·
[Six-vertex event](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297339348)

## Route

For a subset \(F\subseteq E\), let \(N_F\) count labelings under which
every arc in \(F\) is a descent. In particular \(N_{\varnothing}=n!\).
Expanding one factor \(1+x\) for each descending arc, then interchanging
the two finite sums, gives
\[
A_D(1+x)=\sum_{F\subseteq E}N_Fx^{|F|}.
\]
If \(F\) has \(j\ge 1\) arcs and \(s\) incident vertices, then \(1\le s\le 2j\).
Let \(L_F\) count relative orders of these \(s\) vertices satisfying the
descent constraints in \(F\). Each such order has
\(\binom ns(n-s)!=n!/s!\) extensions. Choose the \(s\) labels,
assign them uniquely in the specified order, then assign the remaining
labels bijectively to the other vertices. Thus
\[
N_F=\frac{n!}{s!}L_F .
\]

Let \(b\) be a positive integer and \(p\) a prime such that either
\(p\) is odd and \(p\mid b\), or \(p=2\) and \(4\mid b\).
For \(s\ge1\) the factorial valuation satisfies
\[
v_p(s!)=\sum_{r\ge1}\left\lfloor\frac{s}{p^r}\right\rfloor
  <\sum_{r\ge1}\frac{s}{p^r}=\frac{s}{p-1}.
\]
The equality counts one contribution for each multiple of each prime
power. The inequality is strict because the floor sum has a zero tail
and the geometric series has a positive tail. If \(p\) is odd, this
gives \(v_p(s!)<j\le jv_p(b)\). If \(p=2\), it gives
\(v_2(s!)<2j\le jv_2(b)\). Consequently each nonempty term
\(N_F(-b)^j\) is divisible by \(p^{v_p(n!)+1}\). This is immediate for
\(N_F=0\). Otherwise its valuation is
\(v_p(n!)-v_p(s!)+v_p(L_F)+jv_p(b)\), strictly above \(v_p(n!)\).
The constant term in the expansion gives
\[
A_D(1-b)\equiv n!\pmod {p^{v_p(n!)+1}}.
\]
In particular \(v_p(A_D(1-b))=v_p(n!)\) and \(A_D(1-b)\ne0\).

For \(t\le -2\), take \(b=1-t\ge3\).
If \(4\mid b\), use \(p=2\). Otherwise the odd part of \(b\) is at least
\(3\) and has an odd prime divisor.
For \(t\ge1\), every summand in the defining polynomial is positive.
The empty graph of order zero also has \(A_D=1\).

## Falsifier

A witness to the source question would give an explicit finite loopless
digraph with no repeated ordered arcs and an integer \(t\notin\{0,-1\}\)
whose exact labeling sum vanishes. Its order must equal six to witness
the registered event. The valuation and positivity arguments above
exclude every such pair.

## Evidence

The canonical Lean proof of the all-orders result is
`D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots.result`.
Verification with pinned official Mathlib reports the axiom closure
`Classical.choice`, `Quot.sound` and `propext`.
[Lean source](../D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.lean#L328) ·
[Blueprint Scribe](../Blueprint/D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.scribe.cs) ·
[Rendered Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.md) ·
[CI verification](https://github.com/the-omega-institute/trureturing/actions/runs/46574347121)

The registered six-vertex computation found no admissible root in 21,480
isomorphism classes covering all \(3^{15}=14{,}348{,}907\) labeled
orientations with absent edges allowed. For \(r\) antiparallel pairs,
the original polynomial is \(t^r\) times the polynomial after deleting
both arcs of each pair, so both polynomials have the same nonzero roots.
After factoring out the initial power of \(t\), every negative integer
root must divide the remaining constant coefficient. The enumeration
reported 42,951 exact divisor evaluations at integers at most \(-2\).
[Public proof and computation](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892) ·
[Six-vertex terminal record](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297589240)

## Triage

The proof gives a negative answer at every finite order. The exact
valuation congruence holds whenever the stated divisibility condition on
\(b=1-t>0\) holds. Antiparallel arcs are covered directly by the subset
expansion. A subset containing both directions has \(N_F=0\).

The public theorem `IntegerRoots.result` has the literal type
`¬ claim`, where `claim` is the existence of a loopless witness to
Question 6.5. The private lemma `eulerianEval_integer_root` proves that
a zero integer evaluation forces \(t=0\) or \(t=-1\) for any finite set
of ordered arcs on a finite vertex type. It allows loops because the
descent comparison is strict. The checked source is UNFROZEN.
[Lean source](../D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.lean#L303)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The bounded Crossref and
OpenAlex screen found no earlier all-orders answer in the sources
searched. The formal evidence concerns the official Mathlib backend.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892) ·
[Literature note](../Library/PermutationPatterns/celano2025eulerian.md)
