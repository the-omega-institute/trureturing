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
Eulerian enumerator as the sum of the width-one descent monomials, which
identifies the directed-path case after shifting labels from \([n]\) to
\(\mathrm{Fin}(n)\).
[Frozen descent module](../D5/S1/Words/DavisWidthDescentDifferenceCoprime.lean) ·
[Literature note](../Library/PermutationPatterns/celano2025eulerian.md)

## Gap

The authors report a negative computation through five vertices. The
registered event extends the finite question to exactly six vertices.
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
If \(b\) has an odd prime divisor, use that prime. Otherwise \(b\)
is a power of two at least \(4\), so use \(p=2\).
For \(t\ge1\), every summand in the defining polynomial is positive.
The empty graph of order zero also has \(A_D=1\).

## Falsifier

A witness to the source question would give an explicit finite loopless
digraph with no repeated ordered arcs and an integer \(t\notin\{0,-1\}\)
whose exact labeling sum vanishes. Its order must equal six to witness
the registered event. The valuation and positivity arguments above
exclude every such pair.

## Evidence

The following secondary check uses exactly six vertices. Each antiparallel
pair contributes one descent for every labeling, so erasing both arcs on
each of \(r\) such pairs factors out \(t^r\). This reduces the nonzero-root
search to the \(3^{15}\) labeled orientations with absent edges allowed.

Use vertices \(0,\ldots,5\), list unordered pairs \((i,j)\) with \(i<j\)
in lexicographic order, and encode each pair as a ternary digit in that
order from least to most significant. Use \(0\) for absent, \(1\) for
\(i\to j\), and \(2\) for \(j\to i\). Scan the integers from \(0\) through
\(3^{15}-1\). For each unmarked code, apply all \(720\) vertex permutations
to its arcs and mark the distinct resulting codes. The newly marked set
is its full isomorphism class. For each representative, independently
sum over all \(720\) labelings by incrementing the coefficient indexed by
the number of descending arcs. The coefficients sum to \(720\), and label
reversal sends the coefficient index \(d\) to \(m-d\) for \(m\) arcs.

Remove the initial power of \(t\) from the coefficient list to obtain
\(Q(t)=c_0+c_1t+\cdots+c_\ell t^\ell\) with \(c_0>0\). If \(-k\) is a root
for \(k\ge2\), then \(k\mid c_0\). Test every such divisor by starting at
zero and updating \(h\gets c_i-kh\) for \(i=\ell,\ldots,0\). This gives
\(h=Q(-k)\) by exact integer arithmetic. Positive integers are excluded
by positivity of the labeling sum.

| Arcs \(m\) | Isomorphism classes | Labeled orientations | Divisor evaluations |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 29 |
| 1 | 1 | 30 | 23 |
| 2 | 4 | 420 | 70 |
| 3 | 14 | 3,640 | 186 |
| 4 | 55 | 21,840 | 491 |
| 5 | 187 | 96,096 | 1,191 |
| 6 | 539 | 320,320 | 2,319 |
| 7 | 1,292 | 823,680 | 4,194 |
| 8 | 2,500 | 1,647,360 | 6,358 |
| 9 | 3,817 | 2,562,560 | 7,951 |
| 10 | 4,512 | 3,075,072 | 8,119 |
| 11 | 4,112 | 2,795,520 | 6,425 |
| 12 | 2,740 | 1,863,680 | 3,662 |
| 13 | 1,274 | 860,160 | 1,492 |
| 14 | 376 | 245,760 | 399 |
| 15 | 56 | 32,768 | 42 |
| Total | 21,480 | 14,348,907 | 42,951 |

Each row has labeled mass \(\binom{15}{m}2^m\). The coefficient counts use
15,465,600 labelings in total. Every evaluated \(Q(-k)\) is nonzero, in
agreement with the atlas-based enumeration. [McKay's graph atlas](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) ·
[Proof and six-vertex result](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892)

## Triage

The proof gives a negative answer at every finite order. The exact
valuation congruence holds whenever the stated divisibility condition on
\(b=1-t>0\) holds. Antiparallel arcs are covered directly by the subset
expansion. A subset containing both directions has \(N_F=0\).

The all-orders Lean check uses pinned Mathlib, an arbitrary finite vertex
type \(V\), a finite set of ordered arcs \(E\), and actual bijections
\(V\simeq\mathrm{Fin}(|V|)\). Its conclusion is that a zero integer
evaluation forces \(t=0\) or \(t=-1\). Strict comparison makes loops inert,
so the same statement includes arc sets with loops. The checked
declaration is \(\texttt{DescentIntegerRoots.eulerianEval\_integer\_root}\)
in a scratch module, with axioms \(\texttt{propext}\),
\(\texttt{Classical.choice}\) and \(\texttt{Quot.sound}\).

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The issue records a public
statement of the argument, and the bounded citation findings are in the
literature note. The six-vertex enumeration has an exact computational
check, and the all-orders Lean declaration has scratch verification on
the pinned Mathlib backend. Canonical D5 admission, freeze and strict
backend replay are outside this evidence.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892) ·
[Literature note](../Library/PermutationPatterns/celano2025eulerian.md)
