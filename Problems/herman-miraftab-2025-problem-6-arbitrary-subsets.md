---
slug: herman-miraftab-2025-problem-6-arbitrary-subsets
bibkey: hermanmiraftab2025cayleyfactorization
doi: 10.48550/arXiv.2512.17110
url: https://arxiv.org/abs/2512.17110v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandProblem214a.result
---

# Sharp constants for arbitrary subsets in Herman–Miraftab Problem 6 (arXiv v1 display)

## Problem

The display in §5, p. 20 of Herman and Miraftab's arXiv v1 asks for the
largest absolute constant $c>0$ with the following property. For every
finite group $G$ of order $n$ and every pair of positive integers $a,b$
with $ab\le c\sqrt n$, there are subsets $S,T\subseteq G$ of sizes $a,b$
such that
$$
N_{S,T}(u)=\bigl|\{(s,t)\in S\times T:st=u\}\bigr|\le 1
\qquad\text{for every }u\in G.
$$
This condition says exactly that multiplication on $S\times T$ is injective.
The image is $ST$ and may be a proper subset of $G$. The displayed
arbitrary-subset reading allows the identity in the factors and includes
nonabelian groups and the trivial group. The feasible-size variant adds
$a\le n$ and $b\le n$ to the hypotheses.
[Introduction to item 4 and Problem 6, p. 20](https://arxiv.org/pdf/2512.17110v1#page=20)

The admissible positive constants are **$(0,2)$** for arbitrary subsets
with the requested sizes unbounded by $n$ in the hypotheses, and
**$(0,4/\sqrt3)$** when both sizes are required to be at most $n$.
Neither interval has a largest element. These conclusions concern the
arbitrary-subset reading of the arXiv v1 display. Section 2 states a
paper-wide symmetry convention, so the reading that requires inverse-closed
factors lies outside these conclusions. The full journal text and its
conventions remain unverified. Problem 7 asks a separate asymptotic question.
[§2, p. 3](https://arxiv.org/pdf/2512.17110v1#page=3) ·
[Problem 7, p. 21](https://arxiv.org/pdf/2512.17110v1#page=21) ·
[Journal bibliographic record](https://doi.org/10.1016/j.dam.2026.09.037)

## Motivation

For fixed $A$, unique representations in $AB$ are equivalent to
disjointness of the right translates $A\beta$ for $\beta\in B$. An
intersection of two such translates is detected by $A^{-1}A$. The related
frozen theorem on Hooshmand's greedy runs uses this same difference set to
describe when a finite prefix covers an infinite group. That theorem
motivates the translate-packing formulation here. The finite cardinality
estimate follows directly from a maximal packing.
[Hooshmand greedy-run theorem](../D5/S3/Arith/Additive/HooshmandProblem214a.lean)

## Gap

The classical covering argument bounds the size of a disjoint translate
family for a fixed $A$. A uniform result at the $\sqrt n$ scale requires
turning this bound into an exact requested cardinality and optimizing over
both requested sizes. Feasibility of the individual sizes matters at the
smallest orders. [Tao, Lemma 3.6 and proof, v3, p. 7](https://arxiv.org/pdf/math/0601431v3#page=7)

## Route

### Maximal right translates

Fix any $A\subseteq G$ of size $a\ge1$. Choose an inclusion-maximal
$B\subseteq G$ whose right translates $A\beta$, $\beta\in B$, are
pairwise disjoint. For each $x\in G$, the translate $Ax$ meets some
$A\beta$. Otherwise $x$ could be added to $B$. At an intersection
$a_1x=a_2\beta$, we have $x=a_1^{-1}a_2\beta$. Therefore
$G=(A^{-1}A)B$, with the order of the factors as written. The identity
accounts for all $a$ diagonal pairs in $A^{-1}A$, and the remaining
pairs contribute at most $a(a-1)$ elements. This gives
$$
|B|\ \ge\ \left\lceil\frac{n}{|A^{-1}A|}\right\rceil\
\ge\ \left\lceil\frac{n}{a^2-a+1}\right\rceil .
$$
Pairwise disjointness separates different $\beta$'s, and right cancellation
gives uniqueness within each translate. Hence whenever
$n>(b-1)(a^2-a+1)$, a $b$-element subset of $B$ supplies the second
factor for this $A$. Tao gives the covering argument in the right-translate
orientation. Rodgers and Sahay obtain $N/|UU^{-1}|$ in the proof of their
left-translate bound. Take $U=A^{-1}$ and invert the translates.
Hooshmand and Kabenyuk state the ceiling bound for the minimum size of a
maximal right subfactor, attributing it to Hooshmand (2023).
[Tao, Lemma 3.6, arXiv v3, p. 7](https://arxiv.org/pdf/math/0601431v3#page=7) ·
[Rodgers–Sahay, Lemma 5 and proof, arXiv v1, p. 7](https://arxiv.org/pdf/2506.14219v1#page=7) ·
[Hooshmand–Kabenyuk, §2.1, arXiv v1, p. 3](https://arxiv.org/pdf/2610.39463v1#page=3) ·
[Hooshmand (2023), bibliographic record](https://doi.org/10.1080/00927872.2023.2168685)

### The two lower bounds

Assume $a,b\le n$ and $ab<(4/\sqrt3)\sqrt n$. If either size is one,
use the identity singleton for that factor and any subset of the other size.
For sizes at least two it suffices to treat $a\le b$. A solution for the
reversed sizes gives a solution via $(S,T)\mapsto(T^{-1},S^{-1})$, since
inversion reverses the order of multiplication and preserves equality of
products.

For $2\le a\le b$, the identities
$$
(a-1)b^2-(b-1)a^2=(b-a)((a-1)(b-1)-1)\ge0
$$
and
$$
3a^4-16(a-1)(a^2-a+1)
=(a-2)^2\bigl(3(a-2)^2+8(a-2)+8\bigr)\ge0
$$
give
$$
\frac{(b-1)(a^2-a+1)}{a^2b^2}
\le \frac{(a-1)(a^2-a+1)}{a^4}
\le \frac3{16}.
$$
Equality occurs at $a=b=2$. Thus $(b-1)(a^2-a+1)\le 3a^2b^2/16<n$,
and the maximal-packing bound applies. Since $n\ge1$, every
$0<c<4/\sqrt3$ replaces the weak hypothesis $ab\le c\sqrt n$ by the
strict bound used here.

For the display with no separate size hypotheses, $0<c<2$ gives
$ab<2\sqrt n\le n+1$, using $(\sqrt n-1)^2\ge0$. Integrality gives
$ab\le n$, hence $a,b\le n$ because both are positive. The feasible-size
argument applies since $2<4/\sqrt3$.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37571#issuecomment-7312416593)

## Falsifier

- For every $c\ge 2$, take $G$ trivial and $(a,b)=(1,2)$. Then
  $2\le c\sqrt1$, and the size-two factor is impossible.
- With the feasible-size hypotheses, for every $c\ge4/\sqrt3$ take
  $G=C_3$ and $a=b=2$. Then $a,b\le3$ and $4\le c\sqrt3$, while
  four ordered pairs cannot inject into a set of size three.

## Evidence

The public proof derives both intervals and the size-one and size-three
obstructions. The public settlement marks the registered mathematical event
proved under the same arbitrary-subset quantifiers.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37571#issuecomment-7312416593) ·
[Public settlement](https://github.com/the-omega-institute/trureturing/issues/37571#issuecomment-7312417162)

The source review recorded a successful one-thread standalone check on
Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
It checked both interval equivalences over finite groups in Lean's
`Type`, using `Finset` witnesses and `Set.InjOn` for multiplication.
The endpoint groups were `PUnit` and `Multiplicative (ZMod 3)`. The
reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
This is scratch Lean evidence.

## Triage

Theorem-level written settlement for the arbitrary-subset reading of the
one displayed problem, with a sharp comparison under the additional
feasible-size hypotheses.

## ASSUMED-UNVERIFIED

The journal wording, numbering, page locators and symmetry conventions
remain unverified from its full text. In arXiv v1, §2 assumes inverse
closure for $S,T,U$, while the local Problem 6 setup uses subsets of
$G$, and Lemma 3.3 gives the same fibre test for nonempty subsets in
the abelian setting. The conclusions apply to the arbitrary-subset
display. [§2, p. 3](https://arxiv.org/pdf/2512.17110v1#page=3) ·
[Lemma 3.3, p. 10](https://arxiv.org/pdf/2512.17110v1#page=10) ·
[Problem 6, p. 20](https://arxiv.org/pdf/2512.17110v1#page=20)

Problem 7 asks for an asymptotically sharp threshold with $e$ excluded
from the factors. Its Cayley-matrix sentence invokes symmetric factors.
For the simple undirected Cayley interpretation in Theorem 2.5, the target
$U=ST$ must also be symmetric and omit $e$. For example, in
$C_2=\{e,g\}$ the pair $S=T=\{g\}$ is symmetric and identity-free
with injective multiplication, but $ST=\{e\}$. Problem 7 and the
inverse-closed reading of Problem 6 remain separate from this settlement.
[Problem 7, p. 21](https://arxiv.org/pdf/2512.17110v1#page=21) ·
[Theorem 2.5, p. 4](https://arxiv.org/pdf/2512.17110v1#page=4)

The bounded literature review located earlier packing bounds and found
neither exact interval in the sources it screened. Publication priority
remains undetermined.
[Source and related literature](../Library/AdjacencyProduct/hermanmiraftab2025cayleyfactorization.md)
