---
slug: gravel-panario-thomson-even-dimensional-unicyclic-permutations
bibkey: gravel2019unicyclic
doi: 10.1007/s12095-019-00384-4
url: https://arxiv.org/abs/1809.03551v3
triage: theorem
motivation_gids:
  - D5/S0/Asymptotics/WeightedProbability/PermutationMultiplicity.hz_perm
---

# Even-dimensional compositions in Gravel–Panario–Thomson Conjecture 1

## Problem

Claude Gravel, Daniel Panario and David Thomson state Conjecture 1 in §4.1 of *Unicyclic strong permutations*.

> If $n$ is even, then the composition $\sigma=\sigma_{n-1}\cdots\sigma_0$ is not unicyclic.

The construction applies to every positive even integer $n$, every irreducible $Q\in\mathbb F_2[X]$ of degree $n$ and every $b\in\mathbb F_2^n$, including $b=0$. Such a $Q$ is automatically monic. Put $q=2^n$ and $K=\mathbb F_2[X]/(Q)$. Polynomial division gives each residue class exactly one representative of degree less than $n$, so the coefficient map $\iota(a)=[\sum_{i=0}^{n-1}a_iX^i]$ is a bijection and $|K|=q$. With $\beta=\iota(b)$ common to every round, set

$$
s_k(x)=(x+\beta)^{q-2^k-1}\quad (0\le k<n),
\qquad s=s_{n-1}\circ\cdots\circ s_0.
$$

In coefficients the rounds are $\sigma_k=\iota^{-1}\circ s_k\circ\iota$. Equation (3) applies $\sigma_0$ first. Conjugation preserves cycle lengths, so Definition 1, property P2, asks whether $s$ has a single cycle on all $q$ field elements. [Definition 1, p. 2](https://arxiv.org/pdf/1809.03551v3#page=2) · [Construction, pp. 3–4](https://arxiv.org/pdf/1809.03551v3#page=3) · [Conjecture 1, p. 12](https://arxiv.org/pdf/1809.03551v3#page=12)

## Motivation

Fixed points and nontrivial cycles both contribute to a permutation's cycle structure. The motivating frozen result, `PermutationMultiplicity.hz_perm`, uses the nontrivial cycle type and the number of fixed points in the class-size normalization. Here cycle lengths give a different invariant, the sign, which can exclude a full cycle without computing the entire decomposition. [Frozen module](../D5/S0/Asymptotics/WeightedProbability/PermutationMultiplicity.lean)

## Gap

The paper gives the squaring relation between rounds in Remark 1 and reports a finite search in §4.1. To establish the conclusion uniformly one must use the relation on the entire field, extract a sign obstruction for the prescribed composition and handle dimension two, where the sign alone is consistent with a full cycle. [Remark 1, p. 5](https://arxiv.org/pdf/1809.03551v3#page=5) · [Conjecture and reported searches, p. 12](https://arxiv.org/pdf/1809.03551v3#page=12)

## Route

Let $F(x)=x^2$, $T_\beta(x)=x+\beta$, and $J(x)=x^{-1}$ for $x\ne 0$ with $J(0)=0$. All three maps are bijections. For $F$, squaring is injective in characteristic two and the field is finite. For $y=x+\beta\ne0$, the identity $y^{q-1}=1$ gives

$$
y^{q-2^k-1}=(y^{-1})^{2^k}.
$$

The two sides also agree at $y=0$, since $q-2^k-1\ge 2^{n-1}-1\ge1$ and $J(0)=0$. Thus $s_k=F^k\circ J\circ T_\beta$ on all of $K$.

Write $n=2h$. For $0\le j<h$, Remark 1 gives $s_{2j+1}=F\circ s_{2j}$. Multiplicativity of sign then gives

$$
\operatorname{sgn}(s_{2j+1}\circ s_{2j})
=\operatorname{sgn}(F)\operatorname{sgn}(s_{2j})^2
=\operatorname{sgn}(F).
$$

Grouping the $h$ adjacent pairs in the given order yields $\operatorname{sgn}(s)=\operatorname{sgn}(F^h)$.

For $h\ge2$, put $r=2^h$, so $q=r^2$. The map $F^h(x)=x^r$ has square equal to the identity, since $x^q=x$ on $K$. Its fixed points are zero and the solutions of $x^{r-1}=1$ in $K^\times$. The multiplicative group is cyclic of order $(r-1)(r+1)$. In terms of a generator $g$, the solutions $g^j$ are exactly those with $r+1\mid j$, giving $r-1$ nonzero fixed points. The remaining $r^2-r$ points lie in transpositions, of which there are $(r/2)(r-1)$. Since $4\mid r$, this number is even. Hence $s$ has sign $+1$. A single $q$-cycle has sign $(-1)^{q-1}=-1$, which rules out such a cycle.

For $n=2$, the exponents are $2$ and $1$, and the composition is $s(x)=(x+\beta)^2+\beta$. It fixes the distinct elements $\beta$ and $\beta+1$. More precisely, it is conjugate by $T_\beta$ to squaring, which fixes exactly $0$ and $1$ and exchanges the other two field elements. This also rules out a full cycle.

## Falsifier

A counterexample would give a positive even $n$, a monic irreducible binary polynomial of degree $n$, and a common perturbation whose orbit under the rounds in equation (3) has length $2^n$ from some starting point. The proof excludes this by sign for $n\ge4$ and by the displayed fixed points for $n=2$.

## Evidence

The argument establishes the all-parameter statement in arXiv v3. The conjecture and squaring relation are due to Gravel, Panario and Thomson. The candidate recorded in the original issue uses translation, Frobenius and extended inversion. Pairing adjacent rounds gives the proof above. The independent scratch Lean check and its local replay cover both the abstract finite-field result and the literal quotient/coefficient endpoint with the given round order and full-set cycle condition. The repository deliverables are the written proof and source note. [Original issue #37242](https://github.com/the-omega-institute/trureturing/issues/37242) · [Source note](../Library/Algebra/gravel2019unicyclic.md)

## Triage

Theorem. The conclusion concerns the prescribed composition in positive even dimensions. The separate odd-dimensional Conjecture 2 and properties P1 and P3 lie outside this argument. [arXiv v3, §4.1](https://arxiv.org/pdf/1809.03551v3#page=12)

## ASSUMED-UNVERIFIED

The proof has no extra mathematical hypothesis. The journal body and parts of the subsequent literature were unavailable in full. The exact journal numbering and priority for the all-parameter proof remain undetermined. [Source note and literature scope](../Library/Algebra/gravel2019unicyclic.md)
