---
slug: dewitt-keith-rank-parity-conjecture-one
bibkey: dewittkeith2025twosizes
doi: 10.48550/arXiv.2507.13566
url: https://arxiv.org/abs/2507.13566v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne
---

# DeWitt–Keith Conjecture 1

## Problem

DeWitt and Keith state Conjecture 1 on page 8 of Section 5 in arXiv:2507.13566v1.

> Conjecture 1. For λ = (λ₁ᵐ¹, λ₂ᵐ²), let rk(λ) be Dyson’s rank and let rk₂(λ) = λ₁ + λ₂ − 2m₁ − m₂. Then it holds for (A, B) ∈ {(16, 14), (36, 30), (72, 42), (196, 70), (252, 114)} that the numbers of partitions of An + B into two part sizes with rk₂(λ) odd, or even, are both divisible by 4. For Dyson’s rank the same claim holds except for 16n + 14.

In the source's decreasing size convention, write a > b > 0 and m,k > 0, with weight am+bk. The two ranks are a-m-k and a+b-2m-k. Each parity is the integer remainder modulo two. The parameter n ranges over all natural numbers.

## Motivation

The conjecture refines Keith’s unrefined congruences in Theorems 1 and 5 of arXiv:1502.00366v4 into parity classes.

## Gap

The source conjecture and the literature screen are recorded in preregistration [#39495](https://github.com/the-omega-institute/trureturing/issues/39495). The checked author records, arXiv source, journal abstract, and citing paper did not provide a settlement.

## Route

At weight $N=2M$ with $M$ odd, conjugation gives the proposed-even count $E_2$ from EOEE, OEOE and OEEO. Size doubling bijects OEOE with the disjoint union of two subclasses. The EOOE subclass has first product $am\equiv2\pmod4$ and $a\ne 2b$, and the OEEO subclass has second product $bk\equiv2\pmod4$. Conjugation takes the EOOE subclass to the tuples with $a,b,m,k$ all odd, $m\ne k$ and $m+k\equiv2\pmod4$. The exact count is twice the size of this all-odd domain plus four times the size of the OEEO subclass. Modulo four, $E_2$ therefore equals twice the number of fixed points of the reordered size–multiplicity swap on that domain.

Assume $s^2+t^2\ne 2M$ for all natural numbers $s,t$. This excludes the diagonal fixed points $(m,k)=(a,b)$, whose weight would be $a^2+b^2$. Each remaining fixed point has $(m,k)=(b,a)$ and corresponds to a positive factor pair $a>b$ with $ab=M$. For odd factors, $a+b\equiv2\pmod4$ holds exactly when $M\equiv1\pmod4$. Thus each unequal factor pair contributes one fixed point for $M\equiv1\pmod4$, and the fixed-point count is zero for $M\equiv3\pmod4$. The same no-two-squares premise excludes square $M$, so twice the number of unequal factor pairs equals the divisor count $d(M)$. Hence $E_2\equiv d(M)\pmod4$ for $M\equiv1\pmod4$ and $E_2\equiv0\pmod4$ for $M\equiv3\pmod4$.

At $16n+14$, the residues $N\equiv6\pmod8$ and $M\equiv3\pmod4$ give the no-two-squares premise and the proposed-even congruence. On each of the other four progressions, $M=pq$ with $p\equiv3\pmod4$ prime, $p\nmid q$ and $q$ nonsquare. The prime $p$ occurs to exponent one in $2M$, which supplies the no-two-squares premise. Both $d(M)=2d(q)$ and $\sigma_1(M)=(p+1)\sigma_1(q)$ are divisible by four.

Conjugation gives $E_D=2|EOEO|+|OEEO|$ for the Dyson-even count and $E_2=2|OEOE|+|OEEO|$. Lemma 9 then gives $E_D-E_2=2(|EOEO|-|OEOE|)=\sigma_1(M)-d(M)$, where $\sigma_1(M)$ is the sum of the positive divisors of $M$. This transfers the even congruence to Dyson’s rank on the four covered progressions. Positive representations of the half-weight by $x^2+2y^2$ control the total count, with residue obstructions at $16n+14$ and $196n+70$ and exact doubling of representation counts from $q$ to $3q$ on the three remaining progressions. Subtracting each even count from the total gives the corresponding odd count.

## Falsifier

A covered rank parity count with nonzero remainder modulo four for any natural n would refute the claim.

## Evidence

The Lean theorem `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne` proves the exact numbered claim by the universal count identities.

## Triage

Tier 1, external named conjecture. Admission basis for the result is open-problem-resolution, preregistered in issue 39495. The final application consumes the general count identities and five total congruences. All results are universally quantified, with finite residue checks internal to the proofs. The subsequent residue-zero observation remains a separate question.

## ASSUMED-UNVERIFIED

The 2026 journal version's full Section 5 and exhaustive citation-index availability were outside the verified public text scope.
