---
slug: sun-2015-conjecture-4-3-ii
bibkey: sun2019primitiveroots
doi: 10.48550/arXiv.1405.0290
url: https://arxiv.org/pdf/1405.0290v5#page=15
triage: theorem
motivation_gids:
  - D5/S3/Arith/FibonacciPythagoreanPerimeterRefutation.result
---

# Sun’s Conjecture 4.3(ii) on right triangles

## Problem

Zhi-Wei Sun states Conjecture 4.3(ii) on p. 15 of *New observations on
primitive roots modulo primes*, arXiv:1405.0290v5.

> (ii) For any prime p > 31, there exists a right triangle whose three sides are among
> 1, . . . , p − 1, and whose perimeter and area are quadratic residues modulo p.

In the theorem, $a,b$ are the legs and $c$ is the hypotenuse. A single
triple satisfies both residue conditions. [Versioned source](https://arxiv.org/pdf/1405.0290v5#page=15) · [Preregistration #45068](https://github.com/the-omega-institute/trureturing/issues/45068)

## Motivation

The same natural-number Pythagorean identity and perimeter sum occur in
the Fibonacci perimeter problem. Sun adds a modular condition on the
perimeter, a second one on the area, and a size constraint on all sides.
[Related perimeter theorem](../Blueprint/D5/S3/Arith/FibonacciPythagoreanPerimeterRefutation.md)

## Gap

OEIS A260960 records part (ii) as a conjecture. Wu and Ni prove the
primitive-root area result of part (i) for sufficiently large primes.
The bounded literature screen found no settlement of part (ii) in the
named sources or the returned search results.
[Library note](../Library/CharacterSums/sun2019primitiveroots.md)

## Route

At primes $p>41$, use $(6,8,10)$ if $\chi(6)=1$, or $(5,12,13)$
if $\chi(30)=1$, where $\chi$ is the Legendre character modulo $p$.
Otherwise $\chi(6)=\chi(30)=-1$, so $\chi(5)=1$. When $\chi(2)=1$,
the perimeter and area of $(9,40,41)$ have square classes $2\cdot5$
and $5$. When $\chi(2)=-1$, we have $\chi(3)=1$, and the perimeter and
area of $(16,30,34)$ have square classes $5$ and $3\cdot5$.

At $p=37$, use $(5,12,13)$, whose perimeter and area both reduce to
$17^2$. At $p=41$, use $(12,35,37)$, whose perimeter reduces to
$17^2$ and area to $13^2$.

## Falsifier

A prime $p>31$ at which every right triangle with sides in
$\{1,\ldots,p-1\}$ fails at least one of the two residue conditions
would falsify the conjecture.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| Every prime $p>31$ | Nat parameter $p$ with hypotheses `p.Prime` and `31 < p` |
| An integer right triangle with sides in the stated range | `∃ a b c : ℕ` with `0 < a`, `a < b`, `b < c`, `c < p`, and `a ^ 2 + b ^ 2 = c ^ 2` |
| Perimeter and area are quadratic residues modulo $p$ | Both `a + b + c` and `a * b / 2` cast to nonzero elements of `ZMod p` satisfying `IsSquare` |

The theorem also gives $c\le 41$ and verifies $2(ab/2)=ab$ in the naturals
before reduction. The legs can be ordered because equal positive integer
legs would make the hypotenuse their irrational $\sqrt{2}$ multiple.
[Theorem](../Blueprint/D5/S3/Arith/CharacterSums/SunConjecture43ii.md)

## Triage

The theorem proves part (ii) on its full prime range.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature screen remains unverified.
