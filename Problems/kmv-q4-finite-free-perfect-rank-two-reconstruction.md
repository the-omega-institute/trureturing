---
slug: kmv-q4-finite-free-perfect-rank-two-reconstruction
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result
---

# Rank-two reconstruction from maximal-ideal reductions

## Problem

Question 4 in §2.2.1 of Ivan Kaygorodov, Cándido Martín González and Antonio
Viruel's survey asks, “Do the reductions $E/\mathfrak m E$ at maximal ideals
determine $E$?” The proposition here is the finite free perfect rank-two
restriction of that sentence. For every commutative ring $R$ and every pair
$A,B$ of perfect evolution algebras free of rank two over $R$, suppose that
$A/\mathfrak m A$ and $B/\mathfrak m B$ are isomorphic by a multiplicative
$R/\mathfrak m$-linear equivalence for every maximal ideal $\mathfrak m$ of
$R$. The proposition asserts that $A$ and $B$ are then isomorphic by a
multiplicative $R$-linear equivalence. A natural basis has zero mixed products
between distinct basis vectors. Perfection means that the products span the
module. The finite local condition belongs to the witness. [Question 4](https://arxiv.org/html/2610.22248v1#Thmquestion4)

## Motivation

The example tests reconstruction over a finite local ring. Its residue
multiplication loses a nilpotent coefficient that changes the existence of a
nonzero idempotent in the original algebra.

## Gap

The general reconstruction question already has a negative answer as a
consequence of Cabrera Casado, Martín Barquero and Martín González,
arXiv:2204.08410, §4.2 and Theorem 1(2). Over the local domain
$D=\mathbb Z_{(3)}$, their two-cycle algebras $A_{2,4}$ and $A_{2,1}$ are
perfect since both parameters are units. Their quotient products at the
unique maximal ideal agree since $4\equiv1\bmod 3$. The two isomorphism
conditions would require $1/4$ or $1/16$ to be a cube of a unit of $D$.
Their $2$-adic valuations are $-2$ and $-4$, so neither is even a rational
cube. The domain theorem supplies this prior obstruction. The finite local
witness below has a nonzero nilpotent coefficient and lies outside that
theorem's domain hypothesis. [Theorem 1(2)](https://arxiv.org/html/2204.08410v1#Thmtheorem1) · [Published version](https://doi.org/10.1007/s10801-022-01196-1)

## Route

Take $R=\mathbb F_3[\varepsilon]/(\varepsilon^2)$. On the free module with
basis $e,f$, extend $e^2=f$, $f^2=te$ and $ef=fe=0$ bilinearly for each
$t\in\{1,1+\varepsilon\}$. Both parameters are units, so the squares span.
For each maximal ideal $\mathfrak m$, coordinate reduction identifies the
actual quotient by $\mathfrak m R^2$ with $(R/\mathfrak m)^2$. The quotient
multiplication on representatives is the image of their original product.
Since every maximal ideal contains $\varepsilon$, the tables coincide in
these quotients and the identity preserves their products.

The algebra at $t=1$ has the nonzero idempotent $(1,1)$. At
$t=1+\varepsilon$, an idempotent $(x,y)$ satisfies $y=x^2$ and
$x=(1+\varepsilon)x^4$. If the constant coefficient of $x$ vanishes,
then $x^2=0$ and both coordinates vanish. Otherwise $x$ is a unit and the
second equation gives $1=(1+\varepsilon)x^3$. The $\varepsilon$-coefficient
of every cube vanishes in characteristic three, while the constant
coefficient of $x^3$ is nonzero. Taking $\varepsilon$-coefficients gives a
contradiction. A multiplicative linear equivalence preserves nonzero
idempotents, so these two algebras are inequivalent.

## Falsifier

The witness requires the two structures to be perfect with actual natural
bases, the products to agree on the actual quotients at every maximal ideal,
and the idempotent obstruction to hold for arbitrary multiplicative linear
equivalences. Failure of any of these conditions invalidates this witness.

## Evidence

The frozen declaration `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result`
has type `¬ claim`. The proof constructs the finite local witness and verifies
its nonzero square-zero element. The live obstruction uses the
nonzero-idempotent distinction over the dual numbers.

## Triage

The finite free perfect rank-two reconstruction proposition is refuted,
with a counterexample over a finite nonreduced local ring. The nonfree
definition, perfection with natural-basis uniqueness, and category questions
remain outside the scope of this result.

## ASSUMED-UNVERIFIED

Publication priority for this exact finite local example remains unverified.
The scope of the literature screen is recorded in [issue #35449](https://github.com/the-omega-institute/trureturing/issues/35449).
