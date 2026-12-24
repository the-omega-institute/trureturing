---
slug: cummings-da-silva-2026-question-2-18
bibkey: cummingsdasilva2026substitution
doi: null
url: https://arxiv.org/abs/2612.22507v1
triage: theorem
motivation_gids:
  - D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeInitialSocle.coefficientIdeal_eq_of_simple_socle_at_minimalPrimes
  - D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents.minimalPrime_degreeRees_fullDimension_incidence
---

# Equal-radical coefficient ideals in Question 2.18

## Problem

Mike Cummings and Sergio Da Silva pose Question 2.18 in
*Applications of geometric vertex decomposition allowing substitution*.

> Suppose that we modify Definition 2.13 by removing the Condition (ii).
> Let $I\subseteq R$ be unmixed and assume there is a variable $y$ that
> yields a geometric vertex decomposition allowing substitution
>
> $$\mathrm{in}_y(I)=C_{y,I}\cap(N_{y,I}+\langle y^d\rangle)$$
>
> such that (a) this decomposition is degenerate with
> $\sqrt{C_{y,I}}=\sqrt{N_{y,I}}$, and, (b) $C_{y,I}$ and $N_{y,I}$
> satisfy this modified version of Definition 2.13.
>
> Does this guarantee that $C_{y,I}=N_{y,I}$?

The ring has finitely many variables over an arbitrary field. The exponent
$d$ is positive, and the coefficient ideals come from a $y$-compatible
Gröbner basis as in Definition 2.7.
[Question 2.18](https://arxiv.org/html/2612.22507v1#S2.E18)

## Motivation

The degree-initial socle theorem reduces coefficient equality to simple
socles at the minimal primes of the coefficient quotient. The Rees component
incidence theorem supplies the comparison with a minimal component of the
special fiber needed to obtain those socles recursively.

## Gap

The recursive hypothesis must supply self-injectivity at each minimal
prime of the coefficient quotient even when condition (ii) is absent.
Clause (b) names the ambient ideals, and Definition 2.13(i) recurses on
their contractions to the coefficient ring. Each reading needs its own
bridge to the coefficient quotient.
[Tier 1 preregistration](https://github.com/the-omega-institute/trureturing/issues/45928)

## Route

Split off $y$ to write the ambient ring as $A[y]$. Under this isomorphism
the original-ring initial ideal becomes the degree-initial ideal. The
coefficient ideals are polynomial extensions of the two ideals in $A$.
The generators with degree zero occur among all leading coefficients,
so the constant coefficient ideal is contained in the other.

Induct on the modified recursion to obtain self-injectivity at all
minimal primes. The base for variable powers reduces to the least
selected exponent at every variable. At a recursive step, a minimal
prime of the initial quotient sees a polynomial branch or a branch
truncated by $y^d$. The affine height formula and unmixedness give the
common component dimension for Rees incidence. Lift self-injectivity
through the regular parameter, localize, and descend along the
Laurent extension. In the ambient reading descend self-injectivity
and unmixedness through the polynomial extension as well.

## Falsifier

A counterexample would satisfy the initial-ideal equation, original
unmixedness, equality of radicals, and the modified recursion for both
ideals in either reading of clause (b), while the ambient coefficient
ideals differ. Example 2.17(c) has equal radicals and unequal coefficient
ideals, but the authors identify the missing recursive condition on
$N_{y,I}$ for their original recursion.
[Example 2.17](https://arxiv.org/html/2612.22507v1#S2.E17)

## Evidence

The settlement is
`D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result`.
Its single statement accepts either pair of recursive hypotheses and
concludes equality in the original ring. Its induction retains
unmixedness and includes the zero ideal, the unit ideal, and the
variable-power bases. The prior compiled result covers the same two
readings.
[Compiled result on the preregistration](https://github.com/the-omega-institute/trureturing/issues/45928#issuecomment-7894565803)

## Triage

### What the settlement shows

Proved by `CummingsDaSilva218.result`. Under either reading, the
constant coefficient quotient has a simple socle at every minimal prime.
The local socle obstruction then forces equality. The proof of equality
uses the recursion on the constant coefficient ideal, and the source
statement supplies the recursion on both ideals. The proof accommodates
any distinguished variable and every positive substitution exponent.
Its conclusion concerns the equal-radical case in Question 2.18.

## ASSUMED-UNVERIFIED

Literature priority outside the preregistration's bounded comparison remains
unverified. The formal settlement proves the equality asked in Question
2.18. The liaison and other structural consequences in the paper are
outside this settlement's statement.
