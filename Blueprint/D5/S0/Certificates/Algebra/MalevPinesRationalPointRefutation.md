# Malev–Pines Conjecture 13 on Rational Points

## Abstract

The image of the RPS square map on the rational points over the field of seven elements lies in a proper Zariski closed subset.

**Definition 1.1 (points).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Points`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Points` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The free coordinate space has basis (1, P, R, S).

**Definition 1.2 (basis-vector).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisVector`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

A coordinate basis vector has one in its own slot.

**Definition 1.3 (basis-product).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisProduct`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The basis is idempotent, 1 is the unit, and the unordered mixed products are PR = P, PS = S, and RS = R.

**Definition 1.4 (product).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.product`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.product` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The product extends the basis table bilinearly. It is commutative, and the bracketings (PR)S and P(RS) give S and P respectively.

**Definition 1.5 (trace).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.trace`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.trace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The trace sums the four coordinates and is multiplicative.

**Definition 1.6 (monomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Monomial`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Monomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

A bracketed monomial is a variable or a binary product of bracketed monomials.

**Definition 1.7 (degree).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.degree`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.degree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The degree counts variable occurrences.

**Definition 1.8 (evaluate-monomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evalMonomial`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evalMonomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Substitute the input for each variable and evaluate each binary multiplication in order.

**Definition 1.9 (bracketed-polynomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.BracketedPolynomial`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.BracketedPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The polynomial is a finite coefficient combination of bracketed monomials.

**Definition 1.10 (evaluate).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evaluate`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Sum the scaled evaluations of the monomials.

**Definition 1.11 (homogeneous).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Homogeneous`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Homogeneous` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

All monomials in the support have a common degree.

**Definition 1.12 (coefficient-sum).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.coefficientSum`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.coefficientSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Sum the coefficients of the monomials.

**Definition 1.13 (point-to-prime).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.pointToPrime`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.pointToPrime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

A point maps to the kernel of its coordinate polynomial evaluation.

**Definition 1.14 (rational-zariski).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.rationalZariski`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.rationalZariski` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The topology induced by the map to the prime spectrum has precisely the common zero sets of coordinate polynomials as its closed sets.

**Definition 1.15 (zero-set).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.zeroSet`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.zeroSet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Every polynomial in the given family vanishes at the point.

**Definition 1.16 (claim).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.claim`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Over every coefficient field, each homogeneous one-variable polynomial with nonzero coefficient sum has dense image in the rational-point Zariski topology.

**Definition 1.17 (square-polynomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.squarePolynomial`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.squarePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Over the field of seven elements, the monomial (XX) has coefficient one and degree two.

**Definition 1.18 (trace-polynomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.tracePolynomial`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.tracePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Sum the four coordinate variables.

**Definition 1.19 (separating-polynomial).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Q`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Q` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

Take the fourth power of the trace polynomial minus the trace polynomial.

**Definition 1.20 (excluded-point).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.threeRock`

*Formalization.* `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.threeRock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The rock coordinate is three and the others are zero.

**Theorem 1.21 (Refutation on rational points).**

Lean statement: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/malev-pines-conjecture-13-rational-points` (refuted) by `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"malev-pines-conjecture-13-rational-points","declaration_gid":"D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sergey Malev and Coby Pines (2020). *The images of non-associative multilinear polynomials evaluated on the rock, paper, scissors algebra*. DOI: [10.22405/2226-8383-2020-21-4-129-139](https://doi.org/10.22405/2226-8383-2020-21-4-129-139). URL: <https://arxiv.org/abs/2006.04517v1>.

*Commentary.*

The output trace of a square is the square of the input trace. In the field of seven elements every scalar square is fixed by fourth power. Thus Q vanishes throughout the image and takes the value one at 3R. Its proper closed zero set contains the closure of the image.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.BracketedPolynomial`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Homogeneous`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Monomial`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Points`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.Q`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisProduct`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.basisVector`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.coefficientSum`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.degree`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evalMonomial`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.evaluate`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.pointToPrime`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.product`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.rationalZariski`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.squarePolynomial`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.threeRock`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.trace`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.tracePolynomial`
- Truth anchor: `D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.zeroSet`
