# Generating Numerator Product Preservation

## Abstract

Generating Numerator Product Preservation

**Definition 1.1 (Rising Pochhammer weight).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.weight`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The weight is (a)_k, the evaluation of the ascending Pochhammer polynomial at a.

**Definition 1.2 (Homogenized coefficient sum).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.homogeneous`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.homogeneous` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each k from zero to d, multiply the kth coefficient of q by X^k(1-X)^(d-k) and sum.

**Definition 1.3 (Generating numerator).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the homogenized coefficient sum at degree deg f to L_a(f).

**Definition 1.4 (Strictly negative complex-root predicate).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.StrictNegative`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.StrictNegative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each complex root has zero imaginary part and strictly negative real part.

**Definition 1.5 (Real-exponent binomial series).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formal series (1-X)^(-a) is the binomial series for exponent -a rescaled by -1.

**Definition 1.6 (Source generating series).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.weightedSeries`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/Numerator.weightedSeries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The nth coefficient is f(n) times (a)_n/n!, with one weight per index.

**Theorem 1.7 (Value at one).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_one`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0 and f nonzero, evaluation at one equals (a)_(deg f) times the leading coefficient of f.

**Theorem 1.8 (Nonzero numerator).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0 and f nonzero, the value at one is nonzero by positivity of the rising weight and the leading coefficient condition.

**Theorem 1.9 (Fractional linear transport of roots).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_root_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_root_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, f nonzero and z different from one, z is a root of the numerator exactly when z/(1-z) is a root of the Newton transform.

**Theorem 1.10 (Strict negatives and the closed Newton interval).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.strictNegative_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.strictNegative_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0 and f nonzero, strict negative roots of the numerator are equivalent to the closed interval condition for L_a(f) together with a nonzero numerator value at zero. The endpoint -1 has no finite inverse image.

**Theorem 1.11 (Real binomial coefficients).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real a and natural n, the nth coefficient of the formal binomial series is (a)_n/n!.

**Theorem 1.12 (Published generating series identity).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_series`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0 and any f, the source weighted series is the formal product of the constructed numerator and the binomial series of parameter a+deg f. The falling Pochhammer expansion gives this identity coefficientwise.

**Theorem 1.13 (Uniqueness in the source identity).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, a polynomial satisfies the defining weighted series identity if and only if it equals the constructed numerator. Multiplication by the inverse binomial series cancels the denominator series.

**Theorem 1.14 (Value at zero).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, the numerator value at zero equals f(0), by the constant coefficient of the generating series.

**Theorem 1.15 (Karp and Vishnyakova Open Problem 2).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/Numerator.openProblem2`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/Numerator.openProblem2` (`✓ std3`). ∎

*Resolves.* `Problems/karp-vishnyakova-2025-open-problem-2` (proved) by `D5/S3/Zeros/PochhammerDeformation/Numerator.openProblem2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"karp-vishnyakova-2025-open-problem-2","declaration_gid":"D5/S3/Zeros/PochhammerDeformation/Numerator.openProblem2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

For a>0 and nonzero real f and g, let wf, wg and wfg satisfy the source generating series identities with exponents a+deg f, a+deg g and a+deg f+deg g. If every complex root of wf and wg is strictly negative real, then wfg is nonzero and all its complex roots are strictly negative real. Uniqueness identifies the three numerators. The closed Newton interval theorem supplies product preservation and f(0)g(0) is nonzero. This establishes the claim in arXiv:2509.13897v1, Section 2.1, Open Problem 2.

## References

- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.StrictNegative`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.binomial_coeff`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.homogeneous`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_ne_zero`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_one`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_root_iff`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_series`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_unique`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.numerator_zero`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.openProblem2`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.strictNegative_iff`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.weight`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/Numerator.weightedSeries`
- Dependency: [D5/S3/Zeros/PochhammerDeformation/TwoFactor](TwoFactor.md)
