# Exact trace collision factorization and all-prime critical zero multiplicity

## Abstract

Golden trace and prime-scaled critical square fibres

**Theorem 1.1 (Trace collision factorization over a commutative ring).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.trace_collision_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.trace_collision_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a commutative ring R let u, ui, v, vi be elements with u times ui and v times vi each one. Multiplying the trace difference (u + ui) minus (v + vi) by uv gives (u−v)(uv−1). The specified inverses are hypotheses, so the proof uses no field assumption or totalized division. The identity is a polynomial rearrangement using the two inverse equations.

**Theorem 1.2 (Unit separation implies regular trace injectivity).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.regular_trace_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.regular_trace_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the same commutative-ring inverse setting, assume the element uv−1 is a unit. If the two traces u+ui and v+vi are equal, then u=v. The trace collision factorization gives (u−v)(uv−1)=0 and unit cancellation proves the equality, even when the residue algebra has zero divisors. This is the injectivity step for a fixed noncritical residue branch of the norm-one golden model, not a native identification or finite enumeration of such a branch.

**Theorem 1.3 (Critical trace-square numerator from the norm equation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_trace_square`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_trace_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any commutative ring R, assume the norm equation U squared minus five times V squared equals one and t=2U−2. Then the numerator (t+2)^2−4 equals 20V^2. No invertibility of twenty is required for this polynomial identity. Interpreting the quotient by twenty as a chart requires separately that p is odd and p is not five and that the scalar sign neighbourhood admits the stated unit cancellation; those are written orbit arguments, not hypotheses or additional claims of this theorem.

**Theorem 1.4 (Exact divisibility threshold for all prime-scaled squares).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.pow_prime_dvd_scaled_square`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.pow_prime_dvd_scaled_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a natural prime and s, e, z be arbitrary natural numbers. The divisibility of p^e times z squared by p^s is equivalent to the divisibility of z by p^floor((s−e+1)/2), with truncated natural subtraction. In the saturated case s≤e this latter divisor is one. Otherwise cancel the factor p^e and use prime factorization to compare twice the valuation with s−e; z=0 is handled separately. The prime p can be two, three, five, or any other prime, because the statement is only an integral scaled-square threshold.

**Theorem 1.5 (Exact critical zero-fibre count on a finite prime-power chart).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_zero_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_zero_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a natural prime and s,e,h be natural numbers with s≤e+h. Sample the complete finite interval Fin(p^h), using its natural value z. The number of samples satisfying p^s dividing p^e z squared is p^(h−floor((s−e+1)/2)). The threshold identifies exactly the multiples of p^floor((s−e+1)/2); division by that power gives an explicit bijection with the complete initial interval of the claimed length. This includes saturated and trivial input cases and has no restriction that p be odd.

For the written fixed-golden orbit at odd p different from five, g=phi^4, r is the order modulo p, d is the coefficientwise valuation of g^r−1, D=min(d,s) and h=s−D. The norm-one critical branch has V ranging over multiples of p^D, and the sign-chart numerator divided by twenty is V squared. Substituting e=2D into the proven finite interval formula yields the written central multiplicity p^(h−ceil(max(0,s−2D)/2)). The hypothesis s≤e+h holds since e+h=s+D. The actual branch decomposition, sign-chart bijection, nonzero critical counts, complete regular-coset multiplicity, Fibonacci rank-depth identification and combined trace histogram remain written-level mathematics; this module does not formalize them. It does not identify a physical marked carrier or settle Wall–Sun–Sun prime existence.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_trace_square`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.critical_zero_card`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.pow_prime_dvd_scaled_square`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.regular_trace_injective`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram.trace_collision_factor`
