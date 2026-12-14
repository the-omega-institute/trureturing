# Exact native circle populations at small primes and by address base

## Abstract

Exact native circle populations at small primes and by address base.

[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901) and [author's inert-prime proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).

**Theorem 1.1 (The first moment forces two).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.two_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.two_onset` (`✓ std3`). ∎

*Citation.* loning (2026). *Exact native-circle moments by address base*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528>.

*Commentary.*

Native speeds have odd denominators. The exact mean forces an even count. One strictly interior speed gives a degree-zero population.

**Theorem 1.2 (The second moment forces three).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.three_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.three_onset` (`✓ std3`). ∎

*Citation.* loning (2026). *Exact native-circle moments by address base*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528>.

*Commentary.*

The second target moment 55/192 forces the factor three. The explicit 64-address population has the exact mean and avoids that factor.

**Theorem 1.3 (Base powers and the population gcd).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.radix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.radix_iff` (`✓ std3`). ∎

*Citation.* loning (2026). *Exact native-circle moments by address base*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528>.

*Commentary.*

Given a positive population, a positive power of the base is feasible exactly when every prime divisor of the population gcd divides the base. Under that condition every sufficiently large power is feasible. The statement uses the gcd of the actual exact native populations. [Additive closure argument](https://github.com/the-omega-institute/trureturing-requests/issues/1562#issuecomment-7432850570).

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.radix_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.three_onset`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations.two_onset`
- Dependency: [D5/S3/Quantum/AURICOmega/NativeClock/PrimeLocalCircle](PrimeLocalCircle.md)
- Dependency: [D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation](../OctarconNativeCubicPopulation.md)
