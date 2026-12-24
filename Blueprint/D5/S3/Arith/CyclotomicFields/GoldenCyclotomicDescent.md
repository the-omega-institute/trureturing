# Golden cyclotomic Kummer descent

## Abstract

Golden cyclotomic Kummer descent

**Theorem 1.1 (Multiplicative cyclic norm).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursive cyclic norm preserves products.

**Theorem 1.2 (Quotients of cyclic norms).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_div`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same norm preserves quotients.

**Theorem 1.3 (Powers in cyclic norms).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm commutes with natural powers.

**Theorem 1.4 (Norm commutes with the generator).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_commute`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This identifies the norm of a transformed element with its transformed norm.

**Theorem 1.5 (Coboundary telescoping).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm of a generator quotient is the endpoint quotient.

**Theorem 1.6 (Fixed cyclic norm).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the action closes at the specified period, its norm is fixed by the generator.

**Theorem 1.7 (Correcting cocycle has norm one).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.ratio_norm_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.ratio_norm_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If fixed torsion is trivial, a Kummer correcting cocycle has norm one.

**Theorem 1.8 (Invariant class descends).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.invariant_class_descends`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.invariant_class_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit cyclic Hilbert 90 hypothesis, every invariant power class has a fixed representative.

**Theorem 1.9 (Tame exponent eliminates fixed torsion).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_fixed_torsion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_fixed_torsion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit Bezout identity for the tame exponent gives trivial fixed torsion.

**Theorem 1.10 (Explicit tame torsion correction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_torsion_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_torsion_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A Bezout exponent supplies the inverse cocycle correction inside torsion.

**Theorem 1.11 (Fixed root descends).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.fixed_root_descends`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.fixed_root_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction produces a root fixed by the generator, proving injectivity of the restriction on power classes.

**Theorem 1.12 (Tame invariant Kummer descent).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_invariant_class_descends`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_invariant_class_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The descent combines the tame exponent obstruction with cyclic Hilbert 90 as an explicit hypothesis.

**Theorem 1.13 (Abelian radical obstruction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.commuting_tame_forces_radical_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.commuting_tame_forces_radical_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two commuting automorphisms that fix a power cannot move its root under the stated tame and torsion-fixing hypotheses. This is a local algebraic core, not a formal number-field class-field theorem.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.commuting_tame_forces_radical_fixed`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_commute`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_div`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_fixed`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_mul`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_pow`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.cyclicNorm_ratio`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.fixed_root_descends`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.invariant_class_descends`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.ratio_norm_one`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_fixed_torsion`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_invariant_class_descends`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent.tame_torsion_correction`
