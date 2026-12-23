# The integer domain of chiral Hurwitz multiplication

## Abstract

The integer domain of each left or right Hurwitz half-unit step is the even-sum lattice.

**Theorem 1.1 (A chiral step is integral exactly on the even-sum lattice).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.integerOutput_iff_evenSum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.integerOutput_iff_evenSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Modulo two, every coordinate of the doubled product equals the sum of the input coordinates. When the sum is even, dividing all four coordinates by two gives the integer output.

**Theorem 1.2 (Every integer output stays in the even-sum lattice).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.evenSum_of_integerOutput`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.evenSum_of_integerOutput` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In either chiral multiplication, the four columns of the doubled matrix have pairwise dot product zero and entries of magnitude one. Each pair of columns differs in two signs, so their sums share one even residue modulo four. An even input coordinate sum therefore gives an even output coordinate sum after division by two.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.evenSum_of_integerOutput`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzChiralParity.integerOutput_iff_evenSum`
