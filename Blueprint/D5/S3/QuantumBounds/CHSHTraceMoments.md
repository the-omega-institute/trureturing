# Odd CHSH Trace Moments

## Abstract

Cyclicity of the ordinary matrix trace cancels positive commutator powers in odd CHSH moments and reduces every odd trace moment to the trace of the CHSH matrix.

Let S be the four-term CHSH matrix on the product of two finite complex index spaces. Write K and L for Alice's and Bob's setting commutators. The area term C is minus their Kronecker product. All traces are ordinary complex matrix traces. The exponents r and k are natural numbers. Either index space may be empty.

**Theorem 1.1 (Mixed odd CHSH traces vanish).**

$$A_{0}^{2}=I \land A_{1}^{2}=I\quad\Rightarrow\quad\operatorname{Tr}(S^{2r+1}C^{k+1})=0$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHTraceMoments.trace_odd_pow_mul_area_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume Alice's two matrices square to the identity. Bob's matrices are arbitrary. For natural r and k, let R be the odd CHSH power and let P and Q be K and L acting on their own tensor factors. P anticommutes with S and therefore with R. P and Q commute, their product is minus C, and P commutes with C. For T equal to R Q C to the kth power, the two products P T and T P are opposites. Their traces agree by cyclicity.

**Theorem 1.2 (Every odd CHSH trace is determined by the first trace).**

$$A_{0}^{2}=I \land A_{1}^{2}=I \land B_{0}^{2}=I \land B_{1}^{2}=I\quad\Rightarrow\quad\operatorname{Tr}(S^{2r+1})=4^{r}\,\operatorname{Tr}(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHTraceMoments.trace_odd_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Now assume all four matrices square to the identity. For each natural r, substitute the Landau square identity into the next odd power. The mixed trace with one copy of C vanishes, so the next odd trace is four times the previous one. The recurrence starts at the trace of S.

## References

- Truth anchor: `D5/S3/QuantumBounds/CHSHTraceMoments.trace_odd_pow`
- Truth anchor: `D5/S3/QuantumBounds/CHSHTraceMoments.trace_odd_pow_mul_area_pow`
- Dependency: [D5/S3/QuantumBounds/CHSHSectorMultiplicity](CHSHSectorMultiplicity.md)
- Dependency: [D5/S3/QuantumBounds/LandauIdentity/Involutions](LandauIdentity/Involutions.md)
