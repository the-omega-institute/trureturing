# Identification from finite packet energies

## Abstract

Moving packet approximation identifies the discrete square mean.

**Definition 1.1 (Approximation uniformly over sufficiently high fixed cutoffs).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Energy.PacketApproximation`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Energy.PacketApproximation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real sequence c and real-cutoff family p of real sequences, packet approximation means: for every epsilon>0 there is a real Vzero such that for every fixed real V>=Vzero, the root mean square of c-p(V) is eventually less than epsilon as the natural sample size tends to infinity. The eventual sample threshold may depend on epsilon and V.

**Theorem 1.2 (A two-cutoff norm squeeze).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_energy_squeeze`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_energy_squeeze` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a real sequence, p a real-cutoff family, T and ell real numbers, and L a real function. Assume packet approximation, convergence of the root mean square of p(V)-p(T) to L(V) for every real V>=T, and convergence of L(V) to ell as V tends to infinity. Then the root mean square of c-p(T) tends to ell. First fix V and pass to the sample-size limit; only afterward let V increase.

**Theorem 1.3 (The corresponding square-energy limit).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_square_energy_squeeze`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_square_energy_squeeze` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same packet approximation and finite-cutoff norm-limit hypotheses, the discrete square mean of c-p(T) tends to ell squared. The conclusion follows by squaring the norm limit.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Energy.PacketApproximation`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_energy_squeeze`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Energy.packet_square_energy_squeeze`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
