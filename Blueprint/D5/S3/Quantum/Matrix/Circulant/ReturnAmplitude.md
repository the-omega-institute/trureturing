# Diagonal entries of circulant matrix exponentials

## Abstract

Diagonal entries of circulant matrix exponentials

**Theorem 1.1 (exp diagonal entry).**

Lean statement: `D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude.exp_diagonal_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude.exp_diagonal_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n, a complex row b indexed by the residues modulo n, a complex scalar c and any residue u, the u,u entry of exp(c times circulant(b)) equals the sum of exp(c times the Fourier transform of b at j) over all residues j, divided by n. The proof uses unitarity and the circulant spectral identity, then the squared modulus 1/n of each entry of the normalized Fourier matrix.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude.exp_diagonal_entry`
- Dependency: [D5/S3/Quantum/Dynamics/PolygonalFourierCouplings](../../Dynamics/PolygonalFourierCouplings.md)
