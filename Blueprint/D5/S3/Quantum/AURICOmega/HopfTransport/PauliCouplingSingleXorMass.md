# The largest mass at one XOR label

## Abstract

Two prescribed Pauli marginals determine an attained maximum for the mass of one XOR label.

**Theorem 1.1 (The sharp bound from the paired marginal masses).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass.sharp_single_xor_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass.sharp_single_xor_mass` (`✓ std3`). ∎

*Citation.* David A. Levin; Yuval Peres (2017). *Markov Chains and Mixing Times, Second Edition*. DOI: [10.1090/mbk/107](https://doi.org/10.1090/mbk/107). URL: <https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf>.

*Commentary.*

Fix an XOR label t and two nonnegative four-label marginals p and r with the same total mass. The greatest possible mass at t among joint tables with those marginals is the sum over i of the smaller of p(i) and r(i XOR t). Some joint table attains the sum.

Relabel the columns by XOR with t to bring the selected entries onto the diagonal. Each matched entry is bounded by both its row and column mass. Put the smaller mass on the diagonal and distribute the remaining mass by the product of the two residual marginals, divided by their common total. At every label at least one residual is zero, so this product adds no diagonal mass. When the residual total is zero, the matched diagonal alone supplies the table.

For normalized marginals this is the classical maximal coupling bound after relabeling, as in Levin and Peres, Markov Chains and Mixing Times, second edition, Proposition 4.7, pp. 50–52. The formal statement also handles equal non-unit totals and the zero-mass case.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass.sharp_single_xor_mass`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal](PauliCouplingUnequal.md)
