# Three-label Pauli circulation and total-variation diameter

## Abstract

With three Pauli labels in the marginals, an XOR output leaves at most one circulation parameter.

**Theorem 1.1 (An interval of joint tables at fixed XOR output).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fourth label has zero mass in both marginals, so the fourth row and column vanish. Orient the remaining triangle as 0 to X to Y to 0. The three paired edge masses are q(X), q(Z) and q(Y). Write t for the oriented imbalance on the last edge. The first two oriented imbalances are t plus the marginal difference at 0 and t minus the marginal difference at Y. Halving a paired mass plus or minus its imbalance recovers its two cells. At each vertex, the marginal sum minus both incident masses is twice the diagonal. Nonnegative diagonals and the three edge constraints give exactly the stated interval. Equal total input and output mass fixes the identity output as the remaining diagonal mass.

**Theorem 1.2 (The endpoints attain the full diameter).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_diameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_diameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six directed entries change by half the circulation difference in absolute value. The diagonal stays fixed. Total variation is half the entrywise absolute sum, so it is three halves of the circulation distance. The endpoint tables are both feasible and attain the interval width multiplied by three halves.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_diameter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_fiber_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal](PauliCouplingUnequal.md)
- Dependency: [D5/S3/TotalVariation/Pinsker](../../../TotalVariation/Pinsker.md)
