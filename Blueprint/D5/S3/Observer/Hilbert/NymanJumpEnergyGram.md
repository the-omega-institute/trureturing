# Arithmetic Gram form of the Nyman divisor jumps

## Abstract

The complete Nyman divisor-jump energy equals a finite arithmetic quadratic form.

For a complex coefficient vector c of length N and a positive integer m, J_m(c) is the sum of c_i over 1 <= i <= N with i dividing m, divided by m.

**Theorem 1.1 (Complete jump energy).**

$$\forall N\in \mathbb{N}, \forall c\in \mathbb{C}^{N}, \sum_{m=1}^{\infty}\lvert J_{m}(c)\rvert^{2}=\frac{\pi^{2}}{6}\sum_{i=1}^{N}\sum_{j=1}^{N}\frac{\Re(\overline{c_{i}}c_{j})}{\operatorname{lcm}(i,j)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanJumpEnergyGram.jump_energy_eq_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding the jump norm squared gives a finite sum over ordered pairs of source indices. Each pair contributes the real part of the product of the conjugated first coefficient and the second coefficient whenever both indices divide m. The common support is the positive multiples of their least common multiple.

Reindexing the inverse-square series on that support by positive integers gives the Basel sum divided by the squared least common multiple. Every pair series converges, so their finite sum yields the complete energy. For N=0 both sides vanish.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanJumpEnergyGram.jump_energy_eq_gram`
- Dependency: [D5/S3/Observer/Hilbert/BalazardReciprocalCells](BalazardReciprocalCells.md)
