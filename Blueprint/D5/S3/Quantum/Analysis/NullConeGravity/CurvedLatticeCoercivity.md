# The sharp curved torus lattice ratio

## Abstract

One of the two fundamental axes gives the greatest curvature-to-momentum ratio on the anisotropic integer lattice.

**Theorem 1.1 (A fundamental axis attains the lattice bound).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity.sharp_lattice_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity.sharp_lattice_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the horizontal squared momentum be its positive lattice scale times the sum of the squares of the first two integer coordinates. Let the vertical squared momentum be its positive scale times the square of the third. For a nonzero mode evaluate the polynomial four minus eleven times the vertical fraction plus eight times its square, and divide by the total squared momentum.

The sharp upper bound is the larger of four divided by the horizontal scale and one divided by the vertical scale. The corresponding fundamental axis attains it. Every mode with positive horizontal and vertical contributions has strict inequality.

The chord bound controls the angular weight. A positive horizontal or vertical squared momentum lies at least one lattice step from zero. Combining both gaps gives the stronger sum-of-squares bound, whose strict inequality for mixed modes excludes every oblique maximizer. The experiment uses the ratio to bound the reduced metric kinetic form.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity.sharp_lattice_bound`
