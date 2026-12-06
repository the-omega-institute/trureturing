# A clock revival forced by three prescribed times

## Abstract

Three complex clock-coherence observations at the boundary force unit fringe visibility at a fifth elapsed-time step.

**Definition 1.1 (Stationary clock moments).**

Lean statement: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.moment`

*Formalization.* `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.moment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One step of proper time s multiplies each of three energy levels by a unit complex phase u. A level with angular frequency ω has u = exp(−iωs). The kth normalized path coherence μk is the weighted sum of the kth powers of these phases. Its modulus gives the balanced two-path fringe visibility. Zych, Costa, Pikovski and Brukner derive the clock overlap in equations (3)–(5) of arXiv:1105.4531.

**Definition 1.2 (Imperfect visibility at the fifth step).**

Lean statement: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.claim`

*Formalization.* `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The paths have proper times 0, s and 3s. Let c be the positive value satisfying 5c²=1. Matching scalar pinching up to path phases gives |μ₁|=|μ₂|=c and μ₁μ₂=cμ₃. The last relation retains the triangle phase. The proposed counterexample is a clock with three positive populations summing to one that meets these conditions and has |μ₅| different from one.

**Theorem 1.3 (Full fifth-step visibility).**

Lean statement: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With only three energies the four-time moment matrix is singular. Shift the common energy origin so μ₁=c. The triangle relation then gives μ₂=μ₃=q. The determinant and |q|=c force q=−c. For φ=(1+√5)/2 the nonnegative weighted average of the squared modulus of u³−φu²+φu−1 vanishes, so this cubic vanishes at every occupied phase. Multiplying by u²+φu+1 gives u⁵−1. All normalized phases therefore revive at the fifth step. Undoing the energy shift preserves visibility.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.claim`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.moment`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.result`
