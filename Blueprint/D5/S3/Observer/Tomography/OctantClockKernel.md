# What eight octant clocks determine

## Abstract

Sampling a quadratic clock at rest and at the eight corners of a cube determines its drift, spatial trace and mixed coefficients. Two axis samples complete the calibration.

**Definition 1.1 (Differences in laboratory coordinates).**

Lean statement: `D5/S3/Observer/Tomography/OctantClockKernel.Coefficients`

*Formalization.* `D5/S3/Observer/Tomography/OctantClockKernel.Coefficients` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use ten real coefficients. One gives the difference at rest, three form the linear drift, and six determine a symmetric three-dimensional spatial form.

**Definition 1.2 (The squared-rate difference).**

Lean statement: `D5/S3/Observer/Tomography/OctantClockKernel.rate`

*Formalization.* `D5/S3/Observer/Tomography/OctantClockKernel.rate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At velocity v the reading is the rest difference plus twice the inner product of drift and v, minus the spatial quadratic form on v. Each off-diagonal entry contributes twice the product of the corresponding coordinates.

**Definition 1.3 (Rest and the eight signed velocities).**

Lean statement: `D5/S3/Observer/Tomography/OctantClockKernel.octantDark`

*Formalization.* `D5/S3/Observer/Tomography/OctantClockKernel.octantDark` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This predicate requires zero difference at rest and at every triple whose coordinates independently take either s or its negative.

**Definition 1.4 (The invisible diagonal changes).**

Lean statement: `D5/S3/Observer/Tomography/OctantClockKernel.traceFreeDiagonal`

*Formalization.* `D5/S3/Observer/Tomography/OctantClockKernel.traceFreeDiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rest, drift and all mixed entries vanish. The three diagonal entries sum to zero.

**Theorem 1.5 (The kernel and its recovery by two coordinate probes).**

$$\forall c \in \mathit{Coefficients},\; \forall s \in \mathit{Reals},\; s \ne 0 \Rightarrow \left(\left(\operatorname{octantDark}\left(c, s\right) \Leftrightarrow \operatorname{traceFreeDiagonal}\left(c\right)\right) \land \left(\left(\operatorname{octantDark}\left(c, s\right) \land \left(\operatorname{rate}\left(c, s, 0, 0\right) = 0 \land \operatorname{rate}\left(c, 0, s, 0\right) = 0\right)\right) \Leftrightarrow \left(\operatorname{traceFreeDiagonal}\left(c\right) \land \left(\operatorname{xx}\left(c\right) = 0 \land \left(\operatorname{yy}\left(c\right) = 0 \land \operatorname{zz}\left(c\right) = 0\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/OctantClockKernel.octant_clock_kernel_and_two_axis_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonzero s, agreement at rest and all eight corners is equivalent to a traceless spatial diagonal difference. Adding the two coordinate probes at (s,0,0) and (0,s,0) forces every coefficient difference to vanish. The algebra holds for real coefficients regardless of signature. Applying it to squared proper-time readings requires a common coordinate system and timelike observations.

Read the constant term at rest. Weight the eight corner differences by the sign of a chosen coordinate and sum to isolate that drift component. Weight by a product of two signs to isolate the corresponding mixed entry. The unweighted sum gives the spatial trace once the constant term is known. Conversely, changing the diagonal by a triple of sum zero changes no corner reading because the three squared coordinates agree there.

Along the first coordinate axis the remaining reading difference is minus the first diagonal change times the square of s. The second axis determines the second diagonal change in the same way. Their sum determines the third through the trace condition.

## References

- Truth anchor: `D5/S3/Observer/Tomography/OctantClockKernel.Coefficients`
- Truth anchor: `D5/S3/Observer/Tomography/OctantClockKernel.octantDark`
- Truth anchor: `D5/S3/Observer/Tomography/OctantClockKernel.octant_clock_kernel_and_two_axis_recovery`
- Truth anchor: `D5/S3/Observer/Tomography/OctantClockKernel.rate`
- Truth anchor: `D5/S3/Observer/Tomography/OctantClockKernel.traceFreeDiagonal`
