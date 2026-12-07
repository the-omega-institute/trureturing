# Sharp Stability of Integer Phase Readouts

## Abstract

The inverse matrix's maximum absolute row sum gives the sharp recovery factor on a finite phase torus.

Use the unit-period additive circle with its geodesic distance in turns. The distance between tuples is the maximum coordinate distance. An integer matrix acts by taking the integer-weighted sum of the input phases in each row.

**Theorem 1.1 (The integer inverse acts on phase tuples).**

$$\forall x,\quad B(Ax) = x$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.readout_leftInverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integer square matrices A and B on the same finite index type, assume BA is the identity. The variable x ranges over every phase tuple. The quotient map commutes with addition and integer scalar multiplication. Lift a phase tuple to a real vector, apply the two matrices and use their product identity before projecting. With the reverse product identity, the same law makes every observed tuple attainable.

**Theorem 1.2 (The maximum absolute row sum is the least recovery factor).**

$$\begin{gathered}K = \min\quad \{c \mid 0\leq c \land \forall x,y, d(x, y)\leq c d(Ax, Ay)\}\\0<n \Rightarrow \forall y, t, 0<t\leq\frac{1}{2\max(1, K)} \Rightarrow \exists x, d(Ax, Ay)=t \land d(x, y)=Kt\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.sharp_inverse_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume BA is the identity. Finite square integer matrices are directly finite, so AB is also the identity. Write K for the maximum absolute row sum of B and n for the size of the index type. The first line states that K is the least element of the displayed set. The second line gives exact attainment at each positive observed distance in the displayed range about any reference tuple y when n is positive. All tuple variables range over the phase torus, and c and t range over the reals.

Lift each observed difference to its shortest real representative. Applying the integer inverse gives a lift of the input difference. The real matrix infinity norm bounds its maximum coordinate norm, and projection to the torus can only decrease that norm.

In positive dimension, choose a row with maximal absolute sum and a vector of coordinate signs for that row, taking the positive sign at zero entries. Scale the vector by t. The stated range keeps both the scaled vector and its image under the inverse in the closed half-turn interval in every coordinate. The chosen row attains the norm bound. Apply the inverse to the projected vector and add y to obtain x. Distances are invariant under translation, and the readout preserves addition. In dimension zero the row supremum and the least nonnegative factor are zero.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.readout_leftInverse`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.sharp_inverse_bound`
