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

$$\begin{gathered}K = \min\quad \{c \mid 0\leq c \land \forall x,y, d(x, y)\leq c d(Ax, Ay)\}\\0<n \Rightarrow (\exists x,\quad0<d(Ax, 0) \land d(x, 0)=K d(Ax, 0))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.sharp_inverse_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume AB and BA are both the identity. Write K for the maximum absolute row sum of B and n for the size of the index type. The first line states that K is the least element of the displayed set. In the second line, the observed distance to zero uses the zero observation. That line gives an attaining tuple when the index type is nonempty. All tuple variables range over the phase torus, and c ranges over the reals.

Lift each observed difference to its shortest real representative. Applying the integer inverse gives a lift of the input difference. The real matrix infinity norm bounds its maximum coordinate norm, and projection to the torus can only decrease that norm.

In positive dimension, choose a row with maximal absolute sum and a vector of coordinate signs for that row, taking the positive sign at zero entries. Multiply the vector by a positive scalar small enough that it and its image under the inverse have all coordinates in the closed interval from minus one half to one half. The chosen row attains the norm bound. Applying the inverse to the projected vector gives an input whose observation is the projected vector. This input and zero attain the recovery factor at positive observed distance. In dimension zero the row supremum and the least nonnegative factor are zero.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.readout_leftInverse`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.sharp_inverse_bound`
