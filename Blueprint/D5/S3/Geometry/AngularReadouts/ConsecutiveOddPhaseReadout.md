# Sharp phase recovery from three consecutive odd windings

## Abstract

Three consecutive odd windings have sharp metric recovery factor m and minimum integer row cost equal to the smallest odd integer at least m.

Write T for the unit additive circle ℝ/ℤ, [r] for the phase represented by a real lift r, and ‖x‖ for the distance of a phase from zero in turns.

**Definition 1.1 (Maximum observed norm).**

$$\forall m \in \mathbb{N}, \forall x \in T, D(m, x)=\max(\Vert (2m-1)x \Vert , \Vert (2m+1)x \Vert , \Vert (2m+3)x \Vert )$$

*Formalization.* `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.readoutNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

D(m,x) is the largest of the three circle norms. The multiplier 2m − 1 uses natural subtraction, which agrees with integer subtraction for every positive index.

**Theorem 1.2 (Readings at the extremal phase).**

$$\begin{aligned}&\forall m \in \mathbb{N}, 0<m \Rightarrow \forall x \in T, x=[\frac{m}{2m+1}] \Rightarrow\\&\quad x\neq 0 \land \Vert x \Vert =\frac{m}{2m+1} \land \\&\quad (\Vert (2m-1)x \Vert , \Vert (2m+1)x \Vert , \Vert (2m+3)x \Vert )=(\frac{1}{2m+1}, 0, \frac{1}{2m+1})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.extremal_phase_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the displayed lift the three real readings differ from the integers m − 1, m, m + 1 by 1/(2m + 1), zero, and −1/(2m + 1), respectively. The lift and all residuals lie within a half turn of zero.

**Theorem 1.3 (Equality phases for indices at least two).**

$$\begin{aligned}&\forall m \in \mathbb{N}, 2\leq m \Rightarrow \forall x \in T,\\&\quad \Vert x \Vert =mD(m, x) \Leftrightarrow x=0 \lor x=[\frac{m}{2m+1}] \lor x=-[\frac{m}{2m+1}]\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.phase_eq_iff_of_two_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive shortest radius r below a half turn, three errors of size at most r/m force the rounded integers into arithmetic progression because their integer second difference has magnitude less than one. The common difference must be one. The outer errors then force r at least m/(2m + 1), and comparison with the middle error forces equality at that radius. The left reading has norm one half at a half-turn input, giving a strict bound there.

**Theorem 1.4 (Equality radii with the unit winding).**

$$\forall x \in T, \Vert x \Vert =D(1, x) \Leftrightarrow \Vert x \Vert =0 \lor \Vert x \Vert =\frac{1}{4} \lor \Vert x \Vert  \in [\frac{1}{3},\frac{1}{2}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.unit_winding_phase_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first reading is the input phase. Both remaining norms must be at most the input radius. In the half-turn interval, intersecting the nearest-integer intervals for the third and fifth windings gives the displayed radii, including both endpoints of the closed interval.

**Theorem 1.5 (Least global metric factor).**

$$\forall m \in \mathbb{N}, 0<m \Rightarrow m=\min \{C \in \mathbb{R} \mid 0\leq C \land \forall x \in T, \Vert x \Vert \leq CD(m, x)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.sharp_inverse_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The minimum ranges over all nonnegative real factors valid at every circle phase. For indices at least two, the rounded-lift argument excludes a smaller observed norm at any positive radius. For index one, the first winding gives the bound directly. The nonzero phase above attains it.

**Theorem 1.6 (Unique minimum row for an odd index).**

$$\begin{aligned}&\forall h \in \mathbb{N}, \forall u, v, w \in \mathbb{Z},\\&\quad (2(2h+1)-1)u+(2(2h+1)+1)v+(2(2h+1)+3)w=1 \land \lvert u \rvert +\lvert v \rvert +\lvert w \rvert =2h+1\\&\quad \Leftrightarrow (u, v, w)=(h+1, 0, -h)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.odd_minimizing_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer row, put S = u + v + w and T = w − u. The row equation is (2m + 1)S + 2T = 1. The cost bounds |T| and the equation makes S odd. With cost m and m odd, the only possibility is S = 1 and T = −m. The cost then forces the middle coefficient to vanish.

**Theorem 1.7 (Three minimum rows for a positive even index).**

$$\begin{aligned}&\forall h \in \mathbb{N}, 0<h \Rightarrow \forall u, v, w \in \mathbb{Z},\\&\quad (2(2h)-1)u+(2(2h)+1)v+(2(2h)+3)w=1 \land \lvert u \rvert +\lvert v \rvert +\lvert w \rvert =2h+1\\&\quad \Leftrightarrow (u, v, w)=(h, 1, -h) \lor (u, v, w)=(h+1, -1, 1-h) \lor (u, v, w)=(-h-1, 0, h)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.even_minimizing_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With cost m + 1, the only possibilities are S = 1 and T = −m, or S = −1 and T = m + 1. In the first case the absolute row sum and the sum equation leave the two rows with middle coefficient of magnitude one. In the second case they force the middle coefficient to vanish.

**Theorem 1.8 (Least integer reconstruction cost).**

$$\forall m \in \mathbb{N}, 0<m \Rightarrow 2\lfloor \frac{m}{2}\rfloor +1=\min \{\lvert u \rvert +\lvert v \rvert +\lvert w \rvert  \mid u, v, w \in \mathbb{Z}, (2m-1)u+(2m+1)v+(2m+3)w=1\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.minimum_integer_row_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weighted row sum is one. Since all windings are odd, the row cost is odd. The bound on |w − u| in terms of the cost and the sum equation exclude costs below m. The displayed rows attain the least odd cost at least m in both parities.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.even_minimizing_rows`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.extremal_phase_readings`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.minimum_integer_row_cost`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.odd_minimizing_row`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.phase_eq_iff_of_two_le`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.readoutNorm`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.sharp_inverse_factor`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout.unit_winding_phase_eq_iff`
