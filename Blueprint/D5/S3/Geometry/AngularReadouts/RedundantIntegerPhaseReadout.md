# Sharp inverse factors for redundant integer phase readings

## Abstract

A centered Bézout row gives the sharp inverse factor for two coprime phase readings. For the readings at multipliers 3, 5 and 7, the metric factor is 2 and the least integer row cost is 3.

Work on the unit additive circle ℝ/ℤ. Write [r] for the phase represented by r, and ‖x‖ for its distance to zero. The observations are integer multiples of a phase, with the maximum metric on the observations. Translation invariance and additivity reduce a comparison of two phases to the norm of their difference.

**Theorem 1.1 (Two positive coprime multipliers).**

$$\begin{aligned}&\exists u,v,\quad s=u-v,\quad pu+qv=1,\quad 2\lvert s \rvert \leq N,\quad \lvert u \rvert +\lvert v \rvert =\lvert s \rvert ,\\&\lvert s \rvert =\min \{\lvert a \rvert +\lvert b \rvert \mid pa+qb=1\},\\&\lvert s \rvert =\min \{C \mid 0\leq C \land \forall x, \Vert\Vert x \Vert\Vert \leq C\max(\Vert\Vert px \Vert\Vert ,\Vert\Vert qx \Vert\Vert )\},\\&w=[\frac{\lvert s \rvert }{N}]\neq 0,\quad \Vert\Vert w \Vert\Vert =\frac{\lvert s \rvert }{N},\quad \Vert\Vert pw \Vert\Vert =\Vert\Vert qw \Vert\Vert =\frac{1}{N}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout.coprime_pair_sharp_inverse_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take positive coprime natural numbers p and q, and put N = p + q. There exist integers u and v as displayed. The integer least element ranges over row costs with integer coefficients a and b. The real least element ranges over nonnegative real factors C whose bound holds for every circle phase x. The last line gives the attaining phase.

Shift any Bézout row along integer multiples of (q, −p) to center s = u − v modulo N. The positive multipliers and weighted sum one force the coefficients to have opposite signs or include zero, so the row cost is |s|. Every Bézout row recovers x from px and qx. The triangle inequality gives a metric bound with its absolute row sum as factor.

The identities ps = 1 − Nv and qs = Nu − 1 give readings [1/N] and [−1/N] at [s/N]. Centering gives input norm |s|/N. Negating the phase preserves the three norms, yielding the displayed positive representative. The row equation would force N to divide one if s were zero. Since N ≥ 2, the witness is nonzero and both observed norms equal 1/N. Its ratio forces the lower bound for every metric factor and hence for every integer row cost.

**Theorem 1.2 (Metric and integer recovery for multipliers 3, 5 and 7).**

$$\begin{aligned}&2=\min \{C \mid 0\leq C \land \forall x, \Vert\Vert x \Vert\Vert \leq C\max(\Vert\Vert 3x \Vert\Vert ,\max(\Vert\Vert 5x \Vert\Vert ,\Vert\Vert 7x \Vert\Vert ))\},\\&3=\min \{\lvert a \rvert +\lvert b \rvert +\lvert c \rvert \mid 3a+5b+7c=1\},\\&w=[\frac{2}{5}]\neq 0,\quad \Vert\Vert w \Vert\Vert =\frac{2}{5},\quad \Vert\Vert 3w \Vert\Vert =\frac{1}{5},\quad \Vert\Vert 5w \Vert\Vert =0,\quad \Vert\Vert 7w \Vert\Vert =\frac{1}{5}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout.three_five_seven_sharp_inverse_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first least element is over nonnegative real factors valid for every circle phase x. The second is over integer row costs with integer coefficients a, b and c. The phase w = [2/5] attains the metric factor.

For a nonzero phase use a shortest lift, negating it if necessary to obtain 0 < r ≤ 1/2. If all three observation norms were below r/2, the nearest integers a, b and c to 3r, 5r and 7r would satisfy the strict intervals 5r < 2a < 7r, 9r < 2b < 11r and 13r < 2c < 15r. The first forces a = 1 and 2/7 < r < 2/5. The second forces b = 2 and r > 4/11. The last then places c strictly between 2 and 3. At the attaining input, the real readings 6/5, 2 and 14/5 differ from integers by 1/5, 0 and −1/5.

An integer reconstruction row has 3a + 5b + 7c = 1. Its absolute row sum is odd by reduction modulo two. A row of cost one selects a single signed multiplier, which cannot equal one. The row (2, −1, 0) attains cost three.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout.coprime_pair_sharp_inverse_factor`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout.three_five_seven_sharp_inverse_factor`
