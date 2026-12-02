# Sharp rotation gaps at odd denominator products

## Abstract

A congruence obstruction bounds the normalized rotation gap. An integral recurrence attains the cap bound along an unbounded family of planar rotations.

**Definition 1.1 (Arithmetic squared gap).**

Lean statement: `D5/S3/Geometry/Distances/PellRotationSeparation.gap`

*Formalization.* `D5/S3/Geometry/Distances/PellRotationSeparation.gap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural denominator factors m,n and scalar magnitude c, the rational squared gap is four times (2mn minus c squared) divided by mn.

**Definition 1.2 (Gaussian rotation coordinates).**

Lean statement: `D5/S3/Geometry/Distances/PellRotationSeparation.turn`

*Formalization.* `D5/S3/Geometry/Distances/PellRotationSeparation.turn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a nonzero Gaussian spinor a+bi the cosine and sine of its planar rotation are (a squared minus b squared)/(a squared plus b squared) and 2ab/(a squared plus b squared).

**Definition 1.3 (Squared Frobenius distance).**

Lean statement: `D5/S3/Geometry/Distances/PellRotationSeparation.frobeniusSq`

*Formalization.* `D5/S3/Geometry/Distances/PellRotationSeparation.frobeniusSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two planar rotation matrices repeat each cosine and sine difference twice in their squared Frobenius distance.

**Definition 1.4 (Silver-ratio coordinate pair).**

Lean statement: `D5/S3/Geometry/Distances/PellRotationSeparation.pair`

*Formalization.* `D5/S3/Geometry/Distances/PellRotationSeparation.pair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Begin at (1,0). Each step sends (a,b) to (2a+b,a).

**Theorem 1.5 (The cap bound, its equality test and an unbounded attaining family).**

$$\left(\forall D \in N,\; \forall m \in N,\; \forall n \in N,\; \forall c \in N,\; \left(\left(m \le D \land n \le D\right) \land \left(\operatorname{Odd}\left(m \cdot n\right) \land c \cdot c \le 2 \cdot m \cdot n\right)\right) \Rightarrow \left(\frac{4}{D \cdot D} \le \frac{4}{m \cdot n} \land \left(\frac{4}{m \cdot n} \le \operatorname{gap}\left(m, n, c\right) \land \left(\operatorname{gap}\left(m, n, c\right) = \frac{4}{D \cdot D} \Leftrightarrow \left(m = D \land \left(n = D \land c \cdot c + 1 = 2 \cdot D \cdot D\right)\right)\right)\right)\right)\right) \land \left(\forall j \in N,\; \forall a \in Z,\; \forall b \in Z,\; \forall d \in Z,\; \forall z \in Z,\; \left(\operatorname{pair}\left(j\right) = (a,b) \land \left(d = a \cdot a + b \cdot b \land z = a \cdot a + 2 \cdot a \cdot b - b \cdot b\right)\right) \Rightarrow \left(j + 1 \le d \land \left(\operatorname{Odd}\left(d\right) \land \left(\left(a \cdot a - 2 \cdot a \cdot b - b \cdot b\right) \cdot \left(a \cdot a - 2 \cdot a \cdot b - b \cdot b\right) = 1 \land \left(z \cdot z + 1 = 2 \cdot d \cdot d \land \operatorname{frobeniusSq}\left(\operatorname{turn}\left(a, b\right), \operatorname{turn}\left(a + b, a - b\right)\right) = \frac{4}{d \cdot d}\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/PellRotationSeparation.sharp_odd_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd mn the integer 2mn is two modulo four, while a square is zero or one modulo four. Every admissible nonnegative defect is therefore at least one. Equality in the cap bound requires unit defect and saturation of both denominator factors. This gives the negative Pell equation.

Along the integral recurrence the determinant of (a,b) and (a+b,a-b) changes sign at each step. Its square stays one. The second spinor has twice the squared norm of the first, and the squared Frobenius distance of their adjoints is four divided by the squared cap. The resulting caps start at 1, 5, 29 and 169.

The verified arithmetic implication takes the two odd denominator factors and scalar norm constraint as inputs. The explicit witnesses are rotations in one plane. Extending the arithmetic minimum to arbitrary rational three-dimensional rotations also requires the quaternion denominator and factorization arguments.

## References

- Truth anchor: `D5/S3/Geometry/Distances/PellRotationSeparation.frobeniusSq`
- Truth anchor: `D5/S3/Geometry/Distances/PellRotationSeparation.gap`
- Truth anchor: `D5/S3/Geometry/Distances/PellRotationSeparation.pair`
- Truth anchor: `D5/S3/Geometry/Distances/PellRotationSeparation.sharp_odd_cap`
- Truth anchor: `D5/S3/Geometry/Distances/PellRotationSeparation.turn`
