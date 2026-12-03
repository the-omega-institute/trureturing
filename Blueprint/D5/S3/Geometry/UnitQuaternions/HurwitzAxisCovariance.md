# Two-step axis covariance of native Hurwitz addresses

## Abstract

After two independent native addresses, every diagonal second moment is positive for a nonzero input axis and zero for the zero axis. The squared matrix reading satisfies a sharp lower bound.

**Definition 1.1 (Real axis coordinates).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.Axis`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.Axis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An axis is a three-component real vector. I denotes the index set {0,1,2}. Its squared length S(v) is the sum of the three coordinate squares.

**Definition 1.2 (Quaternion action on axes).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.rotate`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.rotate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the axis as a pure imaginary quaternion and conjugate it by one of the eight Hurwitz addresses with positive scalar coordinate 1/2. The three imaginary coordinates form the rotated axis.

**Definition 1.3 (Uniform address average).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the readout over all eight choices of the three independent sign bits and divide by eight.

**Definition 1.4 (Independent repeated addresses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.iterate`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.iterate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At zero steps evaluate the observable on the original axis. At each new step rotate by a fresh uniformly chosen address and average. C(n,v,i,j) denotes the resulting expected product of the two selected coordinates.

**Definition 1.5 (One-step coordinate-square transfer).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.transfer`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a diagonal input vector w the i-th output is half the sum of the other two entries.

**Theorem 1.6 (A constant native observation).**

$$\operatorname{avgConst}\left(r\right) = r$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg_const` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real r the mean of the constant address observation r equals r. Here avgConst(r) is the average of the eight identical entries.

**Theorem 1.7 (Scaling an address observation).**

$$\operatorname{scaledMean}\left(r, f\right) = r \cdot \operatorname{avg}\left(f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real r and address function f, scaledMean(r,f) averages the pointwise products r times f(a). Distributivity over the eight terms gives r times the average of f.

**Theorem 1.8 (The first two coordinate moments).**

$$\forall v \in \mathit{Axis},\; \forall i \in I,\; \forall j \in I,\; \operatorname{C}\left(1, v, i, j\right) = \operatorname{delta}\left(i, j\right) \cdot \frac{\operatorname{S}\left(v\right) - \operatorname{coordinateSquare}\left(v, i\right)}{2} \land \operatorname{C}\left(2, v, i, j\right) = \operatorname{delta}\left(i, j\right) \cdot \operatorname{W}\left(v, i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.coordinate_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the formula coordinateSquare(v,i) is vᵢ², delta is the Kronecker delta, and W(v,i) = (S(v)+vᵢ²)/4. Both steps give zero off-diagonal second products. After one step the diagonal entry is (S(v)−vᵢ²)/2. After two it is W(v,i).

Expanding the eight quaternion conjugations gives the first identity. Applying the complement average again gives the second. For a coordinate axis, the one-step diagonal vanishes in its original direction, while after two steps every entry is at least one quarter of its squared length.

**Definition 1.9 (Two-step diagonal weight).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.weight`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

W(v,i) denotes one quarter of the total squared length plus the i-th coordinate square, with both terms inside the numerator.

**Definition 1.10 (Bilinear matrix reading).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.reading`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.reading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real three-by-three matrix D, the scalar reading on axes x and y is the sum over i and j of xᵢ Dᵢⱼ yⱼ.

**Definition 1.11 (Mean squared reading with retained addresses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.observed`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.observed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Draw two independent trigrams on each side and square the scalar reading before averaging. Pairing left and right addresses gives a 64-letter bilateral alphabet at each of the two steps, with 4096 equally likely address histories.

**Theorem 1.12 (The sharp squared-readout inequality).**

$$\forall D \in \mathit{Matrices},\; \forall v \in \mathit{Axis},\; \forall w \in \mathit{Axis},\; \operatorname{observed}\left(D, v, w\right) = \operatorname{weightedSquares}\left(D, v, w\right) \land \left(\frac{\operatorname{S}\left(v\right) \cdot \operatorname{S}\left(w\right) \cdot \operatorname{N}\left(D\right)}{16} \le \operatorname{observed}\left(D, v, w\right) \land \left(\exists B \in \mathit{Matrices},\; \exists x \in \mathit{Axis},\; \exists y \in \mathit{Axis},\; \operatorname{S}\left(x\right) = 1 \land \left(\operatorname{S}\left(y\right) = 1 \land \left(\operatorname{N}\left(B\right) = 1 \land \operatorname{observed}\left(B, x, y\right) = \frac{1}{16}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.two_step_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Matrices denotes all real three-by-three matrices. N(D) is the squared Frobenius norm. The function weightedSquares(D,v,w) is the sum over i and j of W(v,i) W(w,j) Dᵢⱼ². The normalized lower bound for unit axes is N(D)/16.

Independence allows the two covariance identities to be applied in sequence. Each weight is at least one quarter of the squared axis length. The lower constant is attained with both initial axes equal to the first coordinate vector and a single unit matrix entry in the second row and second column.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.Axis`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg_const`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.avg_scale`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.coordinate_moments`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.iterate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.observed`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.reading`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.rotate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.transfer`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.two_step_readout`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.weight`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
