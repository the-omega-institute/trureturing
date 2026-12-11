# Equatorial Lüders strength

## Abstract

In the binary unbiased Lüders qubit model with a known Z axis, one unknown post-unitary shared by both first outcomes and all inputs within each realization, and the same fixed rank-one orthogonal projector across realizations, the calibrated +X and +Y preparation tables determine the joint law of both outcomes on the equatorial disk.

**Theorem 1.1 (Calibrated first effects).**

$$\forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (b: \operatorname{Bool}), (\operatorname{PosSemidef}\left(\operatorname{root}\left(e, b\right)\right)) \land ((\operatorname{root}\left(e, b\right))^{*} \cdot \operatorname{root}\left(e, b\right) = \frac{1}{2} \cdot (1 + \operatorname{sign}\left(b\right) \cdot e \cdot \operatorname{qubitZ})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.root_effect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sign map takes true to +1 and false to −1. The branch operator is the diagonal positive square root of the corresponding Z effect.

**Theorem 1.2 (The equatorial branch).**

$$\forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (x: \mathbb{R}), \forall (y: \mathbb{R}), \forall (b: \operatorname{Bool}), \operatorname{root}\left(e, b\right) \cdot \operatorname{state}\left(x, y, 0\right) \cdot (\operatorname{root}\left(e, b\right))^{*} = \frac{1}{2} \cdot (\operatorname{state}\left(\operatorname{sqrt}\left(1 - (e)^{2}\right) \cdot x, \operatorname{sqrt}\left(1 - (e)^{2}\right) \cdot y, \operatorname{sign}\left(b\right) \cdot e\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.equatorial_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Bloch state has trace one. On the disk the branch scales its trace by one half, contracts both transverse coordinates by the same factor and replaces its Z coordinate with the signed strength.

**Theorem 1.3 (The joint Born law).**

$$\forall (P: \operatorname{QubitMatrix}), (\operatorname{RankOneReadout}\left(P\right)) \Rightarrow (\forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (U: \operatorname{QubitUnitary}), \exists (n: \operatorname{Axis}), (\operatorname{norm}\left(n\right) = 1) \land (((U)^{*} \cdot P \cdot U = \operatorname{blochMatrix}\left(1, n\right)) \land (\forall (x: \mathbb{R}), \forall (y: \mathbb{R}), ((x)^{2} + (y)^{2} \leq 1) \Rightarrow (\forall (b: \operatorname{Bool}), \forall (c: \operatorname{Bool}), \operatorname{joint}\left(P, e, U, x, y, 0, b, c\right) = \frac{1}{4} \cdot (1 + \operatorname{sign}\left(c\right) \cdot (\operatorname{sqrt}\left(1 - (e)^{2}\right) \cdot \operatorname{coord}\left(n, 0\right) \cdot x + \operatorname{sqrt}\left(1 - (e)^{2}\right) \cdot \operatorname{coord}\left(n, 1\right) \cdot y + \operatorname{sign}\left(b\right) \cdot e \cdot \operatorname{coord}\left(n, 2\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.equatorial_joint_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The joint weight is the real part of the Born trace pairing on the unnormalized branch. Pulling the fixed projector back through the common unitary produces a single unit axis for all probes and both branch labels.

**Theorem 1.4 (Realizing prescribed conditional means).**

$$\forall (P: \operatorname{QubitMatrix}), (\operatorname{RankOneReadout}\left(P\right)) \Rightarrow (\forall (m: \operatorname{Bool} \to \operatorname{Bool} \to \mathbb{R}), \forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow ((\exists (U: \operatorname{QubitUnitary}), \operatorname{table}\left(P, e, U\right) = m) \Leftrightarrow ((\operatorname{gap}\left(m, \operatorname{false}\right) = \operatorname{gap}\left(m, \operatorname{true}\right)) \land ((\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right) + \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right) \leq 1) \land (\exists (b: \operatorname{Bool}), (e)^{2} = \operatorname{squaredStrength}\left(\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right), \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right), b\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.table_strength_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The probe labels false and true denote positive X and positive Y. The table entries are conditional means of the second sign. The branch weights are one half, so they also determine the joint tables. The mean function averages the two branch means and the gap function takes their signed half-difference. Radius is the Euclidean norm of the two branch averages. The squaredStrength function chooses the minus root at false and the plus root at true. With t the squared strength and w the squared longitudinal readout coordinate, their product is the squared gap and (1−t)(1−w) is the squared radius. In the interior, divide the transverse coefficients by the contraction and the gap by the strength. At strength zero choose a longitudinal coordinate of square w. At strength one the transverse coefficients vanish, so choose a transverse vector of squared length 1−w. The resulting Bloch matrix and the fixed projector have the same Hermitian spectrum, giving a common unitary by spectral diagonalization.

**Theorem 1.5 (Admissible tables and the uniqueness boundary).**

$$\forall (P: \operatorname{QubitMatrix}), (\operatorname{RankOneReadout}\left(P\right)) \Rightarrow (\forall (m: \operatorname{Bool} \to \operatorname{Bool} \to \mathbb{R}), ((\exists (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \land (\exists (U: \operatorname{QubitUnitary}), \operatorname{table}\left(P, e, U\right) = m)) \Leftrightarrow ((\operatorname{gap}\left(m, \operatorname{false}\right) = \operatorname{gap}\left(m, \operatorname{true}\right)) \land (\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right) + \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right) \leq 1))) \land ((\operatorname{gap}\left(m, \operatorname{false}\right) = \operatorname{gap}\left(m, \operatorname{true}\right)) \Rightarrow ((\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right) + \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right) \leq 1) \Rightarrow ((\forall (e: \mathbb{R}), ((e \in \operatorname{Icc}\left(0, 1\right)) \land (\exists (U: \operatorname{QubitUnitary}), \operatorname{table}\left(P, e, U\right) = m)) \Leftrightarrow (\exists (b: \operatorname{Bool}), \operatorname{sqrt}\left(\operatorname{squaredStrength}\left(\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right), \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right), b\right)\right) = e)) \land (((\operatorname{sqrt}\left(\operatorname{squaredStrength}\left(\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right), \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right), \operatorname{false}\right)\right) = \operatorname{sqrt}\left(\operatorname{squaredStrength}\left(\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right), \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right), \operatorname{true}\right)\right)) \Leftrightarrow (\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right) + \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right) = 1)) \land ((\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right) + \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right) = 1) \Rightarrow (\forall (b: \operatorname{Bool}), \operatorname{sqrt}\left(\operatorname{squaredStrength}\left(\operatorname{radius}\left(\operatorname{mean}\left(m, \operatorname{false}\right), \operatorname{mean}\left(m, \operatorname{true}\right)\right), \operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right), b\right)\right) = \operatorname{sqrt}\left(\operatorname{abs}\left(\operatorname{gap}\left(m, \operatorname{false}\right)\right)\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.admissible_table_strengths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two probe gaps must agree. For radius r and absolute gap s, the remaining condition is r+s ≤ 1. The roots of the squared-strength quadratic lie in the unit interval and its discriminant is [1−(r+s)²][1−(r−s)²]. The strength fiber is the image of the two sign choices under the nonnegative square root. The boundary has one strength, the square root of s. The strict interior has two strengths. When r=s=0 the roots are 0 and 1.

**Theorem 1.6 (All equatorial probes share the same law).**

$$\forall (P: \operatorname{QubitMatrix}), (\operatorname{RankOneReadout}\left(P\right)) \Rightarrow (\forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (q: \mathbb{R}), (q \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (U: \operatorname{QubitUnitary}), \forall (V: \operatorname{QubitUnitary}), (\operatorname{table}\left(P, e, U\right) = \operatorname{table}\left(P, q, V\right)) \Rightarrow (\forall (x: \mathbb{R}), \forall (y: \mathbb{R}), ((x)^{2} + (y)^{2} \leq 1) \Rightarrow (\forall (b: \operatorname{Bool}), \forall (c: \operatorname{Bool}), \operatorname{joint}\left(P, e, U, x, y, 0, b, c\right) = \operatorname{joint}\left(P, q, V, x, y, 0, b, c\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.no_extra_equatorial_discrimination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two tables fix the signed transverse coefficients and signed gap. Equal data therefore give equal labeled joint probabilities throughout the calibrated equatorial disk, even for different strengths.

**Theorem 1.7 (The positive Z first marginal).**

$$\forall (P: \operatorname{QubitMatrix}), \forall (e: \mathbb{R}), (e \in \operatorname{Icc}\left(0, 1\right)) \Rightarrow (\forall (U: \operatorname{QubitUnitary}), \operatorname{joint}\left(P, e, U, 0, 0, 1, \operatorname{true}, \operatorname{false}\right) + \operatorname{joint}\left(P, e, U, 0, 0, 1, \operatorname{true}, \operatorname{true}\right) = \frac{1}{2} \cdot (1 + e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.positive_z_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing over the readout outcomes gives the positive first marginal on the positive Z state. This marginal is independent of the common unitary and separates all distinct strengths.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.admissible_table_strengths`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.equatorial_branch`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.equatorial_joint_law`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.no_extra_equatorial_discrimination`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.positive_z_marginal`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.root_effect`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.table_strength_iff`
- Dependency: [D5/S3/Quantum/FiniteDimensional](../../FiniteDimensional.md)
- Dependency: [D5/S3/Quantum/Information/ActualPureQubitGeometry](../../Information/ActualPureQubitGeometry.md)
