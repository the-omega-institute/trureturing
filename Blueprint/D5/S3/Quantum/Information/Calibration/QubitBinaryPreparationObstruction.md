# Two preparation labels do not determine the qubit metric

## Abstract

Binary preparation calibration, metric laws and affine data processing do not determine trace distance on the closed qubit Bloch ball.

Regula's Theorem 1 and equations (8)–(14) characterize trace distance with operations across finite dimensions. The result here concerns a different, fixed-carrier hypothesis: only two preparation labels and endomorphisms of the closed three-dimensional Bloch ball. It refutes uniqueness under those hypotheses and does not refute the source theorem. The carrier is the existing PiL2 EuclideanSpace over the real numbers indexed by Fin 3. No identification of all physical CPTP channels with this affine interface is part of the formal statement.

**Definition 1.1 (Euclidean Bloch coordinates).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Bloch`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Bloch` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

Bloch is EuclideanSpace over the reals indexed by Fin 3, with its Euclidean norm and real inner product. Coordinates zero and one are the first two Cartesian coordinates.

**Definition 1.2 (The closed state ball).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Ball`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Ball` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

Ball is the subtype of all Bloch vectors whose Euclidean norm is at most one. Boundary and interior points are both included.

**Definition 1.3 (The affine operation interface).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.BallMap`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.BallMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

BallMap consists of ambient real affine maps T from Bloch to Bloch together with the proof that T maps every point of Ball into Ball. The family contains the identity and is closed under composition. The quantifier covers all such maps; complete positivity is not asserted or used.

**Definition 1.4 (A nonlinear scalar feature).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.feature`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.feature` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For every Bloch vector x, feature(x) = (2 minus the squared norm of x) times x(0) times x(1), divided by sqrt(3). This total polynomial divided by a positive constant is defined on the entire ambient Euclidean space.

**Theorem 1.5 (The analytic binary preparation bound).**

$$\forall a \in Bloch,\; \forall b \in Bloch,\; \left(\left\lVert a \right\rVert \le 1 \land \left\lVert b \right\rVert \le 1\right) \Rightarrow \left(\forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \left(p \in \operatorname{Icc}\left(0, 1\right) \land q \in \operatorname{Icc}\left(0, 1\right)\right) \Rightarrow |\operatorname{feature}\left((1-p)\cdot a+p\cdot b\right) - \operatorname{feature}\left((1-q)\cdot a+q\cdot b\right)| \le |p - q|\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.binary_feature_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For any a,b in the closed unit ball and any p,q in [0,1], the absolute feature gap between (1-p)a+pb and (1-q)a+qb is at most |p-q|. This is an unconditional estimate for every chord, including coincident endpoints and boundary chords.

Here is the analytic certificate used in the proof. For a unit vector v, put u = norm(x) squared, A = inner(x,v), and H = (2-u)(x(0)v(1)+x(1)v(0)) minus 2A x(0)x(1). With Qx = (x(1),x(0),0), H is inner(Qx,(2-u)v-Ax). Since norm(Qx) squared is at most u, Cauchy–Schwarz gives H squared at most u((2-u) squared minus (4-3u)A squared). The squared half-chord length through x is R squared = 1-u+A squared.

For 0 <= u <= 1 and arbitrary real t, completing the square reduces (1-u+t)u((2-u) squared minus (4-3u)t) <= 3/4 to nonnegativity of P(u) = -16u^5+88u^4-185u^3+176u^2-73u+12. Its degree-five Bernstein coefficients on [0,1/2] are (12,47/10,9/5,79/80,21/20,11/8), and on [1/2,1] they are (11/8,17/10,183/80,101/40,12/5,2). Both polynomial identities and nonnegativity are proved with exact real arithmetic. Therefore R squared times (H/sqrt(3)) squared is at most 1/4.

The distance between any two endpoints on that line is at most 2R, as follows by expanding their squared norms and adding a square. Normalize a nonzero endpoint difference, combine the two inequalities, and obtain derivative norm at most one for the feature along t mapped to a+t(b-a). Coincident endpoints are handled separately. HasDerivAt.inner computes the derivative, and Mathlib's convex-set mean value theorem yields the displayed binary bound. No differentiability or chord bound is left as an assumption.

**Definition 1.6 (Affine action on the state ball).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.act`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.act` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

act(T,x) is T applied to the ambient vector of x, paired with the ball-preservation proof. Its domain and codomain are the same Ball.

**Definition 1.7 (The Bloch trace-distance expression).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.traceDistance`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.traceDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

traceDistance(x,y) is half the Euclidean norm of x-y. This is the Bloch-coordinate expression; the module does not introduce a matrix trace-norm stack.

**Definition 1.8 (Binary preparation).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.mix`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.mix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

mix(a,b,t,ht) is a+t(b-a), where ht proves t belongs to [0,1]. Convexity is proved directly from the Euclidean triangle inequality. The probability assigned to b is t.

**Definition 1.9 (The explicit supremum distance).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterDistance`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

counterDistance(x,y) is the supremum over T in BallMap of max(traceDistance(Tx,Ty), |feature(Tx)-feature(Ty)|). Each term is at most one, and the family is nonempty. Including the trace term inside the supremum makes the semigroup composition proof direct. This displayed formula is the formal construction used here.

**Definition 1.10 (The actual metric structure).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterMetric`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterMetric` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

counterMetric is a MetricSpace structure on Ball with distance counterDistance. The proof supplies zero diagonal, symmetry, the triangle inequality and separation. Identity-map trace domination supplies separation; the supremum of the bounded family supplies the triangle inequality.

**Theorem 1.11 (Binary reverse calibration of the metric).**

$$\forall a \in Ball,\; \forall b \in Ball,\; \forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \left(p \in \operatorname{Icc}\left(0, 1\right) \land q \in \operatorname{Icc}\left(0, 1\right)\right) \Rightarrow \operatorname{counterDistance}\left(\operatorname{mix}\left(a, b, p\right), \operatorname{mix}\left(a, b, q\right)\right) \le |p - q|$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counter_binary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For all preparation states a,b, all p,q in [0,1], and their membership proofs, counterDistance(mix(a,b,p),mix(a,b,q)) <= |p-q|. Every affine image remains a pair of mixtures of the same two image states. Apply the analytic feature bound and the Euclidean trace-distance bound before taking the supremum.

**Theorem 1.12 (Data processing on the fixed ball).**

$$\forall T \in BallMap,\; \forall x \in Ball,\; \forall y \in Ball,\; \operatorname{counterDistance}\left(\operatorname{act}\left(T, x\right), \operatorname{act}\left(T, y\right)\right) \le \operatorname{counterDistance}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counter_data_processing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For every S in BallMap and x,y in Ball, counterDistance(Sx,Sy) <= counterDistance(x,y). Each probe after S is exactly the probe indexed by the composition T after S, which belongs to the same family.

**Theorem 1.13 (Exact binary classical consistency).**

$$\forall a \in Ball,\; \forall b \in Ball,\; \left\lVert b - a \right\rVert = 2 \Rightarrow \left(\forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \left(p \in \operatorname{Icc}\left(0, 1\right) \land q \in \operatorname{Icc}\left(0, 1\right)\right) \Rightarrow \operatorname{counterDistance}\left(\operatorname{mix}\left(a, b, p\right), \operatorname{mix}\left(a, b, q\right)\right) = |p - q|\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.diameter_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For every a,b in Ball with norm(b-a)=2 and every p,q in [0,1], counterDistance(mix(a,b,p),mix(a,b,q)) = |p-q|. The Euclidean trace term equals |p-q|, and binary reverse calibration gives the other inequality. In the Bloch interpretation these are mixtures of the same antipodal pure endpoints, covering a common commuting diameter.

**Definition 1.14 (The first exact state).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessLeft`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessLeft` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

witnessLeft has coordinates (3/4,0,0), whose squared Euclidean norm is 9/16.

**Definition 1.15 (The second exact state).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessRight`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessRight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

witnessRight has coordinates (3/4,1/8,0), whose squared Euclidean norm is 37/64. Both vectors are therefore in the closed ball.

**Theorem 1.16 (An exact strict gap).**

$$\operatorname{traceDistance}\left(witnessLeft, witnessRight\right) = \frac{1}{16} \land \left(\frac{273}{2048\cdot\sqrt{3}} \le \operatorname{counterDistance}\left(witnessLeft, witnessRight\right) \land \frac{1}{16} < \frac{273}{2048\cdot\sqrt{3}}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.strict_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

At these two states, traceDistance = 1/16, counterDistance >= 273/(2048 sqrt(3)), and 1/16 < 273/(2048 sqrt(3)). The identity affine map attains the displayed feature gap. The strict comparison follows from sqrt(3)>0 and sqrt(3) squared = 3, with exact rational arithmetic.

**Definition 1.17 (The fixed-ball uniqueness assertion).**

Lean statement: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.claim`

*Formalization.* `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

For every MetricSpace structure m on this same Ball, assume its distance dominates traceDistance, obeys binary reverse calibration, contracts under all BallMap operations and has exact diameter calibration. The assertion is that its distance then equals traceDistance at every pair of states. Every probability parameter and both endpoint states remain universally quantified.

**Theorem 1.18 (The uniqueness assertion is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartosz Regula (2026). *Trace distance as the unique extension of total variation distance*. URL: <https://arxiv.org/abs/2612.00150v1>.

*Commentary.*

counterMetric satisfies every hypothesis of claim. Applying uniqueness to witnessLeft and witnessRight contradicts the exact strict gap. The theorem has no term premises. The formal scope is the fixed closed Bloch ball and its ball-preserving affine endomorphisms; no matrix-channel realization bridge, higher-dimensional uniqueness theorem or finite-process norm characterization is claimed.

## References

- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Ball`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.BallMap`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.Bloch`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.act`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.binary_feature_bound`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.claim`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterDistance`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counterMetric`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counter_binary`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.counter_data_processing`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.diameter_calibration`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.feature`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.mix`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.result`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.strict_witness`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.traceDistance`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessLeft`
- Truth anchor: `D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.witnessRight`
