# Every reading interval gets a guaranteed share of circle phase

## Abstract

Which output distributions can a full-travel circle shutter produce at a specified maximum gain?

Drive a shutter with uniform phase on a circle of circumference one. Its reading lies between zero and one and reaches both ends. A gain cap L bounds the change in reading per unit of geodesic phase distance. Even when the shutter can pause and put positive mass at a reading, the return trip around the circle still uses phase at every intermediate level.

**Theorem 1.1 (Full characterization at a prescribed Lipschitz gain).**

$$distributionLaw(L, \mu, output)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/ShutterOutputMeasures.shutter_output_measures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite gain L ≥ 0 and a Borel probability μ carried by [0,1]. It is the output law of some full-travel L-Lipschitz shutter exactly when L μ(E) ≥ 2 |E| for every Borel subset E of that interval, where |E| is Lebesgue measure. Taking E = [0,1] gives 2 ≤ L, since its length and probability mass are both one. Thus no gain below two can produce a full-travel law. At L = 2 the required baseline already uses the full probability mass.

Cut the circle at a zero and a unit reading. The two parameter arcs each traverse every reading in [0,1]. On each arc the Lipschitz image-length inequality says that the original phases with readings in E have length whose product with L is at least |E|. The arcs meet only at their endpoints, which have zero phase measure.

Conversely, take the generalized quantile Q of μ on [0,1]. If Q(u) = x < y = Q(v), the output mass of the open interval (x,y) is at most v − u. The baseline bounds it below by 2(y − x)/L. Thus Q has gain at most L/2, including when it is constant over a quantile interval belonging to an atom. The quantile sends uniform interval input to μ and takes the values zero and one at the endpoints. Composing it with the gain-two triangular circle shutter realizes μ.

At gain four a shutter may place half its phase at zero and spread the other half uniformly over [0,1]. Such a law has half the ordinary length on sets avoiding zero. An atom at zero occupying three quarters of the phase would leave only one quarter for (0,1] and would violate the gain-four bound. A deterministic prime-clock sequence can use the Haar conclusion once its phase distribution has been established for the observables under study.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/ShutterOutputMeasures.shutter_output_measures`
- Dependency: [D5/S3/Observer/Conditioning/TriangleShutterRigidity](TriangleShutterRigidity.md)
