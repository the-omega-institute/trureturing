# Adaptive sampling of independent batches

## Abstract

Independent sampling along adaptive coordinate histories.

**Theorem 1.1 (Law of the next unread coordinate).**

Lean statement: `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_next_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_next_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assign every coordinate an independent potential outcome. The schedule selects an unread coordinate using the ordered history of coordinates and outcomes. The interpreter receives the same potential outcome whenever it accesses that coordinate.

A reachable history fixes exactly the potential outcomes at its recorded coordinates. Induct on the number of reveals. The interpreter fiber at the next step is the parent fiber with one additional outcome constraint at the coordinate selected by the parent. The read-once requirement keeps this coordinate outside the constraints of the parent fiber.

For every fixed history, the joint probability of reaching it and seeing an event at the next selected coordinate factors as the history mass times the marginal event probability at that coordinate. For reachable histories this is the product measure of a cylinder. For unreachable histories both sides are zero. The identity covers histories of zero mass without division.

**Theorem 1.2 (Simultaneous error across the selected batches).**

Lean statement: `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_mean_failure_le`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_mean_failure_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each coordinate receives m independent samples with a common probability law on a finite alphabet, and distinct coordinates have independent batches. A coordinate may use its own observation function, with values in the same interval from zero to A. Compare each empirical mean with the expectation of that coordinate's observation function.

Hoeffding's lemma and independence give the centered empirical mean a sub-Gaussian parameter A squared divided by four m. Applying the two one-sided bounds gives a single-coordinate error bound of twice the exponential of minus two m times the squared tolerance divided by A squared. The factorization weights these marginal bounds by the history probabilities at each stage. Summing over histories and then over stages gives the failure bound for the batches the policy actually reads.

The original 64-rate clock application uses one fixed probability table and one common offset of magnitude at most ten to the minus ten. A sample is the cell's clipped-sinh response at the selected command. Its expectation is the calibrated model mean. Every allowed command lies inside the first-prime window, and the threshold policy uses 64 distinct commands along a history. If a cell first crosses its threshold before the end, the policy reads its second command and omits the last cell. Otherwise it reads one command per cell.

Take m fresh independent samples at each selected command from the same preparation law. A uniform amplitude bound is the gain times the hyperbolic sine of log three. Apply the bound of WindowAdaptiveStability.exists_noisy_scan with tolerance eta. Consider a candidate nonnegative table of total mass one and a candidate offset of magnitude at most ten to the minus ten. The probability that there exists such a candidate fitting all 64 observations within eta and differing from the true offset or from any individual true cell mass by more than the stability constant times eta is at most 128 times the exponential of minus two m times eta squared divided by the squared amplitude bound. The sample assumptions include stability of the preparation law and the offset during acquisition. A numerical tolerance in the recovered parameters also needs an explicit stability constant.

## References

- Truth anchor: `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_mean_failure_le`
- Truth anchor: `D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling.reveal_next_mass`
- Dependency: [D5/S3/Estimation/DataProcessing/OrderedCoordinateHistoryInterpreter](OrderedCoordinateHistoryInterpreter.md)
