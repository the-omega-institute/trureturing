# Pairing loss with baseline mass at the endpoints

## Abstract

The sharp two-moment four-site loss is attained under endpoint baseline capacities.

**Theorem 1.1 (Attained four-site bound).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointFourSiteLoss.exists_greatest_four_site_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointFourSiteLoss.exists_greatest_four_site_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take four strictly ordered real sites. The readout is minus one at the two endpoints and one at the two interior sites. The baseline is nonnegative and supported at the endpoints. Perturbations preserve both moments and nonnegativity, with absolute cost at most the nonnegative budget. The maximum pairing equals twice the largest mass transferable from the endpoints. This mass is the minimum of half the budget, the total baseline mass, and the two endpoint capacities divided by their smallest required fractions.

The two moment equalities force nonnegative removal at each endpoint and match its total mass and time mean with the interior addition. The removed mass at the right endpoint has a lower and upper bound from the interior times. The endpoint capacities restrict the same interval. A point in that interval determines the removed masses and their matching interior allocation.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointFourSiteLoss.exists_greatest_four_site_loss`
