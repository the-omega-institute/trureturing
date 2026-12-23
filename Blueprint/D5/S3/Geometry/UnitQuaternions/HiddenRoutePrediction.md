# Optimal prediction from the visible bilateral addresses

## Abstract

How much error remains when the readout reveals the two addresses and conceals both route signs?

Let the two possible quaternion endpoints have midpoint m and half-difference d. Draw the two bilateral gates independently and uniformly. Conditional on both gate labels, draw the two route signs independently, with each sign equally likely to be positive or negative. Observe the two gates and a prescribed visible contribution to the comparison. The hidden part adds one half of the endpoint weight times the dot product of the transported endpoints.

**Theorem 1.1 (The minimum squared error and its unique minimizing predictor).**

$$riskLaw(e, measuredLoss(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HiddenRoutePrediction.hidden_route_prediction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Averaging the hidden endpoints at the given gate pair replaces both quaternion endpoints by their transported midpoints. Every visible predictor has mean squared error equal to the error of that midpoint predictor plus its mean squared distance from it over the gate pairs. Each gate pair has positive weight, so equality forces agreement at every pair.

The three residual factors are the first sign, the second sign, and their product. Their mutual products have zero average. The two independent addressed frames turn each squared dot product into the product of the two squared quaternion norms divided by four. The resulting error floor is the square of the endpoint weight times twice the squared norm of m times the squared norm of d plus the fourth power of the norm of d, with the entire bracket divided by sixteen. For the normalized integer endpoints (745,144) and (756,65) this gives 723 times the squared endpoint weight divided by 1448 squared.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HiddenRoutePrediction.hidden_route_prediction`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments](BilateralRouteMoments.md)
