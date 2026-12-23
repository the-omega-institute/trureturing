# The optimal shutter is twice the distance from its zero

## Abstract

Which circle shutters that attain zero and one have the least possible Lipschitz gain?

Take a circle of circumference one with distance given by the shorter arc. A comparator is any real-valued reading that attains both zero and one. Its gain bounds the change in reading divided by the distance between phases.

**Theorem 1.1 (Least gain, equality cases and output distribution).**

$$shutterLaw(triangle(a))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TriangleShutterRigidity.triangle_shutter_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every origin a, the reading Tₐ(x) = 2d(x,a) takes values in [0,1], attains both endpoints and is 2-Lipschitz. Its pushforward of circle volume is real Lebesgue measure restricted to [0,1]. For every real readout g attaining zero and one, each Lipschitz gain L for g satisfies L ≥ 2. Such a g is 2-Lipschitz if and only if it equals Tₐ for some origin a.

Between a zero reading and a unit reading the output changes by one while the shorter arc spans at most half a turn. At gain two the two witnesses are antipodal. For any sampled phase x its distances to the witnesses sum to half a turn. The upper bounds on |g(x)| and |1 − g(x)| then force g(x) to be twice its distance from the zero. A constant reading shows why endpoint attainment is needed. At larger gain the range can exceed [0,1]. For example 3T₀/2 − 1/4 attains zero and one while its range is [−1/4,5/4].

At a threshold t in [0,1] the triangle sublevel set is a closed circle ball of radius t/2. Its arc length is t, giving the uniform output law. The quarter-turn and three-quarter-turn readings are both one half. The readout is continuous across the coordinate cut. Applying the Haar conclusion to discrete clock samples requires a separate distribution result for their phases.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/TriangleShutterRigidity.triangle_shutter_rigidity`
