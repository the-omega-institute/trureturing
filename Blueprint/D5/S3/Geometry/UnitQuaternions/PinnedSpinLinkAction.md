# The fixed five-face spin-link minimum

## Abstract

The fixed five-face spin-link action has a unique minimizing triple of physical rotations.

**Theorem 1.1 (Sharp action and equality).**

$$\forall s \in PathLifts,\; \frac{10603}{15600} \le E\left(s\right) \land \left(E\left(s\right) = \frac{10603}{15600} \Leftrightarrow \left(\left(u\left(s\right) = u_{0} \lor u\left(s\right) = -u_{0}\right) \land \left(\left(v\left(s\right) = v_{0} \lor v\left(s\right) = -v_{0}\right) \land \left(w\left(s\right) = w_{0} \lor w\left(s\right) = -w_{0}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PinnedSpinLinkAction.fixedAction3432_global_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take I to be the quaternion identity and J the imaginary unit in the j coordinate. The pins are A = (3I + 4J)/5 and B = (-3I + 4J)/5. The state s consists of three arbitrary unit-quaternion lifts u, v, w. Traversing p and then reversing q gives the loop lift q⁻¹p. Its squared-overlap defect is D(p,q) = 1 − Re(q⁻¹p)² = 1 − ⟨p,q⟩².

Read E(s) as fixedAction3432 s. In face order f01, f02, f12, f13, f24 it is D(u,v) + D(u,w) + (425/336)D(v,w) + (625/429)D(v,A) + D(w,B). The lifts u₀ = (I + 7J)/√50, v₀ = (7I + 24J)/25 and w₀ = J give the respective unweighted defects 1/50, 1/50, 49/625, 1936/15625 and 9/25. The relation p ∼ q means p = q or p = −q. Each sign is independent.

Write d = arccos |⟨v,w⟩| and δ = arccos(7/25). For 0 ≤ d ≤ δ the ordered pin-arc comparison gives the reduced lower bound C(1,1;d) + (425/336) sin² d + C(625/429,1;δ − d), where C is the weighted split minimum. The reduced action decreases strictly up to arccos(24/25) and increases strictly after it. At that interior separation the short-arc equality theorem forces the three witness rotations. For d > δ the middle term alone exceeds 204/175.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PinnedSpinLinkAction.fixedAction3432_global_minimum`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit](ProjectiveArc/ShortArcWeightedSplit.md)
