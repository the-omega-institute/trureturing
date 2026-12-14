# Chapter 11.3 · Comparing the two pulse orders

## Abstract

Exact Bloch chords and joint axis and probe optima for two swapped pulses.

**Theorem 1.1 (The chord for every pure input).**

$$d^{2}(x) = 4(\Vert w \Vert^{2} - (w \cdot x)^{2}) \leq 16t(1 - t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/TwoPulseOrder.order_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Beyza Aslanbaş, Bedirhan Alkan, Göktuğ Karpat (2026). *Entangling capability of coherently controlled quantum processes*. DOI: [10.48550/arXiv.2609.00168](https://doi.org/10.48550/arXiv.2609.00168). URL: <https://arxiv.org/pdf/2609.00168v1>.

*Commentary.*

Take quaternion axis parameters u and v and real pulse areas α and β. The physical axes are their imaginary parts, each of squared norm one. The lifts and axis dot products use only these parts, so the scalar parts of u and v are arbitrary. The Hamilton lifts A and B use the cosine and sine of the corresponding half-angles, and the unit imaginary axes make both lifts unit quaternions. Applying A first and then B gives P = BA. Swapping the pulses gives Q = AB. The relative lift C = P̄Q acts in the input frame, and w is its imaginary part. Multiply the endpoint difference QxQ̄ − PxP̄ by P̄ on the left and Q on the right. This gives Cx − xC with the same norm. Its vector part is twice w cross x, which gives the displayed squared chord for every unit pure x.

A Bloch-sphere probe x is a pure quaternion of norm one. Its unit norm fixes the coefficient of ‖w‖² in the chord formula. A scalar offset leaves the chord unchanged because scalars commute with both lifts. Purity therefore matters for the exact identification of the zero-chord probes with the two Bloch poles when w is nonzero.

The squared norm of Q − P is 4t, where t is the product of the two squared half-angle sines and one minus the squared axis dot product. Since C is unit, the same norm is 2 − 2 Re C. Thus Re C = 1 − 2t and ‖w‖² = 4t(1 − t), with t in [0, 1]. The maximum squared chord is 16t(1 − t), attained exactly when w · x = 0. When w is nonzero, exactly the two probes x = ±w/‖w‖ have zero chord. The lift is +1 exactly when t = 0 and −1 exactly when t = 1. In both cases every chord is zero.

In terms of the inputs, C = +1 exactly when sin(α/2) = 0, sin(β/2) = 0, or the squared axis dot product is one. C = −1 exactly when sin²(α/2) = sin²(β/2) = 1 and the axis dot product is zero. The latter case is two half-turns about perpendicular axes.

For u = i, v = j and α = β = π/2, the input-frame vector is (−i + j + k)/2. The north pole x = k reaches −j under P and +i under Q, so its chord has length $\sqrt{2}$. The input (i + j)/√2 is perpendicular to w and attains the maximum length $\sqrt{3}$. At the zero quaternion x = 0 both outputs are zero, so the squared chord is 0. Substituting x = 0 in the unit-probe formula would give 4(3/4 − 0) = 3.

Equations (19)–(28), (A6) and (A10) of the cited paper give the relative Pauli coefficient, half-trace and corresponding probe dependence for switch concurrence. Its relative order is C̄ under the convention U = A and V = B. Balanced control gives concurrence equal to half the pure-output chord. PositivePauliClockOrder.order_interference_formula gives the orthogonal-axis half-trace in the clock model, with angles ω times the two durations.

**Theorem 1.2 (Choosing the second axis at fixed areas).**

$$\operatorname{max}_{v,x} d^{2}(v,x) = 16m(1 - m), m = \operatorname{min}(\lambda,\frac{1}{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/TwoPulseOrder.fixed_area_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Beyza Aslanbaş, Bedirhan Alkan, Göktuğ Karpat (2026). *Entangling capability of coherently controlled quantum processes*. DOI: [10.48550/arXiv.2609.00168](https://doi.org/10.48550/arXiv.2609.00168). URL: <https://arxiv.org/pdf/2609.00168v1>.

*Commentary.*

Hold both areas and the first axis parameter u fixed. Its imaginary part u.im is a unit axis, and its scalar part is arbitrary. The bound and equality conditions apply to every v with unit imaginary part and arbitrary scalar part, and every unit pure probe x. The optimization thus ranges over the two unit spheres of v.im and x. The feasibility and attainment witnesses can take v to be unit pure. Let λ be the product of the two squared half-angle sines. For any dot value d in [−1, 1], take a unit pure quaternion z perpendicular to u.im and choose the second axis v = d(u.im) + √(1 − d²) z. The realizable values of t are exactly [0, λ]. The squared chord envelope is the parabola 16t(1 − t), so it peaks at m = min(λ, 1/2) on the feasible interval.

If λ is zero, all admissible axis–probe pairs are optimal. For 0 < λ ≤ 1/2, the second axis must be perpendicular to the first. For λ > 1/2, the squared axis dot product must equal 1 − 1/(2λ), and the joint maximum squared chord is 4. In either branch with positive λ, the probe must be perpendicular to the relative vector w of the chosen axis pair. These conditions are also sufficient.

**Theorem 1.3 (Imaginary norm of a pure unit quaternion).**

Lean statement: `D5/S3/Quantum/Dynamics/TwoPulseOrder.normSq_im`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/TwoPulseOrder.normSq_im` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A pure unit quaternion has zero scalar part, so its imaginary part has squared norm one. This supplies the unit-axis hypothesis for the pulse lift.

**Theorem 1.4 (Unit relative lift).**

Lean statement: `D5/S3/Quantum/Dynamics/TwoPulseOrder.relative_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/TwoPulseOrder.relative_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real pulse areas and axes with unit imaginary parts, the relative lift C = P̄Q has squared norm one. Conjugation preserves the squared norm, and the squared norm is multiplicative.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.fixed_area_optimum`
- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.normSq_im`
- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.order_geometry`
- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.relative_unit`
