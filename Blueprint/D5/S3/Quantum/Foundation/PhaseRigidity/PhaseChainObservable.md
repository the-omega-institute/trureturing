# Exact phase-chain observable

## Abstract

Adjacent balanced-ray failures give an exact fixed-endpoint interval and a sharp upper-budget law.

**Definition 1.1 (Failure for two phases).**

$$\forall a \in Circle,\; \forall b \in Circle,\; \operatorname{balancedFailure}\left(a, b\right) = 1 - \operatorname{normSq}\left(\frac{a + b}{2}\right)$$

*Formalization.* `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balancedFailure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The overlap of the normalized balanced ray with its diagonal image is the mean of the two unit phases.

**Definition 1.2 (Total adjacent failure).**

$$\forall N \in \mathbb{N},\; \forall z \in \operatorname{Fin}\left(N + 1\right) \to Circle,\; \operatorname{energy}\left(z\right) = \operatorname{Sum}\left((j: \operatorname{Fin}\left(N\right) \mapsto \operatorname{balancedFailure}\left(z(\operatorname{castSucc}\left(j\right)), z(\operatorname{succ}\left(j\right))\right))\right)$$

*Formalization.* `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.energy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two index maps send an edge j to its consecutive vertices j and j+1.

**Definition 1.3 (Principal phase separation).**

$$\forall a \in Circle,\; \forall b \in Circle,\; \operatorname{principalAngle}\left(a, b\right) = \operatorname{angle}\left(a, b\right)$$

*Formalization.* `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.principalAngle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unoriented angle is taken in the real inner-product space of complex numbers. It lies between zero and pi, inclusive.

**Definition 1.4 (Equal-step cost).**

$$\forall N \in \mathbb{N},\; \forall t \in \mathbb{R},\; \operatorname{equalStepCost}\left(N, t\right) = N \cdot \operatorname{sin}\left(\frac{t}{2 \cdot N}\right)^{2}$$

*Formalization.* `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.equalStepCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here N is cast to a real number. The range law uses positive N.

**Definition 1.5 (Balanced-ray overlap loss).**

$$\forall N \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(N + 1\right), \operatorname{Fin}\left(N + 1\right), \mathbb{C}\right),\; \forall i \in \operatorname{Fin}\left(N + 1\right),\; \forall j \in \operatorname{Fin}\left(N + 1\right),\; \operatorname{balancedRayFailure}\left(A, i, j\right) = 1 - \operatorname{normSq}\left(\operatorname{dotProduct}\left(\operatorname{star}\left(\operatorname{psi}\left(i, j\right)\right), \operatorname{mulVec}\left(A, \operatorname{psi}\left(i, j\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balancedRayFailure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For all indices i and j, psi is the sum of the two coordinate vectors divided by the square root of two. When A is unitary and the indices are distinct, psi has unit length and the expression is the probability of failing the test for its ray.

**Theorem 1.6 (Exact tests give the quarter-chord law).**

$$\forall N \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(N + 1\right), \operatorname{Fin}\left(N + 1\right), \mathbb{C}\right),\; A \in \operatorname{unitaryGroup}\left(\operatorname{Fin}\left(N + 1\right), \mathbb{C}\right) \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(N + 1\right),\; \operatorname{PreservesRay}\left(A, \operatorname{single}\left(i, 1\right)\right)\right) \Rightarrow \left(\exists z \in \operatorname{Fin}\left(N + 1\right) \to Circle,\; A = \operatorname{diagonal}\left((i: \operatorname{Fin}\left(N + 1\right) \mapsto z(i))\right) \land \left(\forall i \in \operatorname{Fin}\left(N + 1\right),\; \forall j \in \operatorname{Fin}\left(N + 1\right),\; i \neq j \Rightarrow \left(\operatorname{balancedRayFailure}\left(A, i, j\right) = \operatorname{balancedFailure}\left(z(i), z(j)\right) \land \operatorname{balancedFailure}\left(z(i), z(j)\right) = \frac{\operatorname{norm}\left(z(i) - z(j)\right)^{2}}{4}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balanced_failure_of_coordinate_tests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinate-ray preservation forces the unitary to be diagonal. Unitarity makes each diagonal entry a unit phase. Conversely, the diagonal matrix of any chain of unit phases is unitary and preserves the coordinate rays. For distinct indices, evaluating the overlap gives the mean of the two phases. Its failure probability equals one quarter of the squared chord, or half of one minus the real part of the right phase times the conjugate of the left phase.

**Theorem 1.7 (Exact interval at fixed endpoints).**

$$\forall N \in \mathbb{N},\; 0 < N \Rightarrow \left(\forall a \in Circle,\; \forall b \in Circle,\; \operatorname{image}\left(energy, \operatorname{FixedEndpoints}\left(a, b\right)\right) = \operatorname{Icc}\left(\operatorname{equalStepCost}\left(N, \operatorname{principalAngle}\left(a, b\right)\right), N - \operatorname{equalStepCost}\left(N, \operatorname{ite}\left(\operatorname{Even}\left(N\right), \operatorname{principalAngle}\left(a, b\right), \pi - \operatorname{principalAngle}\left(a, b\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.phase_chain_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* G. Rastelli, I. M. Pop, and F. W. J. Hekking (2013). *Quantum phase slips in Josephson junction rings*. DOI: [10.1103/PhysRevB.87.174513](https://doi.org/10.1103/PhysRevB.87.174513). URL: <https://arxiv.org/html/1201.0539#S3.SS2>.

*Commentary.*

FixedEndpoints consists of chains whose values at vertices zero and N equal a and b. At zero edges this set is empty for distinct a and b. For one edge the total is the single endpoint loss, equal to the equal-step cost. For two or more edges, the angle triangle inequality bounds the sum of the edge angles from below by the endpoint angle. Scale the edge angles to sum to that angle. If one scaled angle exceeds pi/2, averaging it with another weakly lowers the cost and leaves every angle in the cosine concavity interval. Jensen's inequality gives the lower bound. Equal increments on a shortest arc attain it. Rastelli, Pop and Hekking, equations (5)–(8), give the matching classical cosine minimum. Multiplying vertex j by the jth power of minus one complements every edge cost. It preserves the terminal phase for even N and negates it for odd N, when the principal angle becomes pi minus the original angle. Applying this change to a minimizing chain gives the upper endpoint. Interpolating along a circle arc at each vertex joins the two chains with both endpoints fixed. Continuity gives every total between their costs.

**Theorem 1.8 (Sharp endpoint failure under a total budget).**

$$\forall N \in \mathbb{N},\; \forall B \in \mathbb{R},\; 0 \leq B \Rightarrow \left(\left(\exists z \in \operatorname{Fin}\left(N + 1\right) \to Circle,\; \operatorname{energy}\left(z\right) \leq B \land \operatorname{balancedFailure}\left(z(0), z(\operatorname{last}\left(N\right))\right) = \operatorname{ite}\left(N = 0, 0, \operatorname{sin}\left(N \cdot \operatorname{arcsin}\left(\operatorname{sqrt}\left(\frac{\operatorname{min}\left(B, \operatorname{equalStepCost}\left(N, \pi\right)\right)}{N}\right)\right)\right)^{2}\right)\right) \land \left(\forall e \in \mathbb{R},\; \left(\exists z \in \operatorname{Fin}\left(N + 1\right) \to Circle,\; \operatorname{energy}\left(z\right) \leq B \land \operatorname{balancedFailure}\left(z(0), z(\operatorname{last}\left(N\right))\right) = e\right) \Rightarrow e \leq \operatorname{ite}\left(N = 0, 0, \operatorname{sin}\left(N \cdot \operatorname{arcsin}\left(\operatorname{sqrt}\left(\frac{\operatorname{min}\left(B, \operatorname{equalStepCost}\left(N, \pi\right)\right)}{N}\right)\right)\right)^{2}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.sharp_budget_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At N = 0 there is a single vertex, the edge sum is empty, and a constant chain attains the greatest endpoint loss of zero. For N > 0 the endpoint indices are distinct. Invert the equal-step cost on the principal-angle interval, clipping the budget at the antipodal cost. Choose a shortest arc with that endpoint angle and divide it into equal increments to attain the greatest feasible endpoint failure.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balancedFailure`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balancedRayFailure`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.balanced_failure_of_coordinate_tests`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.energy`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.equalStepCost`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.phase_chain_image`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.principalAngle`
- Truth anchor: `D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.sharp_budget_attainment`
- Dependency: [D5/S3/Quantum/Foundation/RayPhaseRigidity](../RayPhaseRigidity.md)
