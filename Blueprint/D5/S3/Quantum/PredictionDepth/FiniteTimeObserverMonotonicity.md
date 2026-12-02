# Finite-Time Observer Monotonicity

## Abstract

Longer Heisenberg observation enlarges the visible span and shrinks its orthogonal residual.

**Theorem 1.1 (Visible spaces grow while orthogonal residuals shrink).**

$$\forall d\in Nat, r\in Nat, H: \operatorname{LinearMap}(\mathbb{R}, \operatorname{HermitianSpace}(d), \operatorname{HermitianSpace}(d)), E: \operatorname{Fin}(r+1) \to \operatorname{HermitianSpace}(d)\Rightarrow\\{}\forall n\in Nat, \operatorname{span}(\mathbb{R}, \operatorname{insert}(\operatorname{identityHermitian}(d), \{E \mid \exists t\in \mathbb{N}, i\in \operatorname{Fin}(r+1), t < n \land E = H^{t}\left(E\left(i\right)\right)\})) \subseteq \operatorname{span}(\mathbb{R}, \operatorname{insert}(\operatorname{identityHermitian}(d), \{E \mid \exists t\in \mathbb{N}, i\in \operatorname{Fin}(r+1), t < n+1 \land E = H^{t}\left(E\left(i\right)\right)\})) \land \operatorname{orthogonal}(\operatorname{span}(\mathbb{R}, \operatorname{insert}(\operatorname{identityHermitian}(d), \{E \mid \exists t\in \mathbb{N}, i\in \operatorname{Fin}(r+1), t < n+1 \land E = H^{t}\left(E\left(i\right)\right)\}))) \subseteq \operatorname{orthogonal}(\operatorname{span}(\mathbb{R}, \operatorname{insert}(\operatorname{identityHermitian}(d), \{E \mid \exists t\in \mathbb{N}, i\in \operatorname{Fin}(r+1), t < n \land E = H^{t}\left(E\left(i\right)\right)\}))).$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PredictionDepth/FiniteTimeObserverMonotonicity.finite_time_observer_monotonicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The carrier is the canonical real Hermitian matrix space. At horizon n, the visible space is constructed as the real span of the identity and every effect after a Heisenberg iterate t with t < n.

Each generator at horizon n is also a generator at horizon n+1, so the first public clause includes the smaller visible span in the larger one. Orthogonal complementation reverses that inclusion for the second public clause.

The theorem uses the source's finite-time test directly and introduces no parallel visible-space or residual definition.

## Sharp fixed-time sampling of exceptional Jordan chains

Let A be nilpotent and b a unit probe. The surviving channel uses K(t)=exp(−Γt) exp(tA) and records the erased weight 1−‖K(t)b‖² in an orthogonal flag. If Γ bounds the top eigenvalue of the Hermitian part of A, K is contractive. At each selected time the survival block determines a scaled ray. If the probe has Krylov order r, the r vectors b, Ab, …, A^(r−1)b are independent. At any r distinct times the Vandermonde determinant therefore gives r independent output rays. More generally any s+1 distinct times with s<r give s+1 independent rays, while an order-s model places all its rays in one s-dimensional space. Known time zero supplies one ray, so at most s−1 positive times can be blind to an order-s versus order-r comparison.

The positive sample count is sharp under fixed dissipation. Fix r≥3 and any r−2 positive times τⱼ, allowing repetitions to prescribe contact orders. In dimension r send eᵢ to eᵢ₊₁ for i≤r−2. On the final two coordinates use the block Eθ=[[i sin θ cos θ, cos² θ],[sin² θ, −i sin θ cos θ]]. Its square is zero and the Hermitian part of the entire matrix is half the path adjacency. The common damping Γ>1 makes the evolution contractive. At θ=0 the partition is (r−1,1). For 0<θ≤π/2 the image Aθ^(r−1)e₁ is Eθeᵣ₋₁≠0, so the partition is (r).

Let p(t)=t∏ⱼ(t−τⱼ). Choose bᵣ=0 and bᵣ₋ₖ=k! times the t^k coefficient of p for 1≤k≤r−1. Normalize the probe and divide p by the same norm. The coefficient b₁ is nonzero. The first r−2 coordinates feed the final block along eᵣ₋₁. The square-zero identity gives Aθ^k b−A₀^k b=bᵣ₋ₖ Eθeᵣ₋₁ for 1≤k≤r−1. Consequently the surviving amplitude difference before damping is p(t)Eθeᵣ₋₁. Each listed time has identical complete flagged output along the whole path. At every other positive time and 0<θ≤π/2 the last coordinate reveals the change. The common dissipation is fixed across all schedules, while the probe depends on the times. The lower bound concerns a predetermined schedule.

At θ=π/2 write a for the reference survival probability and c=exp(−2Γt)|p(t)|² for the probability in the new last coordinate. The reference surviving vector has no such component. The root fidelity of flagged outputs is a+√((1−a)(1−a−c)), since the surviving vectors have overlap a and the erasure flags are orthogonal to them. Its deficit lies between c/2 and c. Measuring the new coordinate gives a detection event with probability c and zero reference background. Multiplicativity of root fidelity and the fidelity bound on trace distance supply the converse for arbitrary collective readouts of independent copies. A fixed nontrivial error tolerance therefore requires order 1/c copies. A root of multiplicity m gives order |δt|^(−2m) under small detuning.

For exact reconstruction with a cyclic probe in dimension r, add one extra distinct time t*. At the first r times including zero, pick any phased representatives vⱼ of the damped output vectors and use v₀=b. Express v*=Σ αⱼvⱼ. Each Lagrange basis value lⱼ at t* is nonzero. Polynomial interpolation gives αⱼ/lⱼ=exp(−Γ(t*−tⱼ)) exp(i(φ*−φⱼ)) for the representative phases. The modulus and phase of the zero-time ratio fix Γ and φ*. They then align all the remaining samples. Vandermonde inversion yields the Krylov basis and A acts by shift with zero final image. This reconstruction uses the time evolution and the attenuated survival norms as physical inputs.

## Sharp phase ambiguity for cyclic generator recovery

The extra time in the reconstruction is necessary in the worst case, even with known common dissipation. Fix any r distinct times t₀=0,t₁,…,tᵣ₋₁ for r≥2. Let lᵢ be their Lagrange polynomials and set Mᵢⱼ=lᵢ′(tⱼ). Interpolation of lᵢ′ gives M l(t)=l′(t). With wᵢ=1/∏ⱼ≠ᵢ(tᵢ−tⱼ), let X be the diagonal matrix with entries w₀/wᵢ. Then x(t)=X l(t) starts at b=e₀ and solves x′=Ax with A=X M X⁻¹. Its sample vectors form a basis. The polynomial has degree at most r−1, so A is cyclic nilpotent.

For i≠j the Lagrange derivative is Mᵢⱼ=(wᵢ/wⱼ)/(tⱼ−tᵢ). Hence Aᵢⱼ=1/(tⱼ−tᵢ), and A has a diagonal Hermitian part H. Every diagonal unitary D with D₀₀=1 commutes with H. The generator DAD† has the same H and its sample vector at tⱼ is Dⱼⱼ x(tⱼ). The flagged outputs agree at all the given times, and nontrivial D gives a distinct A because all off-diagonal entries are nonzero. Choose a common Γ>λ_max(H) to realize both contractions. The time schedule is prescribed before the calibration is supplied. Combining with the reconstruction above gives a sharp count of r positive times when time zero is known.

For a given calibration the same argument gives an exact fiber test. Let Z collect any representatives of the undamped measured vectors at the r nodes, with Z₀=b, and put G=Z†Z. Then the fitting cyclic generators are exactly Z D M D† Z⁻¹ for diagonal unitary D, D₀₀=1, such that G(DMD†)+(DMD†)†G=2 Z†HZ. The condition is obtained by multiplying the shared Hermitian-part equation on the left by Z† and on the right by Z. Every phase solution gives the observed trajectory by interpolation. Distinct phase solutions give distinct generators, so uniqueness of the phase solution is equivalent to reconstruction from the r nodes for this calibration.

## References

- Truth anchor: `D5/S3/Quantum/PredictionDepth/FiniteTimeObserverMonotonicity.finite_time_observer_monotonicity`
- Dependency: [D5/S3/Quantum/Entanglement/BipartiteSectorDecomposition](../Entanglement/BipartiteSectorDecomposition.md)
- Dependency: [D5/S3/Quantum/Measurement/BasisMeasurementProjection](../Measurement/BasisMeasurementProjection.md)
