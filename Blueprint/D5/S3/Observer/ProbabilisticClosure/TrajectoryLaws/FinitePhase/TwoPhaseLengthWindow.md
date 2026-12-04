# Finite Two-Phase Length Window

## Abstract

Finite two-phase length probabilities recover signed activity masses and native finite-support residual laws.

Fix n distinct rates r_i in [1/3,2/5] and set u_i=1-r_i, xi_i=r_i*u_i. The signed carrier has two real n-coordinate vectors p and q. It does not assert that arbitrary signed masses are native posteriors. The odd row at j is the sum of (r_i*p_i+u_i*q_i)*xi_i^j; the even row at j is the sum of (u_i^2*p_i+r_i^2*q_i)*xi_i^j; use 0<=j<n.

**Theorem 1.1 (Paired window injectivity).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.window_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.window_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n and injective rate vector in the stated interval, the paired length window is injective on the entire signed two-phase carrier. The nodes xi_i are distinct because r_i+r_l<1. Two applications of finite Vandermonde tomography recover the odd and even coefficient vectors; the local determinant r_i^3-u_i^3 is strictly negative, so both masses are recovered. The checked windowLinearEquiv is the corresponding fixed linear equivalence.

**Theorem 1.2 (Fixed-phase odd window).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.fixed_phase_odd_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.fixed_phase_odd_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same distinct rates and either known phase, n odd moments recover an arbitrary signed weight vector; Vandermonde injectivity and the positive factor r_i or u_i give the result.

**Theorem 1.3 (Signed-carrier linear feature lower bound).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.linear_feature_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.linear_feature_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any linear map from the whole signed two-phase carrier into k real coordinates, if equality of feature values implies equality of the paired window on the whole carrier, then 2*n<=k. The feature is injective by the paired window theorem; finite-dimensional linear algebra gives the bound. This does not alone supply the actual fixed-prior history-span bound or a lower bound for nonlinear features.

**Theorem 1.4 (Actual finite posterior length atoms).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_mixture_window`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_mixture_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let e embed Fin n into positive natural depths and let nu be a PMF vanishing outside its image. For each starting phase and j in Fin n, the actual posterior length probabilities at lengths 2*j+1 and 2*j+2 are the corresponding paired window coordinates, with the phase mass in its own block. The proof uses the existing native real length atom formulas, includes the beta length-one atom through PMF normalization, and reindexes each supported countable sum.

**Theorem 1.5 (Finite mixture recovery with unknown phase).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.finite_mixture_window_recovers`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.finite_mixture_window_recovers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two PMFs supported on the same finite depth embedding, possibly with different starting phases, have equal phases and are equal as distributions when their first n odd and n even length probabilities agree. Native rates are injective and satisfy the interval bounds. The normalized PMF has nonzero mass in its phase block, so equality of signed carrier vectors identifies the phase. Equality of the real singleton masses then identifies every PMF atom.

**Theorem 1.6 (Recovery of actual native histories' residual law).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_finite_window_recovers`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_finite_window_recovers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two legal initialized histories in active fourth-segment phases, their installed depth priors can differ, but both vanish outside a common finite depth embedding. Equality of their first n odd and n even actual conditional length probabilities implies equality of their phases, actual posteriors, and original residual transcript laws. Native posterior normalization preserves prior support, and the existing posterior phase law transport supplies the transcript equality.

**Theorem 1.7 (The exact original residual-law equivalence).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_length_window_iff_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_length_window_iff_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same legal native history, phase and finite prior support hypotheses, equality of these 2*n conditional length probabilities is equivalent to equality of the original residual transcript laws. The reverse direction uses the existing complete original recovery equivalence. This is a statement about distributions, not an extra probability query port or a claim of identifying the actually sampled hidden depth.

**Theorem 1.8 (Reachable third-latched initial history).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.third_latched_p_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.third_latched_p_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every choice of seed and first three marker letters there exists a legal finite history in active fourth-segment p with those marker registers. The native grammar gives a no-return form and its existing run-render theorem witnesses legality.

**Theorem 1.9 (Every prescribed p or beta survival cut is legal).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.survival_history_legal`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.survival_history_legal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From any such actual p cut, append j native beta-alpha return pairs and, for beta only, one final beta. The resulting initialized run has the exact preserved marker registers, increased return bank and counters, and specified phase. No reset or fresh depth is introduced.

**Theorem 1.10 (Actual histories span both activity blocks).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_survival_family_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_survival_family_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a single installed prior have nonzero probability at every indexed depth, with distinct positive Fibonacci ratios. From one reachable active p cut take the n p and n beta histories described above, for j from zero to n-1. Their actual posterior signed-carrier vectors are linearly independent. Each row is the positive initial history mass multiplied by xi_i^j and divided by its positive native normalizer, with the extra beta factor u_i in the beta block. Vandermonde invertibility and the nonzero row and column scalings show each block is independent. Both actual phase blocks are disjoint.

**Theorem 1.11 (Sharp fixed linear decoder dimension on actual histories).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_native_linear_decoder_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_native_linear_decoder_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the same installed prior vanishes outside the n indexed depths and is positive on them, any assignment of k real features to these 2*n actual histories, even an arbitrary nonlinear assignment from histories, requires k>=2*n whenever one fixed linear decoder recovers each full paired actual conditional length vector. Compose that decoder with the checked fixed inverse of the paired window; the decoded native mass rows are linearly independent, so the feature rows are linearly independent and their number cannot exceed the feature dimension. The 2*n paired window itself attains the bound. This proves actual fixed-linear-decoder minimality and does not claim a nonlinear decoder lower bound, extra measurement port, or physical realization of signed masses.

## References

- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_mixture_window`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_native_linear_decoder_lower_bound`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.actual_survival_family_independent`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.finite_mixture_window_recovers`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.fixed_phase_odd_injective`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.linear_feature_lower_bound`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_finite_window_recovers`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.native_length_window_iff_residual`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.survival_history_legal`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.third_latched_p_cut`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.window_injective`
- Dependency: [D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography](../../../../Analytic/GoldenTomography/FiniteVandermondeTomography.md)
- Dependency: [D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FourthSegmentLawRecovery](../FourthSegmentLawRecovery.md)
- Dependency: [D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/NativeConditionalControl](../NativeConditionalControl.md)
