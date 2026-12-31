# Exact 2x2 Bogoliubov block spectrum and quartic completing-square certificate

## Abstract

Algebraic Bogoliubov 2x2 block eigenvalues, scalar level crossing at kappa = 17/2, threshold lower branch 30 - 2 sqrt(57), and critical quartic minimum 13/288.

Starting from the explicit algebraic 2x2 real symmetric Bogoliubov model blocks M_tilde(J, k; kappa), self-paired scalar branch 8(j(j + 1) - 2), conformal scalar branch 4 kappa - 2, and quartic functional C_4(alpha, beta, qPerp) associated with Hopf-soliton stability on S3 (taken here as algebraic model definitions indexed by doubled half-integers n = 2j and l = 2k with coupling kappa), we formalize the exact eigenvalue, spectral comparison, scalar crossing, and completing-square bounds.

**Definition 1.1 (Quadratic spin Casimir).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.spinCasimir`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.spinCasimir` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For doubled spin n = 2j, spinCasimir n equals (n/2)(n/2 + 1).

**Definition 1.2 (Half-trace of a paired Bogoliubov block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovHalfTrace`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovHalfTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For doubled indices n, l and real coupling kappa, bogoliubovHalfTrace n l kappa equals (1 + kappa) J - 2 + kappa k^2 with J = spinCasimir n and k = l/2.

**Definition 1.3 (Discriminant radicand of a paired Bogoliubov block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovRadicand`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovRadicand` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For doubled indices n, l and real coupling kappa, bogoliubovRadicand n l kappa equals kappa^2 (J - k^2)^2 + 4 (1 - kappa) k^2.

**Definition 1.4 (Normalized 2x2 real symmetric Bogoliubov model block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit 2x2 real symmetric matrix with diagonal entries d0 + (kappa - 2) k and d0 - (kappa - 2) k (where d0 = bogoliubovHalfTrace n l kappa) and off-diagonal entry -kappa sqrt((J - k^2)^2 - k^2).

**Definition 1.5 (Determinant polynomial of a paired Bogoliubov block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The difference bogoliubovHalfTrace^2 - bogoliubovRadicand.

**Definition 1.6 (Lower spectral branch of the scaled 8 M_tilde block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The algebraic branch 8 (T - sqrt(R)), which equals the lower eigenvalue of 8 bogoliubovMatrix n l kappa on the exact reality domain l != n + 1.

**Definition 1.7 (Upper spectral branch of the scaled 8 M_tilde block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovUpper`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovUpper` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The algebraic branch 8 (T + sqrt(R)), which equals the upper eigenvalue of 8 bogoliubovMatrix n l kappa on the exact reality domain l != n + 1.

**Definition 1.8 (Self-paired scalar model branch).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.selfPairedSdiffEig`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.selfPairedSdiffEig` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coupling-independent scalar formula 8 (j(j + 1) - 2) for natural j.

**Definition 1.9 (Conformal scalar model branch).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.conformalDilationEig`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.conformalDilationEig` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear scalar formula 4 kappa - 2 for real coupling kappa.

**Definition 1.10 (Normalized critical quartic energy functional).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.criticalQuarticEnergy`

*Formalization.* `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.criticalQuarticEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit algebraic functional 7/12 - alpha/3 - beta/8 + alpha^2/16 + beta^2/24 + qPerp.

**Theorem 1.11 (Exact quadratic determinant factorization in kappa).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet_eq_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet_eq_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all n, l and real kappa, bogoliubovDet n l kappa equals 4 J k^2 kappa^2 + 2 J (J - 2 + k^2) kappa + (J - 2 - 2k)(J - 2 + 2k).

**Theorem 1.12 (Symmetry, trace, determinant, and scaled Vieta identities for the 2x2 block).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix_trace_det`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix_trace_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every l != n + 1 and every real kappa, bogoliubovMatrix n l kappa is symmetric with trace 2 bogoliubovHalfTrace n l kappa, determinant bogoliubovDet n l kappa, eigenvalue sum 8 trace, and eigenvalue product 64 det.

**Theorem 1.13 (Strict positivity and positive definiteness of every block with n >= 3 and l + 2 <= n).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n >= 3, l + 2 <= n and kappa >= 0, bogoliubovLower n l kappa > 0 and the quadratic form of 8 bogoliubovMatrix n l kappa is strictly positive on every nonzero vector in R^2.

**Theorem 1.14 (All paired lower branches exceed the conformal branch 4 kappa - 2).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.paired_mode_gt_spectral_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.paired_mode_gt_spectral_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every l >= 1, l + 2 <= n and kappa >= 0, bogoliubovLower n l kappa strictly exceeds conformalDilationEig kappa = 4 kappa - 2 (and hence also min(selfPairedSdiffEig 2, conformalDilationEig kappa)).

**Theorem 1.15 (Exact scalar level crossing at kappa = 17/2).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.nine_fold_level_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.nine_fold_level_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar value selfPairedSdiffEig 2 equals 32, every j >= 2 satisfies selfPairedSdiffEig j >= 32, and conformalDilationEig kappa equals selfPairedSdiffEig 2 if and only if kappa = 17/2.

**Theorem 1.16 (Exact first paired lower-branch eigenvalue at kappa = 1/2 and sharp n >= 4 lower bound).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.threshold_first_positive_eigenvalue`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.threshold_first_positive_eigenvalue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At kappa = 1/2, bogoliubovLower 3 1 (1/2) = 30 - 2 sqrt(57) > 0, bogoliubovLower 4 0 (1/2) = 32, and bogoliubovLower n l (1/2) >= 32 for every n >= 4 and every natural l.

**Theorem 1.17 (Exact quartic completing-square certificate and benchmark ratios).**

Lean statement: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.hopf_quartic_completing_square_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.hopf_quartic_completing_square_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real alpha, beta, qPerp, criticalQuarticEnergy alpha beta qPerp = 13/288 + (1/16)(alpha - 8/3)^2 + (1/24)(beta - 3/2)^2 + qPerp. For qPerp >= 0, the minimum is 13/288 attained uniquely at (8/3, 3/2, 0), giving exact benchmark-to-minimum ratios criticalQuarticEnergy 3 1 0 / criticalQuarticEnergy (8/3) (3/2) 0 = 18/13 and criticalQuarticEnergy 3 (3/2) 0 / criticalQuarticEnergy (8/3) (3/2) 0 = 15/13.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovDet_eq_quadratic`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovHalfTrace`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovLower_pos`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix_trace_det`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovRadicand`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.bogoliubovUpper`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.conformalDilationEig`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.criticalQuarticEnergy`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.hopf_quartic_completing_square_certificate`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.nine_fold_level_crossing`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.paired_mode_gt_spectral_gap`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.selfPairedSdiffEig`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.spinCasimir`
- Truth anchor: `D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.threshold_first_positive_eigenvalue`
