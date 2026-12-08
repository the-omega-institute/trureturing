# Baldi–Kočvara Conjecture 3

## Abstract

Baldi–Kočvara Conjecture 3

**Definition 1.1 (Archimedean condition on the generators).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.BoxArchimedean`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.BoxArchimedean` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For a triple of box polynomials g, some polynomial p belongs to a finite truncation of its quadratic module and has compact nonnegative superlevel set in real three-space. Section 2.1 gives this characterization of Archimedeanness.

**Theorem 1.2 (Archimedeanness of the fixed box generators).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_generators_archimedean`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_generators_archimedean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The ball polynomial has a finite SOS certificate and its nonnegative superlevel set is closed and contained in [−2,2]³, hence compact.

**Definition 1.3 (Real bound on the SOS degree).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.PutinarDegreeAtMostReal`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.PutinarDegreeAtMostReal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For a generator triple g, polynomial p and real bound b, there exists a natural cap d with real cast d ≤ b and p in the degree-d truncated quadratic module.

**Definition 1.4 (Shift as a function of the family parameter).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleShift`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For real ε select the fixed shift at boxGrowthIndex ε.

**Definition 1.5 (One-parameter family).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleFamily`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every real ε substitute boxCounterexampleShift ε into the second parameter of boxFamily ε. The source parameter domain is ε > 0.

**Definition 1.6 (Conditioning of the one-parameter family).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleKappa`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleKappa` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

Evaluate boxKappa at ε and the selected shift.

**Definition 1.7 (Least SOS degree).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleDegree`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleDegree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For positive ε the natural degree is the least cap for which the chosen family has a certificate, using the finite certificate theorem. Off the positive domain the function is extended by zero.

**Theorem 1.8 (The actual minimum degree).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_is_least`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_is_least` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every positive ε, the degree function is the least element of the set of natural caps admitting an SOS certificate for the corresponding family polynomial.

**Theorem 1.9 (Degree and existence of a bounded certificate).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_le_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every ε > 0 and real bound b the least SOS degree, cast to ℝ, is at most b exactly when some natural certificate cap has real cast at most b.

**Theorem 1.10 (Conditioning tends to positive infinity).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_kappa_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_kappa_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

As ε tends to zero through strictly positive real values, the condition number tends to positive infinity. The lower bound 2/ε holds eventually.

**Theorem 1.11 (Strict failure at every positive cutoff).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_exceeds_power`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_exceeds_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every C,a,r > 0 there exists an ε with 0 < ε < r and C times the family condition number to power a strictly less than the least SOS degree.

**Theorem 1.12 (An eventual certificate bound follows from big-O).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.exists_certificate_bound_of_is_big_o`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.exists_certificate_bound_of_is_big_o` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every real exponent a, if the real cast of the least SOS degree is big-O of the condition number to power a at the right neighborhood of zero, there exist C,r > 0 such that every 0 < ε < r admits a natural certificate cap at most C times the condition number to power a. Eventual nonnegativity permits removal of the absolute values in big-O.

**Theorem 1.13 (No eventual bounded certificate power).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_no_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_no_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

There do not exist reals a,C,r all strictly positive such that every ε with 0 < ε < r admits a natural certificate cap bounded above by C times the family condition number to power a.

**Theorem 1.14 (Counterexample to Baldi–Kočvara Conjecture 3).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.baldi_kocvara_conjecture_3_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.baldi_kocvara_conjecture_3_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The fixed triple (1 − x², 1 − y², z(1 − z)) generates an Archimedean quadratic module with nonempty feasible set. For every real ε > 0 the same selected family is nonnegative on that feasible set, satisfies the boundary Hessian conditions, and has a least natural full weighted SOS degree. Its exact BHC condition number tends to positive infinity as ε decreases to zero. There exists no real a > 0 for which the least SOS degree, cast to ℝ, is big-O of that condition number to the power a at the right neighborhood of zero. This refutes the family-wide assertion in Section 2.4 of arXiv:2612.07255v1. The parameter choices use the compactness obstruction at the face z = 1. The origin controls the BHC margin whereas the opposite face forces arbitrarily large degree.

**Definition 1.15 (Specialization of Conjecture 3 to the selected family).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For the fixed box and selected family, suppose the generators are Archimedean, the feasible set is nonempty, each positive parameter gives a nonnegative BHC polynomial with the specified least SOS degree, and the condition number tends to positive infinity through positive parameters. The conclusion asserts existence of a real a > 0 such that the real cast of the least SOS degree is big-O of the condition number to the power a at the right neighborhood of zero. The unrestricted family assertion of Conjecture 3 implies this specialization.

**Theorem 1.16 (Refutation of the family-wide power bound).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result` (`✓ std3`). ∎

*Resolves.* `Problems/baldi-kocvara-2026-conjecture-3` (refuted) by `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baldi-kocvara-2026-conjecture-3","declaration_gid":"D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The explicit family supplies every hypothesis of the closed specialization and rules out the required positive exponent. Applying the specialization to those hypotheses contradicts the negated big-O conclusion. The general assertion of Conjecture 3 implies the specialization, so the same family refutes it.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.BoxArchimedean`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.PutinarDegreeAtMostReal`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.baldi_kocvara_conjecture_3_counterexample`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleDegree`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleFamily`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleKappa`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.boxCounterexampleShift`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_is_least`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_le_iff`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_exceeds_power`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_kappa_tendsto`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_no_power_bound`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_generators_archimedean`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.exists_certificate_bound_of_is_big_o`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin](BoxBoundaryMargin.md)
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate](BoxFiniteCertificate.md)
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxGrowth](BoxGrowth.md)
