# Finite optimization of atomic survival correction

## Abstract

The best uniform correction for a finite atomic reference measure has finite primal and dual certificates.

**Theorem 1.1 (Exact epigraph on the threshold grid).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_sup_epigraph`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_sup_epigraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use finitely many distinct positive sites wᵢ with positive masses mᵢ. The finite knot set contains zero and all the sites. The residual R is affine on each closed interval between consecutive knots and constant after the last knot. For any error level e, the existence of a correction with uniform error at most e over all nonnegative thresholds is equivalent to feasibility of the following finite constraints.

The positive and negative masses pᵢ and nᵢ are nonnegative and satisfy pᵢ+nᵢ ≤ Δmᵢ. Their difference sums to the required signed mass, and their two sums are bounded by their respective budgets. At each nonnegative knot t, require |R(t)+∑ᵢ(pᵢ−nᵢ) max(1−t/wᵢ,0)| ≤ e. The resulting profile takes the value (pᵢ−nᵢ)/mᵢ at wᵢ. Overlap of the two masses at one site can only consume budget.

Between adjacent knots the signed residual is affine. Its absolute value is bounded by the larger absolute endpoint value. Beyond the final knot the survival contribution vanishes and the residual is constant.

**Theorem 1.2 (Attainment and a matching dual certificate).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_lp_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_lp_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same site and residual assumptions, suppose at least one profile is feasible. The finite program minimizes the nonnegative error coordinate e. Its rows are the site caps, the two inequalities specifying the signed mass, the two part budgets, and the two inequalities at each nonnegative knot. Write these rows as A x ≤ b with objective c·x, where c selects e.

There is a feasible profile attaining the smallest uniform error and a nonnegative dual vector y with −Aᵀ y ≤ c. The attained error equals −b·y. Every dual vector satisfying these inequalities gives a lower bound by the same objective formula.

Finite strong duality gives matching values after embedding the real coefficients into the extended linear program. The zero dual vector supplies dual feasibility because the objective coefficients are nonnegative. Weak duality and the epigraph equivalence transfer the two certificate bounds to the original atomic profiles.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_lp_certificate`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph.atomic_sup_epigraph`
- Dependency: [D5/S3/Analytic/Convexity/FiniteStrongDuality](../../Analytic/Convexity/FiniteStrongDuality.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/GlobalSurvivalQuantization](GlobalSurvivalQuantization.md)
