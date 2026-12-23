# Quadratic enhancements and their exact absolute response fibers

## Abstract

Marked mod-four quadratic Gauss responses

Fix a finite binary vector space, a symmetric nondegenerate bilinear pairing, and at least one enhancement into the additive group of residues modulo four. The polar term uses the additive embedding sending the nonzero binary element to two. The complex phase is Mathlib's additive character associated to the primitive fourth root i. Each probe is a fixed, labeled vector; simultaneous relabeling is a different comparison problem. This realizes the finite algebraic target of research direction C1 in https://github.com/the-omega-institute/trureturing-books/pull/8173.

**Theorem 1.1 (The pairing fixes the parity of every enhancement value).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.parity`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the enhancement law to a vector added to itself. Its sum is zero, so the mod-four identity forces reduction modulo two to equal the diagonal pairing.

**Theorem 1.2 (Two enhancements differ by twice a linear binary functional).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.difference_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.difference_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Their polar terms cancel under subtraction. The difference has even values, and the inverse of the additive embedding on even residues is a linear functional. This construction does not identify the additive embedding with a ring map.

**Theorem 1.3 (Every enhancement is a twist of a chosen base enhancement).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_differenceVector`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_differenceVector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the existing linear equivalence from a nondegenerate pairing to the vector-space dual. Its inverse turns the difference functional into the twisting vector. The theorem assumes a base enhancement; it does not assert a geometric realization.

**Theorem 1.4 (The twisting vector is unique).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of twisted enhancements cancels the base value. Injectivity of the even embedding and nondegeneracy of the pairing then give equality of the vectors.

**Theorem 1.5 (Normalized responses have the linear annihilator ambiguity).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_twist_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_twist_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After division by the nonzero zero-background response, a twist is invisible precisely when its vector is orthogonal to the span of the probes. This comparison has no remaining mod-four baseline condition.

**Theorem 1.6 (Normalized responses reconstruct all enhancements exactly for spanning probes).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the pairing torsor to compare any two enhancements. The normalized ambiguity is trivial exactly when the probe span has zero orthogonal complement, which nondegeneracy identifies with spanning the full space. Empty probes and dimension zero are included. A measured ratio still requires its baseline measurement; this result does not count raw absolute samples.

**Theorem 1.7 (Absolute response equality retains a mod-four baseline condition).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_twist_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_twist_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the generic finite quadratic-phase Gauss theorem through the faithful fourth-root character. A twist is invisible at a probe precisely when the enhancement value at the twisting vector plus twice its pairing with that probe is zero modulo four. The response is the unnormalized sum; division by the common positive square root of the space cardinality preserves every equality here.

**Theorem 1.8 (The full fiber is an orthogonality condition and one baseline equation).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose one probe from a nonempty probe set and span all probe differences from it. The invisible twisting vectors lie in the orthogonal complement of this span and satisfy the single baseline equation at the chosen probe. This final zero set need not be a linear subspace. Removing the baseline equation would incorrectly replace absolute responses by normalized response ratios.

**Theorem 1.9 (Isotropic vectors exactly obstruct reconstruction of all enhancements).**

Lean statement: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty probe set, absolute responses distinguish all enhancements exactly when the probe-difference orthogonal complement contains no nonzero vector whose self-pairing is zero. For necessity, a nonzero isotropic vector allows a base enhancement to be adjusted so that its twist is invisible. This is a statement about injectivity on all enhancements: it does not claim that every individual enhancement has an invisible twist whenever injectivity fails.

These are finite algebraic reconstruction statements. They do not construct a Pin-minus surface, prove a bordism classification, identify a Wilson-Dirac Pfaffian with a Gauss response, or establish continuum convergence of a lattice model.

## References

- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_fiber_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_injective_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.absolute_twist_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.difference_spec`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_injective_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.normalized_twist_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.parity`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_differenceVector`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/QuadraticEnhancement.twist_injective`
- Dependency: [D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss](MarkedQuadraticGauss.md)
