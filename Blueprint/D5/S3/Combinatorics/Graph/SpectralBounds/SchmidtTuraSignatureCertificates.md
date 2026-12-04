# Checking signature certificates

## Abstract

Exact certificates for signature generators and their complement.

**Theorem 1.1 (Exact masked inertia).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.maskedInertia_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.maskedInertia_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale the odd coordinates by √2 to get an integral matrix. The certificate checks the two scaled inverse identities and the full diagonal congruence. Positive and negative diagonal weights give the two strict indices, with zero weights contributing to nullity. The mask uses zero entries at every unbounded coordinate.

**Theorem 1.2 (Complement of the upward cones).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.complement_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.complement_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with every coordinate unbounded. A positive signature fails to dominate a generator exactly when at least one coordinate is below the corresponding generator entry. Intersect each existing box with those coordinate bounds and remove contained boxes. Induction gives the complete complement in the positive domain.

**Theorem 1.3 (Soundness of the checker).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.check_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.check_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful check supplies positive generator sizes, pairwise incomparability, the exact generator inertia, the principal positive-index bound for each box and coverage of every positive signature outside the upward closure. The three- and four-level graph theorems consume these facts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.check_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.complement_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.maskedInertia_sound`
- Dependency: [D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge](SchmidtTuraProblem82Bridge.md)
