# The fixed five-by-five spectral defect

## Abstract

The squared Frobenius distance from a fixed five-by-five Gram perturbation to the sharp purity orbit.

**Theorem 1.1 (Distance comparison for every product rotation).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.all_rotations_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.all_rotations_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the real casts S and W of the rational model matrices and write R(t) = S − tW. Let P and Q be real five-by-five matrices with PᵀP = QᵀQ = I and det(P) = det(Q) = 1. For U = P ⊗ Q and T = UᵀSU, every t ≥ 0 gives ‖R(t) − T‖² − ‖R(t) − S‖² ≥ (1 − 2t)‖S − T‖², with Frobenius norms. For 0 ≤ t < 1/2 the comparison is strict whenever T differs from S. The identity pair attains the minimum, so S is the unique nearest orbit matrix.

The normalized matrix S/25 is a sharp flat purity maximizer. Its proper product rotation orbit is the full normalized maximizing class by the existing classification.

**Theorem 1.2 (Attained ratio for the fixed perturbation).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.concrete_orbit_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.concrete_orbit_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1/4 let h = 5 − λmax(R(t)) and let d be the least squared Frobenius distance from R(t) to the raw product rotation orbit above. Then h > 0 and 125/44 < d/h² ≤ 125/44 + t/100. The all-rotations comparison shows that d = ‖R(t) − S‖².

A separate feasibility check gives positive semidefiniteness and raw real product-flatness for 0 ≤ t ≤ 1. The ratio uses the deficit in the largest eigenvalue of the raw perturbation. The anchored distance formula at eigenvalue five uses the deficit in the sum of the five largest eigenvalues.

Lean checks the rational partial-transpose, projector and trace-square identities, the endpoint factorization and all 22 endpoint weights in the kernel.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.all_rotations_gap`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.concrete_orbit_ratio`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose](../../Entanglement/AbsolutePPT/RealProductFlatTranspose.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum](AnchoredFiveByFiveDefectSpectrum.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius](AnchoredFiveByFiveFrobenius.md)
