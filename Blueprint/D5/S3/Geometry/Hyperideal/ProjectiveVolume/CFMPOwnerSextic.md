# Owner-averaged sextic coefficient for the corrected CFMP carrier

## Abstract

Owner-averaged sextic coefficient for the corrected CFMP carrier

**Theorem 1.1 (The two incident face jets determine the quintic angle coefficient).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.local_sineSquared_sextic`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.local_sineSquared_sextic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare the degree-four and degree-six coefficients in the squared-sine equation after retaining the two incident face determinants and the cell determinant. This is a finite polynomial identity; the analytic signed branch and error bounds are not part of the Lean conclusion.

**Theorem 1.2 (Owner-weighted cubic symmetry eliminates the inverse derivative).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_deficit_six`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_deficit_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pull the symmetric sector cubic back along the actual owner map, which can identify different slots. Euler homogeneity converts the inverse derivative contraction into three times the weighted square of the owner-averaged cubic. The denominator twelve is the sextic straight-ray Schläfli coefficient; the analytic geometry needed to supply this coefficient is separate.

**Theorem 1.3 (Squaring individual sectors gives exactly a within-owner variance error).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_square_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_square_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of sector squares minus the owner-weighted square of the averages equals the sum of squared residuals from the owner means. The local-square shortcut always overestimates the sextic term, with a quarter of this variance as its error.

**Theorem 1.4 (The regular ray has positive sextic coefficient 125/6).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.regular_deficit_fixture`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.regular_deficit_fixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The regular inverse scalar starts with coefficients one, five twelfths and twenty-five ninety-sixths. The fixed ledger has 960 sectors, giving undoubled volume deficit coefficients 240, 50 and 125/6.

**Theorem 1.5 (The 1:100 positive-angle ray has a negative sextic coefficient).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.anisotropic_deficit_fixture`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.anisotropic_deficit_fixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A six-column incidence tally records the six local edge types of the ray with owners 1 and 24 at ratio one and all others one hundredth. The Lean kernel evaluates the actual local cosh, face and cell determinant formulas and this compressed tally exactly. Extraction of the tally from the 160-cell incidence data is separately replayed. The sextic coefficient has both signs on this fixed carrier; the full analytic volume argument and general CFMP are not established here.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.anisotropic_deficit_fixture`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.local_sineSquared_sextic`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_deficit_six`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_square_defect`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.regular_deficit_fixture`
