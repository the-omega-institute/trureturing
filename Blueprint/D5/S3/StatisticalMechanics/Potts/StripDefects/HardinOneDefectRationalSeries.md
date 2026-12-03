# One-defect strip generating functions

## Abstract

Five exact formal generating functions for one-defect three-colour strips.

The count a(m) uses colours 0, 1 and 2 in order of first appearance in row-major order. Exactly one horizontal, diagonal or antidiagonal bond has equal colours. Column width fixes the second dimension of the array and row height fixes the first. The series lies in the integer formal power series ring and coefficient j is the count at size j+1. This removes one power of the variable from the OEIS convention. The Formula sections credit Barker for A229529, A229530, A229535 and A229536 and Mathar for A229531.

The transfer counts labelled colourings. For each strip size a constant colouring has either zero or at least two equal-colour bonds, so every one-defect colouring uses at least two colours. Its six relabelings have one row-major canonical representative. The accepted forward weights divided by six supply the finite prefix in each case.

The coefficient of the product with the squared denominator is the truncated convolution of denominator coefficients with the strip counts. The prefix gives the displayed numerator coefficients and the recurrence makes every later coefficient zero. Each denominator has constant term one, so its square has an inverse in the integer formal power series ring.

**Definition 1.1 (Ascending polynomial coefficients).**

$$\operatorname{\mathit{poly}}\left([]\right) = 0, \operatorname{\mathit{poly}}\left(\operatorname{\mathit{List}.\mathit{cons}}\left(b, \mathit{bs}\right)\right) = b + z\operatorname{\mathit{poly}}\left(\mathit{bs}\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.poly` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229529: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229529>.

*Commentary.*

For an empty list the polynomial is zero. Prepending b replaces the polynomial p by b + zp. Thus each displayed list starts with the constant term.

**Theorem 1.2 (Column width three).**

$$\operatorname{\mathit{PowerSeries}.\mathit{mk}}\left(\lambda j \mapsto (\operatorname{\mathit{HardinA229529Strip}.a}\left(j + 1\right): \mathbb{Z})\right) = \frac{\operatorname{\mathit{poly}}\left([2, -12, 36, -32, 8]\right)}{\operatorname{\mathit{poly}}\left([1, -5, 2]\right)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229529_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229529: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229529>.

*Commentary.*

The transfer gives 2, 8, 58, 356, 2038. The recurrence starts at size 6.

**Theorem 1.3 (Column width four).**

$$\operatorname{\mathit{PowerSeries}.\mathit{mk}}\left(\lambda j \mapsto (\operatorname{\mathit{HardinA229530Strip}.a}\left(j + 1\right): \mathbb{Z})\right) = \frac{\operatorname{\mathit{poly}}\left([6, -48, 199, -274, 105]\right)}{\operatorname{\mathit{poly}}\left([1, -7, 4]\right)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229530_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229530: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229530>.

*Commentary.*

The transfer gives 6, 36, 361, 3064, 24344. The recurrence starts at size 6.

**Theorem 1.4 (Column width five).**

$$\operatorname{\mathit{PowerSeries}.\mathit{mk}}\left(\lambda j \mapsto (\operatorname{\mathit{HardinA229531Strip}.a}\left(j + 1\right): \mathbb{Z})\right) = \frac{\operatorname{\mathit{poly}}\left([16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64]\right)}{\operatorname{\mathit{poly}}\left([1, -14, 45, -15, -36, 19, -2]\right)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229531_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229531: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229531>.

*Commentary.*

The transfer gives 16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, 2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562. The recurrence starts at size 14. Mathar writes the unshifted series as 16z plus 2z squared times P divided by the square of −q. The coefficients of P in ascending order are 56, -774, 3422, -4472, -4384, 9787, -1410, -3840, 2168, -425, 28. Shifting by one power and taking a common denominator gives the numerator 16q squared plus 2zP.

**Theorem 1.5 (Row height two).**

$$\operatorname{\mathit{PowerSeries}.\mathit{mk}}\left(\lambda j \mapsto (\operatorname{\mathit{HardinA229535Strip}.a}\left(j + 1\right): \mathbb{Z})\right) = \frac{\operatorname{\mathit{poly}}\left([0, 4, -8, 4]\right)}{\operatorname{\mathit{poly}}\left([1, -2, -2]\right)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229535_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229535: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229535>.

*Commentary.*

The transfer gives 0, 4, 8, 36. The recurrence starts at size 5.

**Theorem 1.6 (Row height three).**

$$\operatorname{\mathit{PowerSeries}.\mathit{mk}}\left(\lambda j \mapsto (\operatorname{\mathit{HardinA229536Strip}.a}\left(j + 1\right): \mathbb{Z})\right) = \frac{\operatorname{\mathit{poly}}\left([0, 20, -62, 33, 40, -3, -16, 4]\right)}{\operatorname{\mathit{poly}}\left([1, -3, -4, 2]\right)^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229536_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229536: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229536>.

*Commentary.*

The transfer gives 0, 20, 58, 361, 1588, 7460, 33136, 146300. The recurrence starts at size 9.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229529_series`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229530_series`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229531_series`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229535_series`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.a229536_series`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries.poly`
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefects/HardinA229529Strip](../CrossedStripDefects/HardinA229529Strip.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefects/HardinA229530Strip](../CrossedStripDefects/HardinA229530Strip.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefects/HardinA229531Strip](../CrossedStripDefects/HardinA229531Strip.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefects/HardinA229536Strip](../CrossedStripDefects/HardinA229536Strip.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/StripDefects/HardinA229535Strip](HardinA229535Strip.md)
