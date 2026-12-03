# Hanna's floor prefix products

## Abstract

Finite prefix estimates for Hanna's floor products and their weighted root limits.

For each natural n, the prefix of length m multiplies floor(n/k) over 1 through m. The empty product is one. Let P(n) be the prefix of length n and let a(n) be the sum of all prefixes. The constant c is the sum of log(j)/(j*(j+1)) over positive j, as in OEIS A075885 revision 28.

**Theorem 1.1 (Sharp plateau and exponential comparison).**

Lean statement: `D5/S3/ArithSums/HannaFloorPrefixEstimates.plateauAndExponential`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/HannaFloorPrefixEstimates.plateauAndExponential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul D. Hanna; OEIS Foundation Inc. (2002). *OEIS A075885 revision 28: Hanna's floor-prefix root-limit conjecture*. URL: <https://oeis.org/A075885>.

*Commentary.*

Write h=floor(n/2) and g=floor(n/3). The factors from h+1 through n equal one, so the last n-h+1 prefixes all equal P(n). The normalized deficit n-h+2-a(n)/P(n) lies in (0, 2^(g-h)]. Every factor from g+1 through h equals two and halves the deficit. The bound at g is one. It follows that a(n) is asymptotic to (n/2) times P(n). Each prefix is at most n^m/m!, giving a(n) at most exp(n). The normalized roots tend to exp(c-1). The logarithmic increments divided by their indices are bounded by a telescoping series of sum one, with strict inequality at the first term.

**Theorem 1.2 (Threshold identity and finite logarithmic errors).**

Lean statement: `D5/S3/ArithSums/HannaFloorPrefixEstimates.logarithmicBounds`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/HannaFloorPrefixEstimates.logarithmicBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul D. Hanna; OEIS Foundation Inc. (2002). *OEIS A075885 revision 28: Hanna's floor-prefix root-limit conjecture*. URL: <https://oeis.org/A075885>.

*Commentary.*

The log of each quotient expands as a telescoping sum of increments log(j/(j-1)). Each increment occurs floor(n/j) times. Rounding loses at most the sum of increments, which is log(n). The omitted tail of the increment series divided by the indices is at most 1/n. For n>0, log(P(n)) lies between n*c-log(n)-1 and n*c. The bounds P(n) <= a(n) <= (n+1)*P(n) put log(a(n)) between the same lower bound and n*c+log(n+1).

**Definition 1.3 (Geometrically weighted prefixes).**

Lean statement: `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedSum`

*Formalization.* `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul D. Hanna; OEIS Foundation Inc. (2002). *OEIS A075885 revision 28: Hanna's floor-prefix root-limit conjecture*. URL: <https://oeis.org/A075885>.

*Commentary.*

The name of OEIS A208060 revision 13 uses weight 2^m at length m. The same expression here uses a real base t.

**Definition 1.4 (Prefixes with factors weighted inside the product).**

Lean statement: `D5/S3/ArithSums/HannaFloorPrefixEstimates.printedSum`

*Formalization.* `D5/S3/ArithSums/HannaFloorPrefixEstimates.printedSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul D. Hanna; OEIS Foundation Inc. (2002). *OEIS A075885 revision 28: Hanna's floor-prefix root-limit conjecture*. URL: <https://oeis.org/A075885>.

*Commentary.*

The formula in OEIS A208060 revision 13 places 2^k inside the k-th factor. The resulting weight at length m is 2^(m*(m+1)/2).

**Theorem 1.5 (Limits for the two weighted sums).**

Lean statement: `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedRootLimits`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedRootLimits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul D. Hanna; OEIS Foundation Inc. (2002). *OEIS A075885 revision 28: Hanna's floor-prefix root-limit conjecture*. URL: <https://oeis.org/A075885>.

*Commentary.*

For t at least one, the geometric sum is bounded below by its last term and above by t^n times a(n). The factor n+1 in the bound for a(n)/P(n) has root tending to one, so the limit is t*exp(c). The last term of the printed sum gives a root at least 2^((n+1)/2) for each positive n, so its roots tend to positive infinity.

## References

- Truth anchor: `D5/S3/ArithSums/HannaFloorPrefixEstimates.logarithmicBounds`
- Truth anchor: `D5/S3/ArithSums/HannaFloorPrefixEstimates.plateauAndExponential`
- Truth anchor: `D5/S3/ArithSums/HannaFloorPrefixEstimates.printedSum`
- Truth anchor: `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedRootLimits`
- Truth anchor: `D5/S3/ArithSums/HannaFloorPrefixEstimates.weightedSum`
- Dependency: [D5/S3/ArithSums/HannaA075885FloorGrowth](HannaA075885FloorGrowth.md)
