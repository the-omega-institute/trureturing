# Explicit four-by-four Hermitian optimality matrix for order-19 leakage asymmetry

## Abstract

An explicit zero-nested-radical four-by-four traceless Hermitian matrix annihilated by lambda^4 - 4400 lambda^2 - 5280 lambda + 1522224 attains exact vanishing of the odd matrix Cauchy-product coefficients for 1 <= N <= 8 (orders 3 through 17) and exact nonzero order-19 value (7948599296000/21) sqrt(7341026), establishing sharpness of the order-7 off-diagonal cutoff.

Constructing an explicit traceless four-by-four Hermitian matrix H_ord19 whose entries involve only unnested square roots of rational numbers yields an integer annihilating polynomial lambda^4 - 4400 lambda^2 - 5280 lambda + 1522224.

Its off-diagonal moments obey the real degree-four Cayley-Hamilton recurrence with vanishing odd asymmetry through order 5 and exact nonzero coefficient -(2560/3) sqrt(7341026) at order 7, proving that the order-7 off-diagonal cutoff cannot be sharpened to order 5. Its diagonal imbalance Taylor coefficients vanish for k = 1..5 (orders 2 through 10) and equal -12419686400/7 at k = 6 (order 12), giving exact vanishing of the odd matrix Cauchy product for 1 <= N <= 8 (odd orders 3 through 17) and exact nonzero value (7948599296000/21) sqrt(7341026) at N = 9 (order 19).

**Definition 1.1 (Diagonal imbalance Taylor coefficient from matrix moments).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.diagTaylorCoeff`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.diagTaylorCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient of t^(2k) in |U_22(t)|^2 - |U_11(t)|^2 expressed directly from the diagonal matrix moments mu_n and nu_n.

**Definition 1.2 (Odd matrix-moment Cauchy-product reversal-asymmetry coefficient).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.matrixLeakageOddCoeff`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.matrixLeakageOddCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The degree-(2N+1) odd coefficient (1/4) sum_{m=1}^{N-1} zetaCoeff a m * diagTaylorCoeff mu nu (N - m).

**Definition 1.3 (Integer Cayley-Hamilton recurrence for H_ord19).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19Rec`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19Rec` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four-term integer linear recurrence x_{n+4} = 4400 x_{n+2} + 5280 x_{n+1} - 1522224 x_n.

**Definition 1.4 (Explicit order-19 Hermitian matrix).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.H_ord19`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.H_ord19` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A traceless 4x4 Hermitian matrix with unnested square-root entries annihilated by lambda^4 - 4400 lambda^2 - 5280 lambda + 1522224.

**Theorem 1.5 (Exact algebraic certificate for H_ord19).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19_witness_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19_witness_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

H_ord19 is Hermitian and traceless, satisfies H^4 - 4400 H^2 - 5280 H + 1522224 I = 0, yields off-diagonal moments obeying SatisfiesCH4 (-4400) 5280 1522224, has diagonal matrix-power real parts identically equal to ord19Rec 1 11 396 4516 and ord19Rec 1 (-13) 444 (-7772) for all n, has diagonal imbalance coefficients vanishing for k = 1..5 and equal to -12419686400/7 at k = 6, has off-diagonal coefficients vanishing for m = 0, 1, 2 and equal to -(2560/3) sqrt(7341026) at m = 3, and has matrix Cauchy-product coefficients vanishing for 1 <= N <= 8 and equal to (7948599296000/21) sqrt(7341026) at N = 9.

**Theorem 1.6 (Existential sharpness of the order-7 off-diagonal cutoff).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.exists_order7_ch4_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.exists_order7_ch4_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exist real parameters e2, e3, e4 and a complex sequence a obeying SatisfiesCH4 e2 e3 e4 a such that zetaCoeff a m = 0 for m = 0, 1, 2 while zetaCoeff a 3 < 0.

## References

- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.H_ord19`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.diagTaylorCoeff`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.exists_order7_ch4_sharpness`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.matrixLeakageOddCoeff`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19Rec`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness.ord19_witness_certificate`
- Dependency: [D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff](ObservableLeakageOrder19Cutoff.md)
