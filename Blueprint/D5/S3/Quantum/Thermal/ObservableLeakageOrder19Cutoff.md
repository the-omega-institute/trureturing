# Order-19 finite-jet cutoff for four-dimensional observable-algebra leakage

## Abstract

Reversal asymmetry of four-dimensional observable-algebra leakage obeys an exact order-19 finite-jet cutoff from the real traceless degree-four Cayley-Hamilton recurrence and the six-gap diagonal annihilator.

For the factored reversal-asymmetry product 4 Delta(t) = zeta(t) D(t), the odd off-diagonal factor zeta(t) is built from complex moments a_n satisfying a real traceless degree-four Cayley-Hamilton recurrence, while the even diagonal imbalance D(t) is governed by the six squared Bohr gaps of four real eigenvalues.

Vanishing of the odd Taylor coefficients through order 7 forces zeta(t) to vanish identically, and vanishing of the even diagonal moments through order 12 forces D(t) to vanish identically. Consequently, vanishing of the combined odd Cauchy-product jet through order 19 forces every odd coefficient to vanish identically.

**Definition 1.1 (Odd off-diagonal asymmetry Taylor coefficient).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex moment sequence a_n, zetaCoeff a m gives the coefficient of t^(2m+1) in 4 Im(E(t)* O(t)).

**Definition 1.2 (Even Bohr-gap diagonal imbalance moment).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For four real eigenvalues lam and weights p, q, diagGapMoment lam p q k is twice the weighted sum over pairs i < j of (p_i p_j - q_i q_j) (lam_i - lam_j)^(2k).

**Definition 1.3 (Real traceless degree-four Cayley-Hamilton recurrence).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.SatisfiesCH4`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.SatisfiesCH4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Predicate stating that a_0 = 0 and a_n = -e2 a_{n-2} + e3 a_{n-3} - e4 a_{n-4} for all n >= 4.

**Definition 1.4 (Odd Cauchy-product reversal-asymmetry coefficient).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.leakageOddCoeff`

*Formalization.* `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.leakageOddCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The degree-(2N+1) odd coefficient (1/4) sum_{m=1}^{N-1} zetaCoeff a m * ((-1)^(N-m-1) / (2(N-m))!) diagGapMoment lam p q (N - m).

**Theorem 1.5 (Order-7 off-diagonal Cayley-Hamilton cutoff).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff_all_zero_of_three_five_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff_all_zero_of_three_five_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a obeys SatisfiesCH4 e2 e3 e4 a and zetaCoeff a 1 = zetaCoeff a 2 = zetaCoeff a 3 = 0, then zetaCoeff a m = 0 for every natural m.

**Theorem 1.6 (Order-12 diagonal six-gap cutoff).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment_all_zero_of_first_six`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment_all_zero_of_first_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real eigenvalues lam and weights p, q on Fin 4, if diagGapMoment lam p q k = 0 for k = 1, 2, 3, 4, 5, 6, then diagGapMoment lam p q k = 0 for every k >= 1.

**Theorem 1.7 (Combined order-19 finite-jet cutoff).**

Lean statement: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.order19_finite_jet_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.order19_finite_jet_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under SatisfiesCH4 e2 e3 e4 a, vanishing of leakageOddCoeff a lam p q N for every 1 <= N <= 9 forces leakageOddCoeff a lam p q N = 0 for all natural N.

## References

- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.SatisfiesCH4`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.diagGapMoment_all_zero_of_first_six`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.leakageOddCoeff`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.order19_finite_jet_cutoff`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff`
- Truth anchor: `D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.zetaCoeff_all_zero_of_three_five_seven`
