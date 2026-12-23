# Dyadic localization for any finite number of source cells

## Abstract

A sufficiently narrow finite comb localizes the native Weil prime term to dyadic addresses.

**Definition 1.1 (The source support).**

$$\forall N \in Nat, e \in Real, x \in Real,\; x \in \operatorname{nCellSupport}\left(N, e\right) \iff \exists j \in \operatorname{Fin}\left(N\right),\; (\left(j - \frac{N - 1}{2}\right) \cdot \operatorname{log}\left(2\right) - e \le x \land x \le \left(j - \frac{N - 1}{2}\right) \cdot \operatorname{log}\left(2\right) + e)$$

*Formalization.* `D5/S3/Weil/Separator/NCellPrimeLocalization.nCellSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cell centers are c(N,j)=(j-(N-1)/2) log 2 for j in Fin N. Subtraction N-1 is natural subtraction, so it is zero when N is zero. The support is empty for N=0 or negative half-width.

**Definition 1.2 (The allowed integer addresses).**

$$\forall N \in Nat, n \in Nat,\; n \in \operatorname{dyadicAddresses}\left(N\right) \iff \exists k \in Nat,\; (1 \le k \land k \le N - 1 \land n = 2^{k})$$

*Formalization.* `D5/S3/Weil/Separator/NCellPrimeLocalization.dyadicAddresses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The address set is the image of k mapped to 2 to the power k on the closed natural interval from one to N-1. It is empty for N=0 and N=1. For N=5 it consists of 2, 4, 8 and 16.

**Theorem 1.3 (Support overlap identifies an exact dyadic shift).**

$$\forall N \in Nat, e \in Real, x \in Real, n \in Nat,\; (2 \cdot e < \frac{1}{2^{N - 1} + 1} \land 2 \le n \land x \in \operatorname{nCellSupport}\left(N, e\right) \land x - \operatorname{log}\left(n\right) \in \operatorname{nCellSupport}\left(N, e\right)) \Rightarrow n \in \operatorname{dyadicAddresses}\left(N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/NCellPrimeLocalization.dyadic_of_n_cell_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Since the width threshold is at most one half and log 2 exceeds one half, overlap at log n for n at least two forces the first cell index to exceed the second. Their difference k lies between one and N-1, and log n is within 2e of k log 2. Put m=2^k. If n and m differ, the log_nat_step_lower estimate and reciprocal monotonicity give a logarithmic gap at least 1/(2^(N-1)+1), a contradiction. The rational width condition is sufficient; no assertion of sharpness is made.

**Theorem 1.4 (An exact finite identity for the original prime term).**

$$\forall f \in WeilTestFunction, N \in Nat, e \in Real,\; (2 \cdot e < \frac{1}{2^{N - 1} + 1} \land \operatorname{tsupport}\left(f\right) \subseteq \operatorname{nCellSupport}\left(N, e\right)) \Rightarrow \operatorname{primeTerm}\left(\operatorname{convolutionSquare}\left(f\right)\right) = \sum_{n \in \operatorname{dyadicAddresses}\left(N\right)} \operatorname{primeSummand}\left(\operatorname{convolutionSquare}\left(f\right), n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/NCellPrimeLocalization.prime_term_eq_dyadic_addresses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every excluded integer n at least two, two nonzero source factors in the convolution-square integral would give the forbidden support overlap. Thus the integrand vanishes pointwise. The von Mangoldt factor removes zero and one, so the infinite prime term is exactly the displayed finite sum, retaining its complex correlations and arithmetic weights. The result holds for every natural N and real e satisfying the width bound, without assuming RH. It supplies the arithmetic localization for the mixed Schur problem; it asserts neither that norm bound nor Weil positivity.

## References

- Truth anchor: `D5/S3/Weil/Separator/NCellPrimeLocalization.dyadicAddresses`
- Truth anchor: `D5/S3/Weil/Separator/NCellPrimeLocalization.dyadic_of_n_cell_support`
- Truth anchor: `D5/S3/Weil/Separator/NCellPrimeLocalization.nCellSupport`
- Truth anchor: `D5/S3/Weil/Separator/NCellPrimeLocalization.prime_term_eq_dyadic_addresses`
- Dependency: [D5/S3/Weil/Separator/SparsePrimeLocalization](SparsePrimeLocalization.md)
