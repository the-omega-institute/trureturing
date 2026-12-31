# A fourth-moment bound for complex degree-two Pauli operators

## Abstract

A finite exact Pauli certificate feeds a fourth-moment bound and a strict nuclear norm gap for every complex four-qubit operator of degree at most two.

Use the actual I, X, Y, Z tensor matrices on four qubits, with Y[0,1]=-i and Y[1,0]=i. RegisterMatrix 4 is the full complex 16 by 16 matrix space. HasDegree 2 allows every complex coefficient on the 67 Pauli words of weight at most two, including identity. There is no Hermitian, positive, normal or trace-zero premise. Write S(B)=Re Tr(B†B) and T(B)=Re Tr((B†B)^2). The norm in the second matrix theorem is the Euclidean operator norm; traceNorm is the sum of singular values.

**Theorem 1.1 (The actual block and residual checks).**

$$\mathrm{LiteralKernelObligations}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.literal_kernel_obligations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

LiteralKernelObligations is the conjunction checkBlockMaps directData=true and checkRepresentatives directData literalH literalK=true. The first conjunct retains every holomorphic and mixed map, sign, location, row and coverage condition. The second retains the exact scaling, entries, symmetry and row domination for all ten actual residual representatives. The consumer assembles these two exact predicates from their certificate declarations.

**Theorem 1.2 (The complete finite certificate).**

$$\mathrm{FiniteCertificate}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.finite_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

FiniteCertificate is the existing DegreeTwoMomentConclusion structure on actualData=directData and integerData=integerGrams. Its four fields are integer/rational Gram compatibility, all supported integer rows, all exact pair coverage, and LiteralKernelObligations. The row and coverage folds retain all 67 first coordinates and all 2278 sorted pairs. These fields are finite acceptance inputs, not assumptions of the matrix conclusions below.

**Theorem 1.3 (The complex matrix moment bound).**

$$\forall B \in \operatorname{RegisterMatrix}\left(4\right),\; (\operatorname{HasDegree}\left(2, B\right)) \Rightarrow (3200 \cdot \operatorname{T}\left(B\right) \le 1599 \cdot \operatorname{S}\left(B\right)^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof path uses supported_coefficients_checked on the actual 67-coordinate coefficient carrier and the Gram lower bound supplied by the complete block and residual checks. NativeDegreeTwoEnumeration covers every actual Pauli word of degree at most two and transfers the complex coefficient inequality to an arbitrary RegisterMatrix 4. The conclusion retains the exact constants 3200 and 1599; no numerical approximation or Hermitian specialization occurs.

**Theorem 1.4 (The strict nuclear and operator norm gap).**

$$\forall B \in \operatorname{RegisterMatrix}\left(4\right),\; (\operatorname{HasDegree}\left(2, B\right)) \Rightarrow ((\neg B = 0) \Rightarrow (2 \cdot \operatorname{operatorNorm}\left(B\right) < \operatorname{traceNorm}\left(B\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_nuclear_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same finite certificate feeds DegreeTwoMomentConclusion.nuclear_gap_of_finite_certificate. The singular-value concentration argument converts the fourth-moment inequality into 2 times the operator norm being strictly below the trace norm. Nonzeroness is required only for this strict conclusion. This declaration has no extra spectral-vector or finite-check premise.

These are the four-qubit degree-two matrix conclusions. The original universal assertion that every globally UDP raw-Pauli set is UDA remains unresolved here. A tomography measurement application requires its own exact measurement/kernel identification; it is not a further theorem of this consumer.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_nuclear_gap`
- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative`
- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.finite_certificate`
- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.literal_kernel_obligations`
