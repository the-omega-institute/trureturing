# Triangle law for one-qubit marginals of three-qubit pure states

## Abstract

The smaller eigenvalues of the three one-qubit reduced density matrices of a three-qubit pure state satisfy the triangle inequalities.

Let psi be a unit vector in C^2 tensor C^2 tensor C^2, written by its computational-basis amplitudes psi(i,j,k). Each one-qubit reduced density matrix rho_s is a two-by-two Hermitian matrix of trace one. Its smaller eigenvalue lambda_s is (1 - sqrt(1 - 4 det rho_s))/2. The three numbers lambda_1, lambda_2 and lambda_3 obey the three triangle inequalities.

**Definition 1.1 (First one-qubit marginal).**

Lean statement: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.firstMarginal`

*Formalization.* `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.firstMarginal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry (i, i') of the first marginal is the sum over j and k of psi(i,j,k) times the complex conjugate of psi(i',j,k); this is the partial trace over the second and third qubits of the projector onto psi.

**Definition 1.2 (Second one-qubit marginal).**

Lean statement: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.secondMarginal`

*Formalization.* `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.secondMarginal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The second marginal traces out the first and third qubits.

**Definition 1.3 (Third one-qubit marginal).**

Lean statement: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.thirdMarginal`

*Formalization.* `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.thirdMarginal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The third marginal traces out the first and second qubits.

**Definition 1.4 (Smaller eigenvalue formula).**

Lean statement: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.smallerEigenvalue`

*Formalization.* `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.smallerEigenvalue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a two-by-two complex matrix rho the number (1 - sqrt(1 - 4 Re det rho))/2. For a trace-one Hermitian matrix it is the smaller root of the characteristic polynomial, as the spectrum theorem below proves for the three marginals.

**Theorem 1.5 (The formula gives the smaller marginal eigenvalue).**

Lean statement: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.marginal_smaller_eigenvalue_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.marginal_smaller_eigenvalue_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every unit amplitude psi and each of its three one-qubit marginals rho, both lambda and 1 - lambda are zeros of det(rho - t I), and 0 <= lambda <= 1 - lambda. Hence lambda is the smaller eigenvalue of rho and 1 - lambda the larger one.

**Theorem 1.6 (Triangle law for the smaller marginal eigenvalues).**

$$\lambda_1\leq\lambda_2+\lambda_3, \lambda_2\leq\lambda_3+\lambda_1, \lambda_3\leq\lambda_1+\lambda_2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.marginal_smaller_eigenvalue_triangle` (`✓ std3`). ∎

*Citation.* A. Higuchi; A. Sudbery; J. Szulc (2003). *One-qubit reduced states of a pure many-qubit state: polygon inequalities*. DOI: [10.1103/PhysRevLett.90.107902](https://doi.org/10.1103/PhysRevLett.90.107902). URL: <https://arxiv.org/abs/quant-ph/0209085>.

*Commentary.*

For every complex amplitude psi with sum of |psi(i,j,k)|^2 equal to one, the smaller eigenvalues of the three one-qubit marginals satisfy all three triangle inequalities. Let μᵢ = 1 − λᵢ. Choose Rayleigh-maximizing unit vectors on qubits two and three and contract the amplitude against their tensor product. Lagrange’s identity bounds the squared contraction norm below by μ₂ + μ₃ − 1. Cauchy–Schwarz and the first marginal’s Rayleigh bound put it at most μ₁. Cyclic relabelling gives the other two inequalities. Higuchi, Sudbery and Szulc (2003), display (2), state the polygon inequalities for n qubits. This is the necessity direction for three qubits.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.firstMarginal`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.marginal_smaller_eigenvalue_spec`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.marginal_smaller_eigenvalue_triangle`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.secondMarginal`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.smallerEigenvalue`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/ThreeQubitMarginalTriangle.thirdMarginal`
