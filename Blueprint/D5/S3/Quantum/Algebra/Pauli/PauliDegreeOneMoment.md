# The fourth moment of degree-one Pauli operators

## Abstract

A sharp fourth-moment estimate for complex qubit operators supported on Pauli words of weight at most one.

Use the actual I, X, Y, Z matrices on n qubits, with the usual imaginary Y entries. Degree at most one allows an arbitrary complex identity coefficient and arbitrary complex single-site Pauli coefficients. Hermiticity, positivity and trace zero are not assumed. Write S(B)=Re Tr(B†B) and T(B)=Re Tr((B†B)^2).

**Theorem 1.1 (The sharp moment bound).**

$$\forall n \in \mathrm{Nat},\; \forall B \in \operatorname{RegisterMatrix}\left(n\right),\; (\operatorname{HasDegree}\left(1, B\right)) \Rightarrow (2^{n} \cdot (n + 1) \cdot \operatorname{T}\left(B\right) \le (3 \cdot n + 1) \cdot \operatorname{S}\left(B\right)^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment.degree_one_fourth_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand B=aI+sum_i b_i·σ_i and let A=|a|^2, r_i=sum_k |b_ik|^2, s_i=sum_k b_ik^2, R=sum_i r_i and U=sum_i s_i. The normalized second moment is A+R. The normalized fourth moment equals A^2+4AR+2R^2+2 Re(conj(a)^2 U)+|U|^2-2 sum_i |s_i|^2. Tensor traces eliminate singleton sites, and single-site Pauli multiplication supplies the remaining local terms. The inequalities |U|≤R and |U|^2≤n sum_i |s_i|^2 reduce the estimate for n at least two to a square proportional to (nA-R)^2. The zero-site case is scalar equality. For one site, the difference 2(A+R)^2-T(B)/2 is the squared modulus |a^2-s|^2.

**Theorem 1.2 (Equality occurs for every natural n).**

$$\forall n \in \mathrm{Nat},\; \exists B \in \operatorname{RegisterMatrix}\left(n\right),\; (\operatorname{HasDegree}\left(1, B\right)) \land \left((\neg B = 0) \land (2^{n} \cdot (n + 1) \cdot \operatorname{T}\left(B\right) = (3 \cdot n + 1) \cdot \operatorname{S}\left(B\right)^{2})\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment.degree_one_fourth_moment_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit operator I+sum_i Z_i has nonzero identity coefficient and attains equality for every n, including zero: A=1, R=n and s_i=r_i=1. Dividing the inequality by 2^(2n)(n+1) gives the sharp normalized coefficient (3n+1)/(n+1). At n=3 this coefficient is 5/2, and the unnormalized bound is 16T(B)≤5S(B)^2.

This moment estimate applies to every complex degree-one operator. It supplies a norm obstruction used in Pauli tomography; the estimate alone does not state a uniqueness-among-all-states criterion or resolve the general UDP-to-UDA question.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment.degree_one_fourth_moment`
- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment.degree_one_fourth_moment_sharp`
- Dependency: [D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank](PauliDegreeRank.md)
