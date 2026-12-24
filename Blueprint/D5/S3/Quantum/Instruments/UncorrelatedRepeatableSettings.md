# Pairwise uncorrelated repeatable settings

## Abstract

A family of repeatable two-valued measurements, each of which leaves every other one with probability 1/2 for both outcomes, has at most d^2 - 1 members in complex dimension d >= 1, and a nonempty family has at most d^2 - 2 when d is odd.

**Theorem 1.1 (Counting settings, and the case of d^2 - 1 settings).**

$$\begin{aligned}\forall d,n\in \mathbb{N}, \forall A,U,V\in (\operatorname{Fin}\left(n\right) \to \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right)),\\(\forall i \in \operatorname{Fin}\left(n\right),\; (\operatorname{PosSemidef}\left(1-A\left(i\right)\right)) \land (\operatorname{PosSemidef}\left(1+A\left(i\right)\right))) \Rightarrow\\(\forall i \in \operatorname{Fin}\left(n\right),\; (\operatorname{PosSemidef}\left(U\left(i\right)\right)) \land (\operatorname{Tr}\left(U\left(i\right)\right) = 1)) \Rightarrow (\forall i \in \operatorname{Fin}\left(n\right),\; (\operatorname{PosSemidef}\left(V\left(i\right)\right)) \land (\operatorname{Tr}\left(V\left(i\right)\right) = 1)) \Rightarrow\\(\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; \operatorname{Tr}\left(U\left(i\right) A\left(j\right)\right) = \operatorname{ite}\left(i = j, 1, 0\right)) \Rightarrow\\(\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; \operatorname{Tr}\left(V\left(i\right) A\left(j\right)\right) = \operatorname{ite}\left(i = j, -1, 0\right)) \Rightarrow\\\operatorname{LinearIndependent}\left(\mathbb{C}, A\right) \land\\(n+\operatorname{finrank}\left(\mathbb{C}, \operatorname{span}\left(\mathbb{C}, \{U\left(i\right)+V\left(i\right) \mid i\in \operatorname{Fin}\left(n\right)\}\right)\right) \le d^{2}) \land\\(0 < n \Rightarrow n+1 = d^{2} \Rightarrow (\operatorname{Even}\left(d\right)) \land (\forall i \in \operatorname{Fin}\left(n\right),\; (U\left(i\right) = \frac{1}{d} \cdot (1+A\left(i\right))) \land ((V\left(i\right) = \frac{1}{d} \cdot (1-A\left(i\right))) \land (A\left(i\right) A\left(i\right) = 1)))) \land\\(0 < n \Rightarrow \operatorname{Odd}\left(d\right) \Rightarrow n+2 \le d^{2})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Instruments/UncorrelatedRepeatableSettings.uncorrelated_settings_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A setting i is a measurement with two outcomes. Its effects are (1 + A(i))/2 and (1 - A(i))/2, and U(i) and V(i) are the density matrices left after the outcomes + and -. The readings of A(i) on its own two states are 1 and -1, so an immediate repetition gives the same outcome with certainty. The readings of A(j) on the states of a different setting i are 0, so both outcomes of j then have probability 1/2. The span is taken over the complex numbers and finrank is its complex dimension. The sums U(i) + V(i) are Hermitian, so this is also the real dimension of their real span. The quotient 1/d is taken in the complex numbers.

Half the difference of the readings on U(i) and V(i) is 1 at A(i) and 0 at every other A(j). This gives linear independence. The sum of the two readings is 0 at every A(j), so the span of the A(j) and the span of the sums U(i) + V(i) are orthogonal for the pairing Tr(XY), which is nondegenerate on the space of d by d matrices. The dimension bound follows. These two parts use only the values of the readings.

Two positive semidefinite matrices whose product has trace 0 have product 0. Applied to U(i) and 1 - A(i), and to V(i) and 1 + A(i), this gives U(i)A(i) = U(i) and V(i)A(i) = -V(i), so A(i) commutes with U(i) + V(i). Let there be n = d^2 - 1 settings, with n at least 1. By the dimension bound the sums lie on one line, and since they all have trace 2 they are equal to one matrix T. Every A(i) commutes with T and is orthogonal to T. If T is not a scalar matrix, the matrices that commute with T form a proper subspace, and that subspace contains T, which is not orthogonal to itself. The A(i) then span at most d^2 - 2 dimensions, a contradiction. So T is the scalar matrix of trace 2.

For T = (2/d)1 the matrix P = (1 + A(i))/2 satisfies (2/d)P = U(i) and U(i)P = U(i), so P is idempotent and has trace d/2. The trace of an idempotent is its rank, so d is even. The equations for the sum and the product with A(i) also give U(i) = (1 + A(i))/d, V(i) = (1 - A(i))/d and A(i)A(i) = 1. With the readings this makes the A(i) Hermitian unitary matrices of trace 0 that are pairwise orthogonal for the trace pairing. In odd dimension the value n = d^2 - 1 is therefore excluded, and the dimension bound leaves n at most d^2 - 2 for a nonempty family.

The closest result found is Section V of M. Schumacher and G. Alber, Conditions for the existence of positive operator valued measures, arXiv:2310.12302. An optimal (N,2)-POVM with N at most d^2 - 1 exists exactly when there are N isospectral orthonormal Hermitian operators of trace 0 with eigenvalues of modulus 1/sqrt(d), and this forces d to be even. That setting assumes the symmetry conditions of such POVMs. It does not treat separate states after the measurement, the bound by the span of the sums, or the reduction to a scalar T.

The condition that n is positive excludes only the empty family in dimension 1, where 0 = d^2 - 1. In dimension 1 there is no setting at all, because U(i) and V(i) coincide. In dimension 2 the three Pauli matrices with their eigenprojectors attain d^2 - 1. The theorem does not say that d^2 - 1 is attained for every even d, or d^2 - 2 for any odd d.

The last two parts need the bounds on A(i), the positivity of the states and their normalization, as a family computed by hand shows. Take d = 3 and eight Hermitian matrices D(i) of trace 0 that are pairwise orthogonal for the trace pairing, scaled so that 1 + D(i) and 1 - D(i) are positive semidefinite, and put q(i) = Tr(D(i)D(i)). With U(i) = (1 + D(i))/3, V(i) = (1 - D(i))/3 and A(i) = 3D(i)/q(i), all conditions hold except the bounds on A(i). With A(i) = D(i), U(i) = 1/3 + D(i)/q(i) and V(i) = 1/3 - D(i)/q(i), all hold except positivity of the states. With A(i) = D(i) and (1 + D(i))/q(i), (1 - D(i))/q(i) as states, all hold except trace 1. Each time there are 8 = d^2 - 1 settings in odd dimension.

## References

- Truth anchor: `D5/S3/Quantum/Instruments/UncorrelatedRepeatableSettings.uncorrelated_settings_card`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/ContractionAttainment](../Entanglement/AbsolutePPT/ContractionAttainment.md)
- Dependency: [D5/S3/Quantum/Measurements/FiniteMemoryHistoryCapacity](../Measurements/FiniteMemoryHistoryCapacity.md)
