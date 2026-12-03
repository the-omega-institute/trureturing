# The finite weight-six spectral certificate

## Abstract

A sharp finite spectral defect forces a positive weight-six composition Gram trace.

This is a finite algebraic consequence for the positive real form. The analytic primary-mode adjunction, sphere commutator and ordinary torus Ward extraction are separate inputs. No existence theorem for an original extremal unitary holomorphic VOA of central charge 72 is asserted.

**Theorem 1.1 (Sharp defect for every finite spectrum).**

$$\forall I \in \operatorname{Type}\left(\right),\; \forall s \in \operatorname{Finset}\left(I\right),\; \forall x \in I\to\mathbb{R},\; \left(\forall i \in I,\; i \in s \Rightarrow \left(0 \le \operatorname{apply}\left(x, i\right) \land \operatorname{apply}\left(x, i\right) \le 1\right)\right) \Rightarrow \operatorname{fract}\left(\sum_{i \in s} (\operatorname{apply}\left(x, i\right))\right) \cdot \left(1 - \operatorname{fract}\left(\sum_{i \in s} (\operatorname{apply}\left(x, i\right))\right)\right) \le \sum_{i \in s} (\operatorname{apply}\left(x, i\right) \cdot \left(1 - \operatorname{apply}\left(x, i\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.finite_spectral_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite set and real entries in the closed unit interval, the sum of x times one minus x is bounded below by the same quadratic applied to the fractional part of the total. Finite-set induction uses fractional-part periodicity. The two carry cases leave nonnegative differences 2rx and 2(1-r)(1-x), including the carry equality. A spectrum consisting of zeros, ones and at most one interior entry attains the bound.

**Theorem 1.2 (Exact positive central-charge-72 bound).**

$$\forall I \in \operatorname{Type}\left(\right),\; \forall s \in \operatorname{Finset}\left(I\right),\; \forall x \in I\to\mathbb{R},\; \left(\left(\forall i \in I,\; i \in s \Rightarrow \left(0 \le \operatorname{apply}\left(x, i\right) \land \operatorname{apply}\left(x, i\right) \le \frac{147257}{27}\right)\right) \land \sum_{i \in s} (\operatorname{apply}\left(x, i\right)) = \frac{1151936965252974428}{3}\right) \Rightarrow \left(\frac{390548675}{27} \le \sum_{i \in s} (\frac{147257}{6} \cdot \operatorname{apply}\left(x, i\right) - \frac{9}{2} \cdot \operatorname{apply}\left(x, i\right)^{2}) \land 0 < \sum_{i \in s} (\frac{147257}{6} \cdot \operatorname{apply}\left(x, i\right) - \frac{9}{2} \cdot \operatorname{apply}\left(x, i\right)^{2})\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_spectral_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only nonnegativity, cap L=147257/27 and trace T=1151936965252974428/3 are assumed. Division gives T/L=85681261878320412/1217, with floor 70403666292785 and fractional part 1067/1217. Multiplying the unit-interval defect by (9/2)L squared gives the exact lower bound 390548675/27, which is strictly positive. The bounded quantity is the sum of (147257/6)k minus (9/2)k squared. The fractional-defect bound is proved, rather than supplied as a premise.

**Theorem 1.3 (Trace certificate for the Hermitian Gram polynomial).**

$$\forall n \in \operatorname{Type}\left(\right),\; [\operatorname{Fintype}\left(n\right)],  [\operatorname{DecidableEq}\left(n\right)], \forall K \in \operatorname{Matrix}\left(n, n, \mathbb{R}\right),\; \left(\operatorname{PosSemidef}\left(K\right) \land \left(\operatorname{trace}\left(K\right) = \frac{1151936965252974428}{3} \land \left(\forall i \in n,\; \operatorname{eigenvalues}\left(K, i\right) \le \frac{147257}{27}\right)\right)\right) \Rightarrow \left(\frac{390548675}{27} \le \operatorname{trace}\left(\operatorname{smul}\left(\frac{147257}{6}, K\right) - \operatorname{smul}\left(\frac{9}{2}, K^{2}\right)\right) \land 0 < \operatorname{trace}\left(\operatorname{smul}\left(\frac{147257}{6}, K\right) - \operatorname{smul}\left(\frac{9}{2}, K^{2}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_matrix_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite real positive semidefinite matrix K, the same spectral cap and exact trace imply the lower bound for the trace of (147257/6)K minus (9/2)K squared. Mathlib supplies Hermitian diagonalization, nonnegative eigenvalues and the first trace identity. Diagonalization also identifies the second trace with the sum of squared eigenvalues. In the VOA application K is M adjoint composed with M, and the composition H=D composed with M has this polynomial as its Gram; those analytic identifications are outside the finite scalar theorem.

**Theorem 1.4 (The Gram composition is nonzero).**

$$\forall n \in \operatorname{Type}\left(\right),\; \forall m \in \operatorname{Type}\left(\right),\; [\operatorname{Fintype}\left(n\right)], [\operatorname{Fintype}\left(m\right)], [\operatorname{DecidableEq}\left(n\right)], \forall K \in \operatorname{Matrix}\left(n, n, \mathbb{R}\right),\; \forall H \in \operatorname{Matrix}\left(m, n, \mathbb{R}\right),\; \left(\operatorname{PosSemidef}\left(K\right) \land \left(\operatorname{trace}\left(K\right) = \frac{1151936965252974428}{3} \land \operatorname{conjTranspose}\left(H\right) \cdot H = \operatorname{smul}\left(\frac{147257}{6}, K\right) - \operatorname{smul}\left(\frac{9}{2}, K^{2}\right)\right)\right) \Rightarrow \left(\left(\frac{390548675}{27} \le \operatorname{trace}\left(\operatorname{conjTranspose}\left(H\right) \cdot H\right) \land 0 < \operatorname{trace}\left(\operatorname{conjTranspose}\left(H\right) \cdot H\right)\right) \land H \ne 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_composition_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be any finite real positive semidefinite matrix with trace 1151936965252974428/3, and H any rectangular real matrix whose Gram is (147257/6)K minus (9/2)K squared. Positivity of the Gram, transported through Hermitian diagonalization, forces every eigenvalue of K to be at most 147257/27. The scalar certificate then gives the exact positive lower bound for the Gram trace and proves H is nonzero. Neither a spectral cap nor a fractional-defect inequality is assumed in this composition theorem. Applying it to the actual VOA composition still requires the analytic Gram identity and exact trace.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_composition_nonzero`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_matrix_certificate`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.c72_spectral_certificate`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.finite_spectral_defect`
