# Spectral Cases of Alternating Unread Measurements

## Abstract

Unit-mode counts, overlap rank and special cases of the alternating measurement return.

For a finite label type $I$, $M_{I}$ is its complex matrix space and $\operatorname{U}\left(I\right)$ its unitary group. The real matrix $B(U)$ has the first-basis columns and second-basis rows of the squared entry magnitudes of $U$. The Gram matrix $B(U)^{\mathrm{T}} \cdot B(U)$ has eigenvalues $\lambda_{i}(U)$ counted with multiplicity. $k(U)$ counts the distinct column sets of the bipartite positive-support components. For unitary U, every component has a column. $\operatorname{Flat}\left(B(U)\right)$ is Lean's FlatComponents. The entries are the reciprocal of the number of columns throughout each full component block and zero across blocks.

The rate $s(U)$ is the largest singular value below one, or zero for an empty list. The pair map $T_{U}$ applies the first pinching and then the second. Its powers denote iteration. $E$ reads out the first-basis diagonal as a matrix, and $\pi_{U}(X)$ distributes each component's trace mass uniformly over its first-basis labels. Lean's hsSquare is the squared Hilbert–Schmidt norm $\left\lVert X \right\rVert_{\mathrm{HS}}^{2} = \Re(\operatorname{Tr}\left(X^{*} \cdot X\right))$. IsLeast asserts membership and minimality in the displayed set.

The rotation $Q(\theta)$ is the complex matrix whose real rows are $(\operatorname{cos}\left(\theta\right), -\operatorname{sin}\left(\theta\right))$ and $(\operatorname{sin}\left(\theta\right), \operatorname{cos}\left(\theta\right))$. Its label type is $\operatorname{Fin}\left(2\right)$.

**Theorem 1.1 (Each component contributes one unit singular value).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \left|\{i \in I \mid \lambda_{i}(U) = 1\}\right| = k(U)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.unit_singular_multiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first-basis averaging matrix fixes the unit eigenvectors of the Gram matrix and kills all the others. Its trace counts the unit modes and also counts the components because each component contributes one.

**Theorem 1.2 (The overlap rank equals the component count exactly for flat blocks).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), (\operatorname{rank}\left(B(U)\right) = k(U)) \Leftrightarrow (\operatorname{Flat}\left(B(U)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.rank_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram matrix has the same rank as the overlap. Equality with the component count means its only nonzero eigenvalues are unit ones.

**Theorem 1.3 (The physical first-basis return has the sharp return rate).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall n \in \mathbb{N}, \operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall X \in M_{I}, \left\lVert E(T_{U}^{n + 1}(X)) - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2} \le c \cdot \left\lVert X - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2})\}, s(U)^{4 \cdot \left(n + 1\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.sharp_first_basis_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the full Gram power to the real and imaginary parts of the centered input diagonal. The extra first-basis pinching gives the squared factor with exponent 4(n + 1), measured relative to the squared initial residual.

**Theorem 1.4 (The centered rotation rate is the absolute double-angle cosine).**

$$\forall \theta \in \mathbb{R}, \left((\operatorname{cos}\left(\theta\right) \ne 0) \land (\operatorname{sin}\left(\theta\right) \ne 0)\right) \Rightarrow \left((Q(\theta) \in \operatorname{U}\left(\operatorname{Fin}\left(2\right)\right)) \land (s(Q(\theta)) = \left|\operatorname{cos}\left(2 \cdot \theta\right)\right|)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.plane_rotation_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When both sine and cosine are nonzero, the overlap is connected. The Gram trace and the single unit eigenvalue leave the squared double-angle cosine as the remaining eigenvalue.

**Theorem 1.5 (Two labels already allow arbitrarily slow rates).**

$$\forall r \in \mathbb{R}, r < 1 \Rightarrow \exists U \in M_{\operatorname{Fin}\left(2\right)}, (U \in \operatorname{U}\left(\operatorname{Fin}\left(2\right)\right)) \land ((\forall i \in \operatorname{Fin}\left(2\right), \forall j \in \operatorname{Fin}\left(2\right), 0 < B(U)_{ji}) \land (r < s(U)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.no_uniform_two_label_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive rotation angles tending to zero keep every overlap entry positive and make the centered singular value approach one.

Independent relabeling permutes the rows and columns of the overlap. In the first-basis return, the row permutation cancels in the Gram product and the column permutation acts on both Gram indices. A fully uniform overlap in positive dimension gives the scalar matrix with coefficient equal to the input trace divided by the dimension. A singleton alongside a two-dimensional Hadamard block gives two unit singular values and reaches the component readout in one pair. The singleton retains its input diagonal entry, and each Hadamard label receives half the sum of its component's two input diagonal entries.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.no_uniform_two_label_rate`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.plane_rotation_rate`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.rank_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.sharp_first_basis_return`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.unit_singular_multiplicity`
- Dependency: [D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence](AlternatingUnreadMeasurementConvergence.md)
