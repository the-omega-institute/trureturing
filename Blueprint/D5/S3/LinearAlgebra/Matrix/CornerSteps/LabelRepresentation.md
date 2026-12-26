# The symmetric group of n+2 labels modulo two

## Abstract

A representation of the symmetric group of n+2 labels over the field with two elements that contains the reductions of the corner steps, their transposes and the centre step.

All rings are commutative. For a finite set $I$ and a ring $R$, $\operatorname{SL}_{I}(R)$ is the group of matrices of determinant one with rows and columns indexed by $I$ and entries in $R$. For $I = \{ i \in \mathbb{N} \mid 1 \leq i \leq n \}$ it is written $\operatorname{SL}_{n}(R)$. The unit vectors are $e_{i}$, the vector $u$ has all coordinates equal to $1$, and $v \cdot w$ is the sum of the products $v_{i} w_{i}$. The entry $\delta_{i j}$ of the identity matrix is $1$ for $i = j$ and $0$ otherwise.

The corner step $C_{k}$ is the identity matrix of size $n$ with the entries of row $k$ replaced by ones. It replaces coordinate $k$ of a vector by the sum of all coordinates. If the columns of a matrix $g$ are vectors $v_{1}$ to $v_{n}$, then the columns of $g C_{k}$ are $v_{k}$ and the sums $v_{k} + v_{j}$ with $j \neq k$. In terms of the cone spanned by the vectors $v_{j}$, the step cuts off the corner at $v_{k}$ through the sums along the edges that leave this corner.

The field with two elements is $\mathbb{F}_{2}$. For even $n$ take $n + 2$ labels, named $0$, the numbers $1$ to $n$, and $\infty$. The set of labels is $\Lambda_{n}$ and $\operatorname{Sym}(\Lambda_{n})$ is the group of its permutations. The transposition of two labels $a$ and $b$ is $(a, b)$. The $n + 2$ labels carry $2^{n}$ classes of even subsets modulo complements, and the group of permutations acts linearly on these classes. The representation below is this action in coordinates.

**Definition 1.1 (The centre step).**

$$\forall n \in \mathbb{N}, \quad \forall R \operatorname{ring}, \quad \forall i, j \in \mathbb{N}, \quad 1 \leq i \leq n \land 1 \leq j \leq n \implies (M_{0})_{i j} = 1 - \delta_{i j} \in R$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.centreStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix has zeros on the diagonal and ones elsewhere. It replaces each coordinate of a vector by the sum of the others. If the columns of $g$ are $v_{1}$ to $v_{n}$, then column $j$ of $g M_{0}$ is the sum of the vectors $v_{i}$ with $i \neq j$. For $n = 3$ these are the three sums along the edges, which span the piece that remains in the middle when the three corners are cut off.

**Definition 1.2 (Vectors of the labels).**

$$\forall n \in \mathbb{N}, \quad \varepsilon(0) = 0 \in \mathbb{F}_{2}^{n} \land \varepsilon(\infty) = u \in \mathbb{F}_{2}^{n} \land \forall k \in \mathbb{N}, \quad 1 \leq k \leq n \implies \varepsilon(k) = e_{k} \in \mathbb{F}_{2}^{n}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelVec` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector $\varepsilon(a)$ stands for the even subset $\{ 0, a \}$ of the labels.

**Definition 1.3 (The labels of the coordinates).**

$$\forall n \in \mathbb{N}, \quad \forall k \in \mathbb{N}, \quad 1 \leq k \leq n \implies \operatorname{position}(k) = k$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.coordLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The labels are stored as the numbers from $0$ to $n + 1$. The label of coordinate $k$ is stored at position $k$.

**Definition 1.4 (The last label).**

$$\forall n \in \mathbb{N}, \quad \operatorname{position}(\infty) = n + 1$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.inftyLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The label $\infty$ is stored at the last position.

**Definition 1.5 (The matrix of a permutation).**

$$\forall n \in \mathbb{N}, \quad \forall \sigma \in \operatorname{Sym}(\Lambda_{n}), \quad \forall i, j \in \mathbb{N}, \quad 1 \leq i \leq n \land 1 \leq j \leq n \implies A(\sigma)_{i j} = \varepsilon(\sigma(0))_{i} + \varepsilon(\sigma(j))_{i} \in \mathbb{F}_{2}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A permutation sends the subset $\{ 0, j \}$ to $\{ \sigma(0), \sigma(j) \}$, which is the sum of $\{ 0, \sigma(0) \}$ and $\{ 0, \sigma(j) \}$. This gives the column $j$ of the matrix.

**Definition 1.6 (The representation).**

$$\forall n \in 2 \mathbb{N}, \quad A : \operatorname{Sym}(\Lambda_{n}) \to \operatorname{SL}_{n}(\mathbb{F}_{2}) \operatorname{homomorphism}, \quad \sigma \mapsto A(\sigma)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parity of $n$ is needed. For odd $n$ the matrix of the transposition $(0, \infty)$ has determinant $n - 1 = 0$ in $\mathbb{F}_{2}$.

**Theorem 1.7 (The centre step and the transposes).**

$$\forall n \in \mathbb{N}, \quad \forall k \in \mathbb{N}, \quad 1 \leq k \leq n \implies M_{0} C_{k} = C_{k}^{T} M_{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.centreStep_mul_cornerStep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds for integral matrices and hence over every ring. Where $M_{0}$ is invertible it says that conjugation by the centre step turns a corner step into its transpose. Both sides equal $M_{0} + (u - e_{k})(u - e_{k})^{T}$, because $M_{0}$ is symmetric and $M_{0} e_{k} = u - e_{k}$.

**Theorem 1.8 (The four kinds of transpositions).**

$$\forall n \in 2 \mathbb{N}, \quad (\forall k, \quad 1 \leq k \leq n \implies A((0, k)) = \pi_{2}(C_{k})) \land (\forall k, \quad 1 \leq k \leq n \implies A((k, \infty)) = \pi_{2}(C_{k}^{T})) \land A((0, \infty)) = M_{0} \land \forall i, j, \quad 1 \leq i \leq n \land 1 \leq j \leq n \implies A((i, j)) = P_{i j}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ascher Wagner (1976). *The faithful linear representation of least degree of S_n and A_n over a field of characteristic 2*. DOI: [10.1007/bf01213989](https://doi.org/10.1007/bf01213989). URL: <https://doi.org/10.1007/bf01213989>.

*Commentary.*

Here $\pi_{2}$ is the reduction modulo $2$ and $P_{i j}$ is the permutation matrix that exchanges the coordinates $i$ and $j$. All generators that occur for the corner steps are thus transpositions of labels, and every transposition of two labels occurs. Relations such as $C_{k}^{2} \equiv 1$ modulo $2$ become obvious.

That the symmetric group on an even number of letters acts faithfully in this dimension over a field of characteristic two is classical. For more than six letters the cited paper shows that no faithful representation has smaller degree and that this one is unique.

**Theorem 1.9 (The invariant form).**

$$\forall n \in 2 \mathbb{N}, \quad (\forall x \in \mathbb{F}_{2}^{n}, \quad x \cdot M_{0} x = 0) \land \operatorname{det} M_{0} = 1 \land \forall \sigma \in \operatorname{Sym}(\Lambda_{n}), \quad A(\sigma)^{T} M_{0} A(\sigma) = M_{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ascher Wagner (1976). *The faithful linear representation of least degree of S_n and A_n over a field of characteristic 2*. DOI: [10.1007/bf01213989](https://doi.org/10.1007/bf01213989). URL: <https://doi.org/10.1007/bf01213989>.

*Commentary.*

The matrix $M_{0}$ therefore defines a nondegenerate alternating form on $\mathbb{F}_{2}^{n}$, and the representation takes values in its symplectic group. On even subsets of the labels the form counts the elements of an intersection modulo $2$.

Over $\mathbb{F}_{2}$ the value $x \cdot M_{0} x$ is $(u \cdot x)^{2} - x \cdot x$, which vanishes because every element of $\mathbb{F}_{2}$ is its own square. The invariance is checked for the transpositions that move the label $0$. For $(0, k)$ it is the relation $M_{0} C_{k} = C_{k}^{T} M_{0}$ together with $C_{k}^{2} \equiv 1$ modulo $2$.

**Theorem 1.10 (Faithfulness and properness).**

$$\forall n \in 2 \mathbb{N}, \quad (A \operatorname{injective} \iff 4 \leq n) \land (A(\operatorname{Sym}(\Lambda_{n})) = \operatorname{SL}_{n}(\mathbb{F}_{2}) \iff n \leq 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_injective_iff_and_range_eq_top_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ascher Wagner (1976). *The faithful linear representation of least degree of S_n and A_n over a field of characteristic 2*. DOI: [10.1007/bf01213989](https://doi.org/10.1007/bf01213989). URL: <https://doi.org/10.1007/bf01213989>.

*Commentary.*

For $n = 2$ the symmetric group on four labels maps onto $\operatorname{SL}_{2}(\mathbb{F}_{2})$, which has six elements. The kernel consists of the identity and the three products of two disjoint transpositions. For $n = 4$ the image has $720$ elements in a group of order $20160$.

Suppose that $A(\sigma)$ is the identity. Then $\varepsilon(a) = \varepsilon(\sigma(0)) + \varepsilon(\sigma(a))$ for every label $a$. For $n \geq 4$ the sum of two different nonzero vectors $\varepsilon(b)$ and $\varepsilon(c)$ is not one of the vectors $\varepsilon(a)$. This forces $\sigma(0) = 0$, and then $\sigma$ fixes every label. The transvection $E_{i j}(1) = 1 + e_{i} e_{j}^{T}$ does not preserve the invariant form for $n \geq 3$, so it is not in the image.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.centreStep`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.centreStep_mul_cornerStep`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.coordLabel`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.inftyLabel`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelMatrix`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_form`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_injective_iff_and_range_eq_top_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelRep_swap`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.labelVec`
- Dependency: [D5/S3/LinearAlgebra/Matrix/CornerSteps/CongruenceLevel](CongruenceLevel.md)
