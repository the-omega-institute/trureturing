# Strict return floors for complete graph products

## Abstract

Strict floors for the tabulated triple spectra and the mixed pair.

The squared modulus of the normalized spectrum is a Chebyshev expression in the cosine of time multiplied by the common frequency stride. The replay subtracts the squared proposed floor and expresses the result as an integer polynomial after multiplying by a positive scale. Integer coefficient checks after homogeneous substitutions certify positivity on a rational partition of the cosine interval, with the right endpoint checked separately.

R is the list of 62 certified triple rows. Each row r records the shifted orders O(r), a positive denominator Q(r), and the degree and two endpoint evaluations of the replay polynomial. V and A give the vertex set and diagonal return amplitude of the direct product, with parameters equal to the graph orders minus one.

**Theorem 1.1 (Strict triple return floor).**

$$\forall a,b,c \in \mathbb{N}, \forall r \in R, \operatorname{O}\left(r\right) = (a,b,c) \Rightarrow \forall u \in \operatorname{V}\left(a, b, c\right), \forall t \in \mathbb{R}, \frac{1}{\operatorname{Q}\left(r\right)} < \left\lVert \operatorname{A}\left(a, b, c, u, t\right) \right\rVert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors.triple_floor_of_replay` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The row denominator supplies the bound for every vertex and real time.

**Theorem 1.2 (Strict return floor for orders three and four).**

$$\forall u \in \operatorname{V}\left(2, 3\right), \forall t \in \mathbb{R}, \frac{1}{9} < \left\lVert \operatorname{A}\left(2, 3, u, t\right) \right\rVert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors.pair23_strict_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The degree-nine replay for this pair gives the strict bound at every vertex and real time.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors.pair23_strict_floor`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors.triple_floor_of_replay`
