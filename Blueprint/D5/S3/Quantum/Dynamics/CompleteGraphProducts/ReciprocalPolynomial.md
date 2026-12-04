# The shifted integral numerator of a direct triple

## Abstract

Monic reciprocal reduction and the shifted triple spectrum connect modular coprimality to nonvanishing.

For sorted shifted orders 2 ≤ a ≤ b ≤ c, the Laurent numerator has frequencies abc, −bc, −ac, −ab, c, b, a, −1 with respective weights 1, a, b, c, ab, ac, bc, abc. Multiplication by the phase to the power bc clears the negative exponents and gives the integral, monic numerator with degree abc + bc. The bridge applies at every nonzero complex phase.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (The shifted integral numerator of a direct triple).**

$$\forall a, b, c\in \mathbb{N}, ((2 \le a) \land (a \le b) \land (b \le c)) \Rightarrow \forall z\in \mathbb{C}, (z \neq 0) \Rightarrow \operatorname{Eval}\left(\operatorname{P}\left(a, b, c\right), z\right) = z^{(b \cdot c)} \cdot \operatorname{L}\left(a, b, c, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial.tripleNumerator_eval_eq_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial.tripleNumerator_eval_eq_shift`
