# Traceless qubit contractions of the fourth tensor moment

## Abstract

Evaluate four traceless qubit contractions against the normalized symmetric projector.

Each contraction is the trace of the four-factor tensor product multiplied by the four-factor symmetric projector divided by five. Rewrite its entries using the permutation count and sum over the four binary positions. A traceless matrix has its bottom-right entry equal to the negative of its top-left entry. Substituting those entries and collecting monomials yields the formulas below. The pure fourth contraction also follows by substituting Y equal to X in the mixed fourth contraction.

**Theorem 1.1 (Second contraction).**

$$\forall X \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(X\right) = 0 \Rightarrow \operatorname{contract}\left(X, X, 1, 1\right) = \frac{\operatorname{trace}\left(X \cdot X\right)}{6}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_second` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity factors leave the trace of the square divided by six.

**Theorem 1.2 (Third contraction).**

$$\forall X \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(X\right) = 0 \Rightarrow \left(\forall Y \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(Y\right) = 0 \Rightarrow \operatorname{contract}\left(X, X, Y, 1\right) = 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_third` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terms cancel after the two trace-zero substitutions.

**Theorem 1.3 (Mixed fourth contraction).**

$$\forall X \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(X\right) = 0 \Rightarrow \left(\forall Y \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(Y\right) = 0 \Rightarrow \operatorname{contract}\left(X, X, Y, Y\right) = \frac{\operatorname{trace}\left(X \cdot X\right) \cdot \operatorname{trace}\left(Y \cdot Y\right) + 2 \cdot \operatorname{trace}\left(X \cdot Y\right)^{2}}{60}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_mixed_fourth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The surviving pairings give one product of traces of squares and twice the square of the mixed trace.

**Theorem 1.4 (Pure fourth contraction).**

$$\forall X \in \operatorname{QubitMatrix}\left(\right),\; \operatorname{trace}\left(X\right) = 0 \Rightarrow \operatorname{contract}\left(X, X, X, X\right) = \frac{\operatorname{trace}\left(X \cdot X\right)^{2}}{20}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_fourth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identifying the two matrices in the mixed formula gives three equal terms divided by sixty.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_fourth`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_mixed_fourth`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_second`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.contract_third`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure](Pure.md)
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor](Tensor.md)
