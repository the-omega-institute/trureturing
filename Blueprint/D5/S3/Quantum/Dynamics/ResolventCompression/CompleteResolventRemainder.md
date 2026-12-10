# Complete Hilbert Space Resolvent Remainder

## Abstract

Coisometric compression of a coercive resolvent has a positive Gram remainder.

**Theorem 1.1 (The compression defect is a positive Gram operator).**

$$\begin{gathered}\forall K, H, E: \operatorname{Type},\\{}[\operatorname{RCLike}(K)], [\operatorname{NormedAddCommGroup}(H)], [\operatorname{InnerProductSpace}(K, H)], [\operatorname{CompleteSpace}(H)],\\{}[\operatorname{NormedAddCommGroup}(E)], [\operatorname{InnerProductSpace}(K, E)], [\operatorname{CompleteSpace}(E)],\\{}F: \operatorname{ContinuousLinearMap}(K, H, E), S: \operatorname{ContinuousLinearMap}(K, H, H), a: \mathbb{R}, u: \mathbb{R},\\{}(F \circ F^{*} = I_{E}) \Rightarrow (\operatorname{IsSelfAdjoint}(S)) \Rightarrow (0 < a) \Rightarrow\\{}(a \cdot I_{H} \leq S) \Rightarrow (0 \leq u) \Rightarrow\\{}P := F^{*} \circ F,\quad Q := I_{H} - P,\\{}R := (S + u \cdot I_{H})^{-1},\quad R_{E} := (F \circ S \circ F^{*} + u \cdot I_{E})^{-1},\\{}C := Q \circ S \circ F^{*},\quad J := C \circ R_{E},\quad D := F \circ R \circ F^{*} - R_{E},\\{}(D = J^{*} \circ R \circ J) \land (0 \leq D) \land (\left\lVert D \right\rVert \leq \frac{\left\lVert C \right\rVert^{2}}{(a + u)^{3}}).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/ResolventCompression/CompleteResolventRemainder.compressed_resolvent_gram_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full and retained spaces are complete Hilbert spaces over the same real or complex field. A coisometry carries the full operator's lower bound to the retained operator. After adding the nonnegative shift, both operators have bounded inverses with norm at most the reciprocal gap.

Lift the retained resolvent by the adjoint of the coisometry. Applying the shifted full operator to this lift gives the adjoint plus a term in the discarded subspace. The two inverse equations then express the compression defect as the full resolvent sandwiched by this term and its adjoint. Positivity follows from the full resolvent, and the norms of the one full and two retained inverse factors give the cubic bound.

For a positive full-line operator, add a strictly positive multiple of the identity and use that multiple as the gap with shift parameter zero. The coisometric retained-window compression then gives the positive defect for the two resolvents at that parameter.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/ResolventCompression/CompleteResolventRemainder.compressed_resolvent_gram_remainder`
