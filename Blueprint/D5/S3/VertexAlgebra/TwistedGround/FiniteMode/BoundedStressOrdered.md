# Ordered bounded-column stress extraction

## Abstract

Ordered bounded-column stress extraction

**Theorem 1.1 (Three filter replacements followed by two column errors).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered.bounded_column_extraction`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered.bounded_column_extraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let D and F be arbitrary complete complex inner product spaces. The coefficient space D may be infinite-dimensional. Let Z, BY and LY be continuous complex linear maps from D to F, and let P, Q, F0, F1, Es and Dt be continuous complex linear endomorphisms of F. Assume that P and Q are self-adjoint idempotents and Es is self-adjoint. Put Y=P composed with Z. All norms below are operator norms, including the norm of the final endomorphism of D.

For real C, C0, delta, kA, kB, bB, l, s and t, assume norm(Z)<=C, norm(F0)<=1, norm(F1)<=1, norm(F0-P)<=delta, norm(F1-Q)<=delta, norm(Es)<=1/s and norm(Dt)<=1/t. The column assumptions are norm(Es composed with Y - BY)<=kB*s^2, norm(BY)<=bB, norm(Q composed with Dt composed with Y - LY)<=kA*t^2*C0, and norm(LY)<=l*C0. These displayed inequalities are the complete quantitative hypotheses: an additional bound on norm(Y), separate signs of the parameters and finite-dimensionality are unnecessary for this theorem. Division has its usual total real-field interpretation; the intended centered-difference application uses s,t>0.

Define A=Z.adjoint composed with F0 composed with Es composed with F1 composed with Dt composed with F0 composed with Z, in exactly that order. The theorem proves norm(A - BY.adjoint composed with LY)<=3*C^2*delta/(s*t) + kB*s^2*(l+kA*t^2)*C0 + bB*kA*t^2*C0.

The proof first replaces the left occurrence of F0, then F1, then the right occurrence of F0, paying C^2*delta/(s*t) at each replacement while Es and Dt remain bounded. Orthogonal projections have norm at most one. Self-adjointness gives Z.adjoint composed with P=Y.adjoint and Y.adjoint composed with Es=(Es composed with Y).adjoint. Thus the exactly projected ordered product equals (Es composed with Y).adjoint composed with Q composed with Dt composed with Y. The two column errors then give the remaining terms. The proof never commutes a flow difference with a filter and never applies an unbounded generator to LY.

This result imposes no Gram inverse, column independence, spectral multiplicity bound or lower norm bound, so zero columns and singular coefficient Grams are included. In the bounded mixed-stress consumer, P is shell 4, Q is shell 4+3n, F0 and F1 are their finite heat-character filters, and delta=q^J. The reflected bra flow, its column moment estimates, the original Q134 realization and the marked angular collar measurements are external application premises. This theorem does not evaluate the original physical cap or its matrix elements.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered.bounded_column_extraction`
