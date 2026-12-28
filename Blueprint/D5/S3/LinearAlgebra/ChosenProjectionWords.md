# Intersections and sums of subspaces by words in composition and one negation

## Abstract

Two fixed words in composition and one negation give the intersection and the sum of any two linear subspaces of the three-dimensional space over the field with four elements, each given by one chosen projection.

Let F be the field with four elements. Matrices of size three over F act on column vectors, and im(X) is the set of the values of X. A projection is a matrix P with P P = P. The negation neg(X) is 1 - X for a projection X and X for every other matrix.

For projections P and Q let W = neg(P) Q P Q, meet(P, Q) = Q P Q neg(W) and join(P, Q) = neg(neg(W) neg(P) neg(Q) neg(P)). onto(X, S) says that X is a projection with im(X) = S. There are 44 chosen projections proj(U), one for each linear subspace U, and comp(U) is the subspace whose chosen projection is 1 - proj(U).

goodMeet(P, Q) says that P and Q are not projections onto two different planes for which (1 - P)(1 - Q) has the trace one, and goodJoin(P, Q) that they are not projections onto two different lines for which P Q has the trace one. Affine subspaces are not covered. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The negation).**

$$\left(\left(\left({(\forall X, X \cdot X = X \Rightarrow \left(\operatorname{neg}\left(X\right) = 1 - X \land \operatorname{neg}\left(X\right) \cdot \operatorname{neg}\left(X\right) = \operatorname{neg}\left(X\right)\right))} \land {(\forall X, X \cdot X \ne X \Rightarrow \operatorname{neg}\left(X\right) = X)}\right) \land {(\forall X, \operatorname{neg}\left(\operatorname{neg}\left(X\right)\right) = X)}\right) \land {(\forall g, h, X, \left(g \cdot h = 1 \land h \cdot g = 1\right) \Rightarrow \operatorname{neg}\left(g \cdot X \cdot h\right) = g \cdot \operatorname{neg}\left(X\right) \cdot h)}\right) \land {(\forall X, \operatorname{neg}\left(\operatorname{transpose}\left(X\right)\right) = \operatorname{transpose}\left(\operatorname{neg}\left(X\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.negation_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The negation commutes with every change of basis, so it does not prefer the coordinate axes.

These are Omega.F4Subspace.M3.neg_of_idempotent, neg_idempotent, neg_of_not_idempotent, neg_neg, neg_conj and neg_transpose.

**Theorem 1.2 (One chosen projection for each linear subspace).**

$$\left(\left({(\forall S, \left(\operatorname{linear}\left(S\right) \land \operatorname{decided}\left(S\right)\right) \Rightarrow {(\exists U, S = \operatorname{im}\left(\operatorname{proj}\left(U\right)\right) \land {(\forall V, S = \operatorname{im}\left(\operatorname{proj}\left(V\right)\right) \Rightarrow V = U)})})} \land {(\forall U, \left(\operatorname{proj}\left(U\right) \cdot \operatorname{proj}\left(U\right) = \operatorname{proj}\left(U\right) \land \operatorname{linear}\left(\operatorname{im}\left(\operatorname{proj}\left(U\right)\right)\right)\right) \land \operatorname{neg}\left(\operatorname{proj}\left(U\right)\right) = \operatorname{proj}\left(\operatorname{comp}\left(U\right)\right))}\right) \land {(\forall U, V, \operatorname{code}\left(U\right) = \operatorname{code}\left(V\right) \Leftrightarrow U = V)}\right) \land {(\forall n, {(\exists U, \operatorname{code}\left(U\right) = n)} \Leftrightarrow n < 44)}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.linear_subspace_has_one_chosen_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

linear(S) says that S contains zero and is closed under sums and multiples, and decided(S) that membership in S is decided. code numbers the 44 subspaces.

These are Omega.F4Subspace.Subspace.exists_unique_of_linear, idempotent, neg_projection, code_eq_iff, exists_code_iff and Omega.F4Subspace.isLinear_image.

**Theorem 1.3 (Two words for the intersection and the sum).**

$${(\forall U, V, \operatorname{onto}\left(\operatorname{meet}\left(\operatorname{proj}\left(U\right), \operatorname{proj}\left(V\right)\right), \operatorname{cap}\left(\operatorname{im}\left(\operatorname{proj}\left(U\right)\right), \operatorname{im}\left(\operatorname{proj}\left(V\right)\right)\right)\right) \land \operatorname{onto}\left(\operatorname{join}\left(\operatorname{proj}\left(U\right), \operatorname{proj}\left(V\right)\right), \operatorname{im}\left(\operatorname{proj}\left(U\right)\right) + \operatorname{im}\left(\operatorname{proj}\left(V\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.words_give_intersection_and_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

cap(S, T) is the intersection. The values of the words need not be chosen projections again.

These are Omega.F4Subspace.Subspace.meet_projects and join_projects.

**Theorem 1.4 (The words for commuting projections).**

$${(\forall P, Q, \left(\left(P \cdot P = P \land Q \cdot Q = Q\right) \land P \cdot Q = Q \cdot P\right) \Rightarrow \left(\operatorname{meet}\left(P, Q\right) = P \cdot Q \land \operatorname{join}\left(P, Q\right) = 1 - \left(1 - P\right) \cdot \left(1 - Q\right)\right))} \land {(\forall D, \left(\operatorname{diagonal}\left(D\right) \land D \cdot D = D\right) \Rightarrow {(\exists U, \operatorname{proj}\left(U\right) = D)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.words_of_commuting_projections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Diagonal projections have entries zero and one only, and they commute.

These are Omega.F4Subspace.words_of_commute and Omega.F4Subspace.Subspace.exists_projection_eq_diagonal.

**Theorem 1.5 (The exact condition for arbitrary projections).**

$${(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(\left(\operatorname{onto}\left(\operatorname{meet}\left(P, Q\right), \operatorname{cap}\left(\operatorname{im}\left(P\right), \operatorname{im}\left(Q\right)\right)\right) \Leftrightarrow \operatorname{goodMeet}\left(P, Q\right)\right) \land \left(\operatorname{onto}\left(\operatorname{join}\left(P, Q\right), \operatorname{im}\left(P\right) + \operatorname{im}\left(Q\right)\right) \Leftrightarrow \operatorname{goodJoin}\left(P, Q\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.words_valid_iff_trace_condition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

cap(S, T) is the intersection. The exceptions of the first word concern planes only, those of the second word lines only.

These are Omega.F4Subspace.meet_projects_iff and join_projects_iff.

**Theorem 1.6 (Nested words can fail).**

$$\neg {({(\forall U, V, W, \operatorname{onto}\left(\operatorname{join}\left(\operatorname{meet}\left(\operatorname{proj}\left(U\right), \operatorname{proj}\left(V\right)\right), \operatorname{proj}\left(W\right)\right), \operatorname{im}\left(\operatorname{meet}\left(\operatorname{proj}\left(U\right), \operatorname{proj}\left(V\right)\right)\right) + \operatorname{im}\left(\operatorname{proj}\left(W\right)\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.words_cannot_be_nested` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value of the inner word is a projection, but it need not be a chosen one.

This is Omega.F4Subspace.Subspace.join_meet_fails.

**Theorem 1.7 (No choice that contains complements is closed).**

$${(\forall s, N, f, \left(\operatorname{choice}\left(s\right) \land \operatorname{equivariant}\left(N\right)\right) \Rightarrow \left(\left(\neg {({(\forall U, V, {(\exists W, \operatorname{word}\left(f, N, \operatorname{s}\left(U\right), \operatorname{s}\left(V\right)\right) = \operatorname{s}\left(W\right) \land \operatorname{onto}\left(\operatorname{word}\left(f, N, \operatorname{s}\left(U\right), \operatorname{s}\left(V\right)\right), \operatorname{im}\left(\operatorname{s}\left(U\right)\right) + \operatorname{im}\left(\operatorname{s}\left(V\right)\right)\right))})})}\right) \land \left(\neg {({(\forall U, V, {(\exists W, \operatorname{word}\left(f, N, \operatorname{s}\left(U\right), \operatorname{s}\left(V\right)\right) = \operatorname{s}\left(W\right) \land \operatorname{onto}\left(\operatorname{word}\left(f, N, \operatorname{s}\left(U\right), \operatorname{s}\left(V\right)\right), \operatorname{cap}\left(\operatorname{im}\left(\operatorname{s}\left(U\right)\right), \operatorname{im}\left(\operatorname{s}\left(V\right)\right)\right)\right))})})}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ChosenProjectionWords.no_complemented_choice_is_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

choice(s) says that s chooses one projection for each of the 44 subspaces and that 1 - X of a chosen projection is chosen. equivariant(N) says that the operation N commutes with changes of basis. word(f, N, P, Q) is the value of an expression f in P, Q, products, sums, scalars and N.

These are Omega.F4Subspace.IsChoice.sum_not_closed and meet_not_closed.

## References

- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.linear_subspace_has_one_chosen_projection`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.negation_laws`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.no_complemented_choice_is_closed`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.words_cannot_be_nested`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.words_give_intersection_and_sum`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.words_of_commuting_projections`
- Truth anchor: `D5/S3/LinearAlgebra/ChosenProjectionWords.words_valid_iff_trace_condition`
