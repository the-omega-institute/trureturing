# Supported weighted cycles

## Abstract

Tables have arbitrary finite row and column carriers and values in a linearly ordered additive commutative group with translation-invariant order. The carriers may be empty and the group may be trivial. Feasibility means nonnegativity, vanishing outside the allowed relation E, and equality of every labeled row and column sum with the reference table.

**Theorem 1.1 (One attained weighted cycle step).**

Lean statement: `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.correcting_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.correcting_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Mueller and Georg Regensburger (2016). *Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis*. URL: <https://arxiv.org/abs/1512.00267v2>.

*Commentary.*

For a feasible target N and a distinct feasible table X with the same individual margins, correcting_step constructs Y in the same feasible set. One separately simple alternating bipartite cycle has k at least two, injective row and column maps, and all its cells in E. One positive group element is subtracted from every red cell and added to every blue cell; no other cell changes. This amount is at most every donor entry. Each coordinate remains between its old value and its target, and at least one old disagreement becomes equal to the target, so the disagreement cardinality strictly decreases.

**Theorem 1.2 (A bounded monotone path in one margin fiber).**

Lean statement: `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.bounded_conformal_chain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.bounded_conformal_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Mueller and Georg Regensburger (2016). *Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis*. URL: <https://arxiv.org/abs/1512.00267v2>.

*Commentary.*

For any feasible endpoints M and N, bounded_conformal_chain supplies a natural number n and one function X from Fin (n+1) to tables. Its first state is M and its last state is N. The bound is n at most the number of cells at which M and N differ. Every state is nonnegative, vanishes outside the same arbitrary relation E, and has every labeled row and column sum equal to N. Every successive pair is an actual CycleMove and satisfies Toward N. Each step has its own existential cycle and its own common positive amount. For each cell the complete indexed sequence is monotone when M is at most N there and antitone when N is at most M there. Equal endpoints force n equal to zero.

For the residual D equal to N minus X, equality of the actual finite row and column sums gives zero residual sums. A positive entry in a column forces a negative entry in that column, and a negative entry in a row forces a positive entry in that row. These implications use the ordered-group positive and negative term existence theorems, rather than equality of sign counts. Choose positive columns as a function of active rows and negative rows as a function of active columns. A minimal periodic orbit of their composite has distinct rows. Equal chosen columns would have equal successor rows, so its columns are distinct as well. Opposite strict signs exclude a one-row orbit. Shifting the row index identifies the existing simple cycle geometry: red cells have negative residual and blue cells have positive residual.

Take the finite minimum of the positive signed residual magnitudes on both halves. The minimum is positive, is no larger than any selected magnitude, and is attained at a selected cell. Subtracting it on red and adding it on blue therefore stays within the target intervals and reaches the target at an attained cell. Each used row has one subtraction and one addition. For columns, the cyclic permutation reindexes the same increments. Thus every individual margin is preserved. Correct coordinates stay correct, support cannot grow outside E, and the disagreement set is a proper subset of the old one.

Strong induction on disagreement cardinality prepends this actual step to the remaining finite relation series. Each step removes at least one disagreement, giving the original numerical path-length bound. The toward-target interval relation is reflexive and transitive. Projecting the relation series to that relation gives the all-index monotonicity statements. This is a finite existence bound and does not assert bit complexity or effective comparison of arbitrary real numbers. Classical choice is permitted.

Empty row or column carriers have only one table. Empty allowed support forces both endpoints to vanish. A trivial group also has only one table. Nonnegative tables with common zero margins vanish by the finite nonnegative-sum criterion. These cases use the equal-endpoint zero-step clause. Any coordinate equal at the endpoints stays constant, including ordinary zeros and structural zeros. No default row, default column, nonempty carrier, positive dimension, field, scalar action, normalization, density or Archimedean premise is needed.

The circulation and conformal-circuit context is classical. Mueller and Regensburger, Theorem 3 in Section 3.1, concerns real subspace cones. Its real-vector scope does not assert an ordered additive group table path. The finite group-valued construction here uses addition, subtraction, finite minima and order; it uses no division, scalar multiplication, density or Archimedean assumption. A fixed-margin path does not decompose an arbitrary contextual family.

## References

- Truth anchor: `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.bounded_conformal_chain`
- Truth anchor: `D5/S3/Combinatorics/Transportation/SupportedWeightedCycles.correcting_step`
- Dependency: [D5/S3/Combinatorics/Transportation/SupportedBooleanCycles](SupportedBooleanCycles.md)
