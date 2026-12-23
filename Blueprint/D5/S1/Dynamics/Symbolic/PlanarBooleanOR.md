# Finite positive entropy of a planar Boolean OR automaton

## Abstract

A planar Boolean monoid automaton has full-shift entropy exactly four times log two.

**Definition 1.1 (The proposed exclusion of finite positive entropy).**

Lean statement: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.claim`

*Formalization.* `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Niccolò Castronuovo and Alberto Dennunzio and Jarkko Kari and Luciano Margara (2026). *Topological Entropy of Group Cellular Automata is Effectively Computable*. URL: <https://arxiv.org/abs/2611.16746v1>.

*Commentary.*

Table 2 on page 31 of Castronuovo, Dennunzio, Kari and Margara, arXiv:2611.16746v1, asks about the finite positive entropy column for monoids. The proposition in Lean4Human C84C excludes this column in all dimensions at least two.

The alphabet is a finite discrete monoid. The global update on the full shift is a continuous monoid endomorphism defined by a finite local rule and commuting with every translation. Entropy is the uniform cover entropy of the entire configuration space.

**Theorem 1.2 (Two independent boundaries give four times log two).**

Lean statement: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.exact_entropy`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.exact_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Niccolò Castronuovo and Alberto Dennunzio and Jarkko Kari and Luciano Margara (2026). *Topological Entropy of Group Cellular Automata is Effectively Computable*. URL: <https://arxiv.org/abs/2611.16746v1>.

*Commentary.*

Every update on the planar Boolean full shift that takes the disjunction at the east, north and northeast neighbors has entropy 4 log 2 with the natural logarithm. The counting argument comes from trureturing-research issue 243.

After t steps a true input at p can reach z exactly when both coordinate differences are at most t and their sum is at least t. Window traces count the minimum covers of the associated dynamical entourages.

Fix a window inside the square of radius r. For a block of L times starting at T at least L + 4r, sources with a coordinate at most T minus r have one automatic inequality. The other two tests describe an upper set. A nondecreasing sequence of length L + 4r + 1 records each of the two boundaries. For all remaining sources the sum inequality is automatic, so one first-hit time per window site suffices. Let the horizon grow first, then the block length.

For the reverse bound take two observation arms at coordinate 2B + 1. Fill columns on one arm and rows on the other. Each block reads two independent nondecreasing sequences of length B with values from zero through B, including the initial block. Each sequence has central binomial count. Their joint exponential rate approaches 4 log 2.

**Theorem 1.3 (A finite-monoid counterexample in dimension two).**

Lean statement: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.result`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Niccolò Castronuovo and Alberto Dennunzio and Jarkko Kari and Luciano Margara (2026). *Topological Entropy of Group Cellular Automata is Effectively Computable*. URL: <https://arxiv.org/abs/2611.16746v1>.

*Commentary.*

Disjunction with identity false gives a two-element monoid. The three-offset rule preserves the pointwise product and identity. Its local presentation proves continuity and translation equivariance. The entropy calculation gives strict positivity and finiteness, contradicting the universal exclusion.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.claim`
- Truth anchor: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.exact_entropy`
- Truth anchor: `D5/S1/Dynamics/Symbolic/PlanarBooleanOR.result`
- Dependency: [D5/S1/Dynamics/Symbolic/LatticeGardenOfEden](LatticeGardenOfEden.md)
- Dependency: [D5/S1/Dynamics/Symbolic/MonoidCADichotomyRefutation](MonoidCADichotomyRefutation.md)
