# Exact Farey pair grid in every one-dimensional literal stripe

## Abstract

CategoricalFareyOneDim

The one-dimensional case of Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575) is proved natively at every determinant cap, not by checking finitely many Farey sequences. An irrational point inside the original rational interval gives a finite Stern-Brocot descent: the unimodular bracket denominators grow until their sum exceeds the cap. Integer determinant-one coefficient identities then prevent any bounded-denominator rational from lying strictly inside that terminal bracket. The existing FareyPairScale hypothesis supplies a nonnegative integral coin representation for its coprime endpoint denominators. Actual active Cramer vertex denominators and the signs of the literal stripe rows transport the grid to the original one-dimensional chamber.

**Definition 1.1 (Exact real rational fraction).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.rationalFraction`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.rationalFraction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Interpret the given integral numerator and natural denominator in the real field; the subsequent interval theorems require a positive denominator.

**Theorem 1.2 (Bounded denominator exclusion in a terminal bracket).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.unimodular_bracket_interior_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.unimodular_bracket_interior_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rational strictly in a determinant-one bracket has two strictly positive integer cone coefficients; its denominator is therefore at least the sum of the endpoint denominators.

**Theorem 1.3 (Unimodular subinterval at every order).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.bounded_rational_interval_unimodular`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.bounded_rational_interval_unimodular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start at consecutive integers around a strictly interior irrational point. At every nonterminal mediant step at least one positive unit of denominator sum is gained, so a finite induction reaches a determinant-one bracket whose endpoint denominators are bounded but whose sum exceeds the cap. Neither original endpoint can lie in its interior.

**Theorem 1.4 (Every bounded rational interval meets the Farey scale grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_pair_interval_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_pair_interval_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the actual coprime pair coin condition to the good bracket. Its determinant-one identity places the resulting integral numerator inside the original interval at the supplied positive scale.

**Theorem 1.5 (Actual one-dimensional integral stripe grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_one_dim_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_one_dim_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Intrinsic generation and strict feasibility give an actual affinely independent pair of vertices. Their actual Cramer denominators obey the same full minor cap, and the signs of each literal row transport a grid numerator between the two vertices to both required scaled integer inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.bounded_rational_interval_unimodular`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_one_dim_stripe`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_pair_interval_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.rationalFraction`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.unimodular_bracket_interior_denominator`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](CategoricalFareyTerminalConductor.md)
