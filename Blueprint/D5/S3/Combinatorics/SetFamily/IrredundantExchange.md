# Irredundant Exchange for Paired Covers

## Abstract

Exact irredundant exchange for a finite cover of paired positions.

**Definition 1.1 (Owner assignment).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Owners`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Owners` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An owner assignment maps each label and Boolean position to a factor. The two positions of a label may have the same owner.

**Definition 1.2 (Internal positions).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Inside`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Inside` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A label is inside a finite set of factors when both its positions have owners in that set.

**Definition 1.3 (Internal labels).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.internal`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.internal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter the finite set of all labels to those with both owners inside the given factor set.

**Lemma 1.4 (Membership in the internal label set).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.mem_internal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/IrredundantExchange.mem_internal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A label belongs to the filtered set exactly when both owners lie in the factor set. This characterization is used in the exchange proof and its semigroup application.

**Definition 1.5 (Omission relation).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Omits`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Omits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each label, Boolean position and factor, the relation records whether the factor omits that position.

**Definition 1.6 (Local replacement hypothesis).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.CanReplace`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.CanReplace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any label and any two factors omitting its false and true positions respectively, there is a realized omission predicate covering both positions of the label. Every position it omits must be omitted by at least one of those two factors.

**Definition 1.7 (Coverage after replacement).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.ExchangeCovers`

*Formalization.* `D5/S3/Combinatorics/SetFamily/IrredundantExchange.ExchangeCovers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every label and position, at least one retained factor or a replacement indexed by an internal label omits it.

**Theorem 1.8 (An exchange removes exactly one factor).**

Lean statement: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.irredundant_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/IrredundantExchange.irredundant_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the label and factor types be finite, with fewer labels than factors. Every position must be omitted by a factor, each factor must alone omit some position, and the local replacement hypothesis must hold for the chosen realization predicate. Then there are an owner assignment, a finite set of removed factors and a family of realized replacements indexed by all labels. Keep the factors outside the removed set and use just the replacements for internal labels. The two counts sum to one less than the original factor count. Together they cover all positions, and each retained factor and each used replacement alone omits some position.

The first minimization ranges over valid owner assignments and nonempty factor sets with fewer incident labels than factors. The resulting closed set has the cut properties of a tree. A second minimization chooses a branch whose exchange still covers every position. Shrinking that branch would lose coverage, which supplies private witnesses for the replacements. The old private witnesses certify the surviving factors.

The argument is used for García-Sánchez and O’Neill’s Conjecture 3.9. [Public proof](https://github.com/the-omega-institute/trureturing/issues/36840#issuecomment-7300820972)

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.CanReplace`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.ExchangeCovers`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Inside`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Omits`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.Owners`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.internal`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.irredundant_exchange`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/IrredundantExchange.mem_internal`
