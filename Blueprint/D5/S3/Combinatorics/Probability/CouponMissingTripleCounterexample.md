# Simultaneous canonical domination fails for missing triples

## Abstract

CouponMissingTripleCounterexample

Zderzhikov and Shabanov, arXiv:2611.38970v1, Section 8, ask for simultaneous dominance at all draw counts in the seven-label missing-triple model. The failure convention is nonempty intersection of the independently drawn missing sets.

**Theorem 1.1 (A normalised eight-atom missing-triple law).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_eight_atom_law`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_eight_atom_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two disjoint triples have mass 47/100 each, and their six spare-label replacements each have mass 1/100. Every atom has three labels and the weights form a probability law.

**Theorem 1.2 (Exact probability of still missing a label after three independent draws).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursive intersection law computes its exact failure probability 125081/500000. Same-group contributions total one quarter and mixed-group contributions require the shared spare label.

**Theorem 1.3 (Actual union bound at 400 draws).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_four_hundred`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_four_hundred` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All seven single-label missing probabilities are at most 49/100. The positive iid intersection recursion yields the union bound 7 times (49/100) to the power 400 without enumerating length-400 words.

**Theorem 1.4 (Every three-plus-four canonical parameter loses at an explicit horizon).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.no_simultaneous_canonical_domination`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.no_simultaneous_canonical_domination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real isolated-triple mass q in [0,1], either at horizon three or at horizon 400 the eight-atom law has strictly smaller failure than the canonical law. The split at 197/400 gives exact inequalities; relabelling of the partition leaves failure unchanged.

**Theorem 1.5 (Negative answer to simultaneous domination).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No canonical parameter dominates this counterexample at all horizons. This resolves the published seven-label missing-triple question negatively; it does not resolve the different drawn-triple question or global fixed-horizon or expected-time optimisation. The extension to all b at least three with 2b+1 labels is a separate written proof.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_eight_atom_law`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_four_hundred`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_three`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.no_simultaneous_canonical_domination`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.result`
