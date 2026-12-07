# The finite-law Csirmaz inequality

## Abstract

A conditional product realizes the indexed copies for every finite law.

The law keeps the xyab and xycd marginals. At depth i+j its conditioning block holds i+1 copies of a and j copies of b. Factor permutations establish the two child transports and the root equality. The prefix defect is bounded by (i+1)A+jB, so the recurrence has cost T+(2i+3)A+(2j+1)B.

**Definition 1.1 (The six labels).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.Original`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.Original` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constructors label x, y, a, b, c and d.

**Definition 1.2 (The exact journal row).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journalFour`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journalFour` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write T for the sum of the two Ingleton expressions, A and B for the defects of a and b, and U for the primary CMI given a. The row uses S=T+B and q=2^k-1, and asserts qS+((k+1)2^k-1)A+(k-1)qB+U is nonnegative.

**Theorem 1.3 (Journal equation (4) for finite laws).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journal_four_finite`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journal_four_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A normalized nonnegative mass and six finite readouts give the exact row in nats. Injective tagging makes a common finite alphabet available without changing any marginal entropy.

## References

- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.Original`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journalFour`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteLaw.journal_four_finite`
- Dependency: [D5/S3/Entropy/CsirmazIngleton/FiniteSupport](FiniteSupport.md)
